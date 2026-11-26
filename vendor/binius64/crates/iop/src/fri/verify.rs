// Copyright 2024-2025 Irreducible Inc.
// Copyright 2026 The Binius Developers

use std::iter::{self, repeat_with};

use binius_core::word::Word;
use binius_field::{BinaryField, FieldOps};
use binius_math::ntt::domain_context::GaoMateerOnTheFly;
use binius_utils::checked_arithmetics::log2_ceil_usize;

use super::{
	batch::{BatchBrakedownOracle, BrakedownOracle, FRIOracle, ProxTestOracle, fold_coset},
	common::FRIParams,
	error::Error,
};
use crate::merkle_channel::MerkleIPVerifierChannel;

/// A verifier for the FRI query phase.
///
/// The verifier is instantiated after the folding rounds and is used to test consistency of the
/// round messages and the original purported codeword.
///
/// Internally, this is a composition of `ProxTestOracle`s: a `BatchBrakedownOracle` performs
/// the first, interleaved reduction of the committed codeword(s), then one `FRIOracle` per fold
/// arity performs each subsequent FRI reduction. The verifier orchestrates the consistency checks
/// between these oracles and the final, fully-folded terminal codeword. The oracles are
/// parameterized by the Merkle commitment handle type `C` of the channel that receives the query
/// openings.
pub struct FRIQueryVerifier<'a, F, E, C>
where
	F: BinaryField,
{
	params: &'a FRIParams<F>,
	/// Commitment to the fully-folded terminal codeword, sent in full by the prover.
	terminal_commitment: C,
	/// The folding challenges applied after the last committed oracle.
	final_challenges: &'a [E],
	/// Every fold challenge of the phase (Yugen, VENDOR.md change 41).
	challenges: &'a [E],
	/// The commitments queries are opened against, in the order the proof carries their
	/// openings: the input oracles, then one per fold arity (change 41).
	opened: Vec<(C, usize)>,
	/// Performs the first, interleaved reduction of the committed codeword(s).
	codeword_oracle: BatchBrakedownOracle<E, C>,
	/// Performs each subsequent FRI reduction, one per fold arity.
	fri_oracles: Vec<FRIOracle<E, C, GaoMateerOnTheFly<F>>>,
}

impl<'a, F, E, C> FRIQueryVerifier<'a, F, E, C>
where
	F: BinaryField,
	E: FieldOps<Scalar = F> + From<F>,
	C: Clone,
{
	pub fn new(
		params: &'a FRIParams<F>,
		codeword_commitment: &C,
		round_commitments: &[C],
		challenges: &'a [E],
	) -> Self {
		Self::new_batch(
			params,
			std::slice::from_ref(codeword_commitment),
			round_commitments,
			challenges,
		)
	}

	/// Constructs a query verifier for a batch of committed input oracles.
	///
	/// The input oracles share the Reed-Solomon code but may have differing batch sizes; they are
	/// reduced into a single first-round FRI oracle. The commitments must be supplied in the same
	/// order as [`FRIParams::input_oracles`].
	///
	/// ## Preconditions
	///
	/// * `codeword_commitments.len()` must equal `params.input_oracles().len()`.
	/// * `round_commitments.len()` must equal `params.n_oracles()`.
	/// * `challenges.len()` must equal `params.n_fold_rounds()`.
	/// * Each input oracle's dimension (`log_msg_len - log_batch_size`) must be at most
	///   `params.rs_code().log_dim()`.
	pub fn new_batch(
		params: &'a FRIParams<F>,
		codeword_commitments: &[C],
		round_commitments: &[C],
		challenges: &'a [E],
	) -> Self {
		assert_eq!(
			codeword_commitments.len(),
			params.input_oracles().len(),
			"precondition: codeword_commitments.len() must equal params.input_oracles().len()"
		);
		assert_eq!(
			round_commitments.len(),
			params.n_oracles(),
			"precondition: round_commitments.len() must equal params.n_oracles()"
		);
		assert_eq!(
			challenges.len(),
			params.n_fold_rounds(),
			"precondition: challenges.len() must equal params.n_fold_rounds()"
		);

		// Each input oracle's Reed-Solomon dimension (`log_dim - log_lift`) must not exceed the
		// first-round (reduced) code dimension; smaller oracles are lifted (padded) to it. This
		// holds whenever `log_lift <= log_dim`, so assert it here rather than trusting the
		// caller.
		let log_dim = params.rs_code().log_dim();
		for spec in params.input_oracles() {
			assert!(
				spec.log_lift <= log_dim,
				"precondition: input oracle dimension must not exceed the reduced code dimension"
			);
		}

		// The committed codeword's Merkle tree has one coset per leaf, so its depth is the number
		// of index bits.
		let index_bits = params.index_bits();
		// The first fold consumes `log_batch_size()` challenges, ordered `[early ++ outer ++
		// later]`: `max_early` early within-oracle batch challenges, then `log_n_oracles` outer
		// challenges (batching the oracles together), then `max_later` later within-oracle batch
		// challenges. Oracle `i` folds its interleaving with `early_window ++ later_window`, the
		// suffixes of the early and later groups of lengths `log_early_batch_size_i` and
		// `log_later_batch_size_i`.
		let max_early = params
			.input_oracles()
			.iter()
			.map(|spec| spec.log_early_batch_size)
			.max()
			.expect("input_oracles is non-empty as an invariant");
		let max_later = params
			.input_oracles()
			.iter()
			.map(|spec| spec.log_later_batch_size)
			.max()
			.expect("input_oracles is non-empty as an invariant");
		let log_n_oracles = log2_ceil_usize(params.input_oracles().len());
		let early_challenges = &challenges[..max_early];
		let outer_challenges = challenges[max_early..max_early + log_n_oracles].to_vec();
		let later_challenges = &challenges[max_early + log_n_oracles..params.log_batch_size()];
		let codeword_sub_oracles = iter::zip(codeword_commitments, params.input_oracles())
			.map(|(commitment, spec)| {
				// The oracle is lifted to the common first-round length (`index_bits`) by
				// duplicating each entry `2^log_lift` times.
				let early_window = &early_challenges[max_early - spec.log_early_batch_size..];
				let later_window = &later_challenges[max_later - spec.log_later_batch_size..];
				let fold_challenges: Vec<E> =
					early_window.iter().chain(later_window).cloned().collect();
				BrakedownOracle::new(fold_challenges, commitment.clone(), spec.log_lift)
			})
			.collect();
		let codeword_oracle = BatchBrakedownOracle::new(codeword_sub_oracles, outer_challenges);

		// All FRI reductions fold cosets of the same Reed–Solomon codeword domain, so they share a
		// single domain context.
		// `ReedSolomonCode` fixes the evaluation domain as the Gao-Mateer basis of its length, so
		// the verifier rebuilds it from the code's shape rather than being told which basis the
		// prover used.
		let domain_context = GaoMateerOnTheFly::generate(params.rs_code().log_len());
		let mut fri_oracles = Vec::with_capacity(params.fold_arities().len());
		let mut depth = index_bits;
		let mut fold_round = params.log_batch_size();
		for (round_commitment, &arity) in iter::zip(round_commitments, params.fold_arities()) {
			depth -= arity;
			fri_oracles.push(FRIOracle::new(
				challenges[fold_round..fold_round + arity].to_vec(),
				round_commitment.clone(),
				depth,
				domain_context.clone(),
			));
			fold_round += arity;
		}

		let final_challenges = &challenges[fold_round..];
		// Change 41: what an opening of each tree does to a query index before it is used
		// (the lift of an input oracle; the arity of each fold, cumulatively).
		let mut opened = iter::zip(codeword_commitments, params.input_oracles())
			.map(|(commitment, spec)| (commitment.clone(), spec.log_lift))
			.collect::<Vec<_>>();
		let mut shift = 0;
		for (round_commitment, &arity) in iter::zip(round_commitments, params.fold_arities()) {
			shift += arity;
			opened.push((round_commitment.clone(), shift));
		}
		let terminal_commitment = round_commitments
			.last()
			.expect("round_commitments is non-empty as an invariant")
			.clone();

		Self {
			params,
			terminal_commitment,
			final_challenges,
			challenges,
			opened,
			codeword_oracle,
			fri_oracles,
		}
	}

	/// Number of oracles sent during the fold rounds.
	pub const fn n_oracles(&self) -> usize {
		self.params.n_oracles()
	}

	pub fn verify<Channel>(&self, channel: &mut Channel) -> Result<E, Error>
	where
		Channel: MerkleIPVerifierChannel<F, Commitment = C, Elem = E>,
	{
		// Sample all query indices up front to facilitate batched Merkle openings.
		let indices = repeat_with(|| channel.sample_bits(self.params.index_bits()))
			.take(self.params.n_test_queries())
			.collect::<Vec<_>>();

		// Yugen local change (VENDOR.md change 41): a channel that takes the queries as groups
		// receives each tree's cap layer here and the per-query work as one hand-over.
		if channel.query_groups() {
			for (commitment, shift) in &self.opened {
				let shifted = indices
					.iter()
					.map(|index| index.clone() >> *shift as u32)
					.collect::<Vec<_>>();
				channel.recv_openings_deferred(commitment, &shifted)?;
			}
			let terminate_codeword = channel.recv_committed_vector(&self.terminal_commitment)?;
			channel.defer_queries(
				self.params,
				&indices,
				self.challenges,
				&terminate_codeword[..1 << self.params.n_final_challenges()],
			)?;
			return self.fold_terminal(&terminate_codeword, channel);
		}

		let (claims, indices) = self.reduce_all(indices, channel)?;

		// Check the fully-reduced queries against the terminal codeword sent in full.
		let terminate_codeword = channel.recv_committed_vector(&self.terminal_commitment)?;
		self.check_terminal_entries(
			&claims,
			&indices,
			&terminate_codeword[..1 << self.params.n_final_challenges()],
			channel,
		)?;
		self.fold_terminal(&terminate_codeword, channel)
	}

	/// The per-query work of the phase on given `indices`: every opening and fold, and the
	/// check of each fully reduced query against the terminal codeword's `first_coset`
	/// (VENDOR.md change 41: what a query group runs; [`Self::verify`] is this and
	/// [`Self::fold_terminal`] around the receipt of the terminal codeword).
	pub fn verify_queries<Channel>(
		&self,
		indices: Vec<Channel::Word>,
		first_coset: &[E],
		channel: &mut Channel,
	) -> Result<(), Error>
	where
		Channel: MerkleIPVerifierChannel<F, Commitment = C, Elem = E>,
	{
		let (claims, indices) = self.reduce_all(indices, channel)?;
		self.check_terminal_entries(&claims, &indices, first_coset, channel)
	}

	/// Opens and reduces the queries through each oracle in turn, receiving the per-oracle
	/// batched openings over the channel. Returns the reduced claims and indices.
	fn reduce_all<Channel>(
		&self,
		mut indices: Vec<Channel::Word>,
		channel: &mut Channel,
	) -> Result<(Vec<E>, Vec<Channel::Word>), Error>
	where
		Channel: MerkleIPVerifierChannel<F, Commitment = C, Elem = E>,
	{
		let mut claims = self.codeword_oracle.open_queries(&indices, channel)?;
		for (oracle, &arity) in self.fri_oracles.iter().zip(self.params.fold_arities()) {
			claims = oracle.reduce_queries(&indices, &claims, channel)?;
			indices = indices
				.into_iter()
				.map(|index| index >> arity as u32)
				.collect();
		}
		Ok((claims, indices))
	}

	/// Checks the fully-reduced `claims` against the terminal codeword at the queried
	/// `indices`, from the codeword's first coset.
	fn check_terminal_entries<Channel>(
		&self,
		claims: &[E],
		indices: &[Channel::Word],
		first_coset: &[E],
		channel: &mut Channel,
	) -> Result<(), Error>
	where
		Channel: MerkleIPVerifierChannel<F, Commitment = C, Elem = E>,
	{
		let n_final_challenges = self.params.n_final_challenges();
		let log_inv_rate = self.params.rs_code().log_inv_rate();
		let domain_context = GaoMateerOnTheFly::generate(self.params.rs_code().log_len());
		let log_len = n_final_challenges + log_inv_rate;

		// Yugen local change (VENDOR.md change 36): the queried entry is not looked up; it is
		// recomputed as the evaluation, at the queried position, of the polynomial that the
		// first coset of the terminal codeword interpolates. For a codeword of the terminal code
		// the two are the same value. A terminal vector that is not a codeword is refused by the
		// repetition check below except when the final challenges are a root of the difference
		// of two cosets' interpolants (at most `n_final_challenges / |F|` a coset). A circuit
		// pays one product a pair in place of a `2^log_len`-way multiplexer a query.
		iter::zip(claims, indices).try_for_each(|(claim, index)| {
			let entry = evaluate_first_coset(
				&domain_context,
				log_len,
				n_final_challenges,
				index,
				first_coset,
				channel,
			);
			channel.assert_zero(claim.clone() - entry)
		})?;
		Ok(())
	}

	/// Folds each coset of the terminal codeword (sent in full and already received), checks
	/// that the folds are all equal, i.e. that it is a repetition codeword of the claimed low
	/// degree, and returns the fully-folded message value.
	fn fold_terminal<Channel>(
		&self,
		terminate_codeword: &[E],
		channel: &mut Channel,
	) -> Result<E, Error>
	where
		Channel: MerkleIPVerifierChannel<F, Commitment = C, Elem = E>,
	{
		let n_final_challenges = self.params.n_final_challenges();
		let log_inv_rate = self.params.rs_code().log_inv_rate();
		let domain_context = GaoMateerOnTheFly::generate(self.params.rs_code().log_len());
		let log_len = n_final_challenges + log_inv_rate;

		let repetition_codeword = terminate_codeword
			.chunks(1 << n_final_challenges)
			.enumerate()
			.map(|(coset_index, coset)| {
				// The coset index is fixed by the protocol here rather than sampled, so it is
				// lifted from a concrete word.
				let coset_index = Channel::Word::from(Word::from_u64(coset_index as u64));
				fold_coset(
					&domain_context,
					log_len,
					&coset_index,
					self.final_challenges,
					coset.to_vec(),
					channel,
				)
			})
			.collect::<Vec<_>>();

		let final_value = repetition_codeword[0].clone();

		// Check that the fully-folded purported codeword is a repetition codeword.
		repetition_codeword[1..]
			.iter()
			.try_for_each(|entry| channel.assert_zero(entry.clone() - final_value.clone()))?;

		Ok(final_value)
	}
}

/// The value at position `index` of the Reed-Solomon codeword (length `2^log_len`, dimension
/// `2^log_dim`, the additive NTT of `domain_context`) whose first `2^log_dim` symbols are
/// `first_coset`.
///
/// Yugen local change (VENDOR.md change 36). Original (the Ycash developers, 2026), built on
/// the pin's `fold_coset` (the inverse butterfly of the additive NTT, Definition 4.6 of
/// Diamond and Posen, ePrint 2024/504, as the pin cites it; the paper is not in the reference
/// directory and was not read for this change).
///
/// Position `j` of a codeword is reached from the coefficient vector by one butterfly a layer:
/// with `(u', v')` the two halves below a pair, the pair holds `u' + t v'` and `u' + (t + 1) v'`,
/// where `t` is the twiddle of the pair's block. So the symbol at position `j` is the
/// coefficient vector evaluated with one scalar a layer, `w_l = t_l(j >> (l + 1)) + j_l`, and
/// that scalar is `F2`-linear in the bits of `j` (the twiddle is, and vanishes at zero): one
/// `subset_sum` over the layer's basis with a leading one. The first coset's symbols give the
/// same value without interpolating first: a pair `(u, v)` of the first coset, whose own
/// twiddle `t0` is a constant, has `v' = u + v` and `u' = u + t0 v'`, so the layer reduces it
/// to `u' + w_l v' = u + (t0 + w_l)(u + v)`: one product a pair, `2^log_dim - 1` in all.
pub fn evaluate_first_coset<F, E, DC, Channel>(
	domain_context: &DC,
	mut log_len: usize,
	log_dim: usize,
	index: &Channel::Word,
	first_coset: &[E],
	channel: &mut Channel,
) -> E
where
	F: BinaryField,
	E: FieldOps<Scalar = F> + From<F>,
	DC: binius_math::ntt::DomainContext<Field = F>,
	Channel: MerkleIPVerifierChannel<F, Elem = E>,
{
	assert_eq!(first_coset.len(), 1 << log_dim); // precondition
	let mut values = first_coset.to_vec();
	let mut log_size = log_dim;
	let mut position = index.clone();
	while log_size > 0 {
		let layer = log_len - 1;
		let layer_subspace = domain_context.subspace(layer + 1);
		let twiddle_basis = &layer_subspace.basis()[1..];

		// `w = j_l + twiddle(j >> (l + 1))`: bit 0 of the remaining position selects one, the
		// bits above it select the layer's twiddle basis.
		let scalar_basis = iter::once(F::ONE)
			.chain(twiddle_basis.iter().copied())
			.map(E::from)
			.collect::<Vec<_>>();
		let scalar = channel.subset_sum(&scalar_basis, &position);

		// The first coset's own twiddles: its blocks are the low `shift` bits of the block index.
		let shift = log_size - 1;
		let offset_twiddles = binius_field::util::expand_subset_sums(&twiddle_basis[..shift]);
		for offset in 0..1 << shift {
			let u = values[offset << 1].clone();
			let sum = values[(offset << 1) | 1].clone() + &u;
			values[offset] = u + sum * (scalar.clone() + E::from(offset_twiddles[offset]));
		}

		position = position >> 1u32;
		log_len -= 1;
		log_size -= 1;
	}
	values[0].clone()
}
