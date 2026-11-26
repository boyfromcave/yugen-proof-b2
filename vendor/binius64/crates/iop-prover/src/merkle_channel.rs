// Copyright 2026 The Binius Developers

//! Channel abstraction for provers of protocols using Merkle commitments.
//!
//! This module provides the [`MerkleIPProverChannel`] trait, the prover-side counterpart of
//! `binius_iop::merkle_channel::MerkleIPVerifierChannel`. It extends [`IPProverChannel`] with the
//! ability to send Merkle commitments and openings of the committed leaves.
//!
//! The [`ProverMerkleTranscriptChannel`] implementation wraps a [`ProverTranscript`] and commits
//! with a [`BinaryMerkleTreeProver`]: commitment roots are written as observed messages, while
//! opening proofs are written as unobserved decommitment advice bound to the already-observed
//! roots.

use std::{borrow::BorrowMut, marker::PhantomData};

use binius_compute::{Allocator, GlobalAllocator};
use binius_core::word::Word;
use binius_field::{Field, PackedField};
use binius_hash_prover::{BinaryMerkleTree, ParallelHashSuite};
use binius_iop::merkle_tree::MerkleTreeScheme;
use binius_ip_prover::channel::{IPProverChannel, WordIPProverChannel};
use binius_math::FieldSlice;
use binius_transcript::{ProverTranscript, fiat_shamir::Challenger};
use binius_utils::{SerializeBytes, checked_arithmetics::checked_log_2, rayon::prelude::*};
use digest::Output;

use crate::{
	channel::grinding::GrindingProverChannel,
	merkle_tree::{MerkleTreeProver, prover::BinaryMerkleTreeProver},
};

/// An extension of [`WordIPProverChannel`] that can send and open Merkle commitments.
///
/// Query indices are [`Self::Word`](WordIPProverChannel::Word)s, matching the verifier's
/// `MerkleIPVerifierChannel`.
pub trait MerkleIPProverChannel<F: Field>: WordIPProverChannel<F> {
	/// A Merkle commitment, carrying the data required to open it later.
	type Commitment;

	/// Commits `data` as a Merkle tree with leaves of exactly `leaf_size` scalars each and sends
	/// the commitment.
	///
	/// The tree depth is `log2(data.len() / leaf_size)`.
	///
	/// ## Preconditions
	///
	/// * `data.len()` must be a multiple of `leaf_size`, and the resulting leaf count must be a
	///   power of two.
	fn send_merkle_commitment<P: PackedField<Scalar = F>>(
		&mut self,
		data: FieldSlice<'_, P>,
		leaf_size: usize,
	) -> Self::Commitment {
		self.send_salted_merkle_commitment(data, leaf_size, 0, Vec::new())
	}

	/// Commits `data` with `salt_size` salt elements hashed after the values of every leaf, and
	/// sends the commitment. `salts` holds the salts of all leaves in leaf order.
	///
	/// [`Self::send_openings`] writes the salt of each opened leaf after its values. (Yugen local
	/// change, finding F-1.)
	///
	/// ## Preconditions
	///
	/// * as for [`Self::send_merkle_commitment`];
	/// * `salts.len()` must be `salt_size` times the leaf count.
	fn send_salted_merkle_commitment<P: PackedField<Scalar = F>>(
		&mut self,
		data: FieldSlice<'_, P>,
		leaf_size: usize,
		salt_size: usize,
		salts: Vec<F>,
	) -> Self::Commitment;

	/// Sends a multi-opening of committed leaves, bound by a Merkle commitment.
	///
	/// All indices must be less than `2^depth` for the commitment's tree depth. The verifier
	/// receives `indices.len() * leaf_size` field elements via its matching `recv_openings` call.
	///
	/// ## Preconditions
	///
	/// * `data` must be the buffer passed to [`Self::send_merkle_commitment`] for this commitment.
	fn send_openings<P: PackedField<Scalar = F>>(
		&mut self,
		commitment: &Self::Commitment,
		data: FieldSlice<'_, P>,
		indices: &[Self::Word],
	);

	/// Sends the full committed vector, bound by a Merkle commitment.
	///
	/// ## Preconditions
	///
	/// * `data` must be the buffer passed to [`Self::send_merkle_commitment`] for this commitment.
	fn send_committed_vector<P: PackedField<Scalar = F>>(
		&mut self,
		commitment: &Self::Commitment,
		data: FieldSlice<'_, P>,
	);

	/// Sets the deepest layer a multi-opening sends in full, as the verifier's
	/// `MerkleIPVerifierChannel::set_layer_cap` (Yugen local change, VENDOR.md change 35).
	fn set_layer_cap(&mut self, cap: usize);
}

/// A [`MerkleIPProverChannel`] over a [`ProverTranscript`], committing with a
/// [`BinaryMerkleTreeProver`].
///
/// The transcript is held through a [`BorrowMut`] bound, so the channel can own the transcript or
/// mutably borrow one.
pub struct ProverMerkleTranscriptChannel<
	T,
	Challenger_,
	F,
	H: ParallelHashSuite,
	A: Allocator = GlobalAllocator,
> {
	transcript: T,
	merkle_prover: BinaryMerkleTreeProver<F, H, A>,
	/// The deepest layer sent in full (`usize::MAX`: the scheme's rule alone).
	layer_cap: usize,
	_challenger_marker: PhantomData<Challenger_>,
}

impl<T, Challenger_, F, H: ParallelHashSuite> ProverMerkleTranscriptChannel<T, Challenger_, F, H> {
	/// Constructs a channel over the transcript with a default Merkle tree prover.
	pub fn new(transcript: T) -> Self {
		Self::with_merkle_prover(transcript, BinaryMerkleTreeProver::new())
	}
}

impl<T, Challenger_, F, H: ParallelHashSuite, A: Allocator>
	ProverMerkleTranscriptChannel<T, Challenger_, F, H, A>
{
	/// Constructs a channel over the transcript with the given Merkle tree prover.
	///
	/// The prover carries the allocator every committed tree draws its nodes from.
	pub const fn with_merkle_prover(
		transcript: T,
		merkle_prover: BinaryMerkleTreeProver<F, H, A>,
	) -> Self {
		Self {
			transcript,
			merkle_prover,
			layer_cap: usize::MAX,
			_challenger_marker: PhantomData,
		}
	}

	/// Returns the wrapped transcript.
	pub fn into_transcript(self) -> T {
		self.transcript
	}
}

/// A Merkle commitment produced by [`ProverMerkleTranscriptChannel`], carrying the committed tree
/// required to open it.
pub struct ProverMerkleCommitment<Committed, F = ()> {
	committed: Committed,
	depth: usize,
	log_leaf_size: usize,
	/// Salt elements per leaf (0 for a plain commitment).
	salt_size: usize,
	/// The salts of all leaves, in leaf order.
	salts: Vec<F>,
}

impl<Committed, F> ProverMerkleCommitment<Committed, F> {
	/// Wraps a tree committed with [`MerkleTreeProver::commit_field_buffer`] (or
	/// `commit_iterated`) into the handle the channel opens with.
	///
	/// `depth` is the commitment's tree depth and `log_leaf_size` the base-2 logarithm of the
	/// leaf size the tree was committed at. A prover that has to drop a committed tree between
	/// sending its root and opening it commits the same data again with the same
	/// [`MerkleTreeProver`] and wraps the result here; the root it gets back is the one it sent.
	pub const fn new(committed: Committed, depth: usize, log_leaf_size: usize) -> Self {
		Self {
			committed,
			depth,
			log_leaf_size,
			salt_size: 0,
			salts: Vec::new(),
		}
	}

	/// The committed tree.
	pub const fn committed(&self) -> &Committed {
		&self.committed
	}

	/// The salts of all leaves, in leaf order (empty for a plain commitment).
	pub fn salts(&self) -> &[F] {
		&self.salts
	}

	/// The same handle for a salted commitment: `salts` holds `salt_size` elements per leaf.
	pub fn with_salts(mut self, salt_size: usize, salts: Vec<F>) -> Self {
		assert_eq!(salts.len(), salt_size << self.depth);
		self.salt_size = salt_size;
		self.salts = salts;
		self
	}
}

impl<F, T, Challenger_, H, A> IPProverChannel<F>
	for ProverMerkleTranscriptChannel<T, Challenger_, F, H, A>
where
	F: Field,
	T: BorrowMut<ProverTranscript<Challenger_>>,
	Challenger_: Challenger,
	H: ParallelHashSuite,
	A: Allocator,
{
	fn send_one(&mut self, elem: F) {
		self.transcript.borrow_mut().send_one(elem);
	}

	fn send_many(&mut self, elems: &[F]) {
		self.transcript.borrow_mut().send_many(elems);
	}

	fn observe_one(&mut self, val: F) {
		self.transcript.borrow_mut().observe_one(val);
	}

	fn observe_many(&mut self, vals: &[F]) {
		self.transcript.borrow_mut().observe_many(vals);
	}

	fn sample(&mut self) -> F {
		IPProverChannel::sample(self.transcript.borrow_mut())
	}
}

impl<F, T, Challenger_, H, A> WordIPProverChannel<F>
	for ProverMerkleTranscriptChannel<T, Challenger_, F, H, A>
where
	F: Field,
	T: BorrowMut<ProverTranscript<Challenger_>>,
	Challenger_: Challenger,
	H: ParallelHashSuite,
	A: Allocator,
{
	type Word = Word;

	fn observe_words(&mut self, words: &[Word]) {
		WordIPProverChannel::<F>::observe_words(self.transcript.borrow_mut(), words);
	}

	fn sample_bits(&mut self, bits: usize) -> Word {
		WordIPProverChannel::<F>::sample_bits(self.transcript.borrow_mut(), bits)
	}
}

impl<T, Challenger_, F, H: ParallelHashSuite, A: Allocator> GrindingProverChannel
	for ProverMerkleTranscriptChannel<T, Challenger_, F, H, A>
where
	T: BorrowMut<ProverTranscript<Challenger_>>,
	Challenger_: Challenger + Clone,
{
	fn grind(&mut self, bits: usize) -> u64 {
		// Zero difficulty is not a grind, so no nonce goes out and the challenger does not move.
		if bits == 0 {
			return 0;
		}
		self.transcript.borrow_mut().grind(bits)
	}
}

impl<F, T, Challenger_, H, A> MerkleIPProverChannel<F>
	for ProverMerkleTranscriptChannel<T, Challenger_, F, H, A>
where
	F: Field,
	T: BorrowMut<ProverTranscript<Challenger_>>,
	Challenger_: Challenger,
	H: ParallelHashSuite,
	A: Allocator,
	Output<H::LeafHash>: SerializeBytes,
{
	type Commitment = ProverMerkleCommitment<BinaryMerkleTree<Output<H::LeafHash>, A>, F>;

	fn send_salted_merkle_commitment<P: PackedField<Scalar = F>>(
		&mut self,
		data: FieldSlice<'_, P>,
		leaf_size: usize,
		salt_size: usize,
		salts: Vec<F>,
	) -> Self::Commitment {
		assert!(leaf_size.is_power_of_two(), "precondition: leaf_size must be a power of two");
		let log_leaf_size = checked_log_2(leaf_size);
		let (commitment, committed) = if salt_size == 0 {
			self.merkle_prover.commit_field_buffer(data, log_leaf_size)
		} else {
			assert_eq!(
				salts.len(),
				salt_size << (data.log_len() - log_leaf_size),
				"precondition: one salt per leaf"
			);
			// Leaf i hashes its values, then its salt.
			self.merkle_prover.commit_iterated(
				(data.par_chunk_scalars(log_leaf_size), salts.par_chunks_exact(salt_size))
					.into_par_iter()
					.map(|(values, salt)| values.into_iter().chain(salt.iter().copied())),
				leaf_size + salt_size,
			)
		};
		self.transcript
			.borrow_mut()
			.message()
			.write(&commitment.root);
		ProverMerkleCommitment::new(committed, commitment.depth, log_leaf_size)
			.with_salts(salt_size, salts)
	}

	fn send_openings<P: PackedField<Scalar = F>>(
		&mut self,
		commitment: &Self::Commitment,
		data: FieldSlice<'_, P>,
		indices: &[Word],
	) {
		let tree_depth = commitment.depth;
		debug_assert_eq!(tree_depth, data.log_len() - commitment.log_leaf_size);
		let indices = indices
			.iter()
			.map(|index| index.as_u64() as usize)
			.collect::<Vec<_>>();
		assert!(indices.iter().all(|&index| index < 1 << tree_depth)); // precondition

		// Write the optimal internal layer once, then the leaf values and opening proof for each
		// queried index, mirroring the verifier's `recv_openings`.
		let scheme = self.merkle_prover.scheme();
		let layer_depth = scheme
			.optimal_verify_layer(indices.len(), tree_depth)
			.min(self.layer_cap);
		let layer = self.merkle_prover.layer(&commitment.committed, layer_depth);
		let mut advice = self.transcript.borrow_mut().decommitment();
		advice.write_slice(layer);
		// Positions are de-duplicated (Yugen local change, VENDOR.md change 34): a leaf and its
		// path are written at the first occurrence of an index only.
		let first = binius_iop::merkle_channel::first_occurrences(&indices);
		let expand = measurement::expands_repeated_openings();
		for (j, &index) in indices.iter().enumerate() {
			if first[j] != j && !expand {
				continue;
			}
			let leaf = data.chunk(commitment.log_leaf_size, index);
			advice.write_scalar_iter(leaf.iter_scalars());
			let salt_size = commitment.salt_size;
			advice.write_scalar_iter(
				commitment.salts[index * salt_size..(index + 1) * salt_size]
					.iter()
					.copied(),
			);
			self.merkle_prover.prove_opening(
				&commitment.committed,
				layer_depth,
				index,
				&mut advice,
			);
		}
	}

	fn send_committed_vector<P: PackedField<Scalar = F>>(
		&mut self,
		commitment: &Self::Commitment,
		data: FieldSlice<'_, P>,
	) {
		debug_assert_eq!(commitment.depth, data.log_len() - commitment.log_leaf_size);
		assert_eq!(commitment.salt_size, 0, "a salted commitment is never opened in full");

		// The data itself is the whole opening.
		// The verifier recomputes the root from it, so no further advice follows.
		let mut advice = self.transcript.borrow_mut().decommitment();
		advice.write_scalar_iter(data.iter_scalars());
	}

	fn set_layer_cap(&mut self, cap: usize) {
		self.layer_cap = cap;
	}
}

/// A switch for measurements of proof bytes (Yugen local change, VENDOR.md change 34).
///
/// With query positions de-duplicated a proof's length and the place of every byte after the
/// first repeated position depend on the query indices. A statistic over proof bits by position
/// needs proofs of one layout: with the switch on, `send_openings` writes an opening for every
/// query, repeats included. **Such a tape is not a valid proof** (the verifier reads one opening
/// a position and refuses the bytes left over); it is the de-duplicated proof's preimage under
/// a map that depends on the indices only, and the transcript, and so every challenge and index,
/// is the same with the switch on or off (openings are not observed).
pub mod measurement {
	use std::sync::atomic::{AtomicBool, Ordering};

	static EXPAND: AtomicBool = AtomicBool::new(false);

	/// Process-wide: every prover channel of the process follows it.
	pub fn expand_repeated_openings(on: bool) {
		EXPAND.store(on, Ordering::SeqCst);
	}

	pub(super) fn expands_repeated_openings() -> bool {
		EXPAND.load(Ordering::SeqCst)
	}
}

#[cfg(test)]
mod tests {
	use binius_core::word::Word;
	use binius_field::{arch::ChallengeField as B128, PackedGhash2x128b};
	use binius_hash::{StdDigest, StdHashSuite};
	use binius_iop::{
		channel::grinding::GrindingVerifierChannel,
		merkle_channel::{MerkleIPVerifierChannel, VerifierMerkleTranscriptChannel},
	};
	use binius_ip::channel::{IPVerifierChannel, WordIPVerifierChannel};
	use binius_math::{FieldBuffer, test_utils::random_scalars};
	use binius_transcript::{
		Error as TranscriptError, ProverTranscript, fiat_shamir::HasherChallenger,
	};
	use rand::prelude::*;

	use super::{
		GrindingProverChannel, IPProverChannel, MerkleIPProverChannel, ProverMerkleCommitment,
		ProverMerkleTranscriptChannel,
	};
	use crate::merkle_tree::{MerkleTreeProver, prover::BinaryMerkleTreeProver};

	type StdChallenger = HasherChallenger<StdDigest>;
	type P = PackedGhash2x128b;
	type VerifierChannel<T> = VerifierMerkleTranscriptChannel<T, StdChallenger, B128, StdHashSuite>;
	type ProverChannel<T> = ProverMerkleTranscriptChannel<T, StdChallenger, B128, StdHashSuite>;

	const LOG_LEN: usize = 8;
	const LOG_LEAF_SIZE: usize = 2;
	const LEAF_SIZE: usize = 1 << LOG_LEAF_SIZE;
	const DEPTH: usize = LOG_LEN - LOG_LEAF_SIZE;
	const N_QUERIES: usize = 5;

	fn sample_indices<Channel: MerkleIPProverChannel<B128>>(
		channel: &mut Channel,
	) -> Vec<Channel::Word> {
		(0..N_QUERIES).map(|_| channel.sample_bits(DEPTH)).collect()
	}

	#[test]
	fn test_merkle_channel_roundtrip() {
		let mut rng = StdRng::seed_from_u64(0);

		let scalars = random_scalars::<B128>(&mut rng, 1 << LOG_LEN);
		let data = FieldBuffer::<P, _>::from_values(&scalars);

		// Prover side: commit, sample query indices, open them, then send the vector in full.
		let mut prover_channel =
			ProverChannel::new(ProverTranscript::new(StdChallenger::default()));
		let commitment = prover_channel.send_merkle_commitment(data.as_view(), LEAF_SIZE);
		let indices = sample_indices(&mut prover_channel);
		prover_channel.send_openings(&commitment, data.as_view(), &indices);
		prover_channel.send_committed_vector(&commitment, data.as_view());

		// Verifier side: mirror the interaction and check the opened values against the data.
		let transcript = prover_channel.into_transcript().into_verifier();
		let mut verifier_channel = VerifierChannel::new(transcript);
		let commitment = verifier_channel
			.recv_merkle_commitment(LEAF_SIZE, DEPTH)
			.unwrap();
		let verifier_indices = (0..N_QUERIES)
			.map(|_| verifier_channel.sample_bits(DEPTH))
			.collect::<Vec<_>>();
		assert_eq!(verifier_indices, indices);

		let values = verifier_channel
			.recv_openings(&commitment, &indices)
			.unwrap();
		assert_eq!(values.len(), N_QUERIES * LEAF_SIZE);
		for (chunk, index) in values.chunks(LEAF_SIZE).zip(&indices) {
			let index = index.as_u64() as usize;
			assert_eq!(chunk, &scalars[index * LEAF_SIZE..(index + 1) * LEAF_SIZE]);
		}

		let vector = verifier_channel.recv_committed_vector(&commitment).unwrap();
		assert_eq!(vector, scalars);

		verifier_channel.into_transcript().finalize().unwrap();
	}

	#[test]
	fn a_commitment_rebuilt_after_it_was_sent_opens_like_the_original() {
		// Invariant: a commitment is a function of the data and the leaf size alone, so a handle
		// wrapped around a tree committed again after the sent one was dropped opens to the same
		// bytes, and the root it comes with is the root the verifier reads.
		//
		// Fixture state: one committed buffer, opened at the same sampled indices through the
		// sent handle and through a rebuilt one.
		let mut rng = StdRng::seed_from_u64(0);
		let scalars = random_scalars::<B128>(&mut rng, 1 << LOG_LEN);
		let data = FieldBuffer::<P, _>::from_values(&scalars);
		let rebuild = || {
			let (commitment, tree) = BinaryMerkleTreeProver::<B128, StdHashSuite>::new()
				.commit_field_buffer(data.as_view(), LOG_LEAF_SIZE);
			(commitment.root, ProverMerkleCommitment::new(tree, commitment.depth, LOG_LEAF_SIZE))
		};

		let open_through = |rebuilt: bool| {
			let mut prover_channel =
				ProverChannel::new(ProverTranscript::new(StdChallenger::default()));
			let sent = prover_channel.send_merkle_commitment(data.as_view(), LEAF_SIZE);
			let commitment = if rebuilt {
				drop(sent);
				rebuild().1
			} else {
				sent
			};
			let indices = sample_indices(&mut prover_channel);
			prover_channel.send_openings(&commitment, data.as_view(), &indices);
			prover_channel.into_transcript().finalize()
		};
		assert_eq!(open_through(true), open_through(false));

		let mut prover_channel =
			ProverChannel::new(ProverTranscript::new(StdChallenger::default()));
		prover_channel.send_merkle_commitment(data.as_view(), LEAF_SIZE);
		let transcript = prover_channel.into_transcript().into_verifier();
		let mut verifier_channel = VerifierChannel::new(transcript);
		let received = verifier_channel
			.recv_merkle_commitment(LEAF_SIZE, DEPTH)
			.unwrap();
		assert_eq!(received.commitment.root, rebuild().0);
	}

	#[test]
	fn a_grind_round_trips_and_zero_bits_is_not_a_grind() {
		// Invariant: the two sides read the same difficulty out of the same parameters, so a grind
		// has to leave the channels in step. And a difficulty of zero must be indistinguishable
		// from never having grinding in the protocol at all, since that is what keeps
		// `Grinding::NONE` free.
		//
		// Fixture state: four bits, which costs sixteen challenger trials on average.
		const BITS: usize = 4;

		let mut prover_channel =
			ProverChannel::new(ProverTranscript::new(StdChallenger::default()));
		prover_channel.grind(BITS);
		let challenge = IPProverChannel::<B128>::sample(&mut prover_channel);

		let mut transcript = ProverChannel::into_transcript(prover_channel).into_verifier();
		{
			let mut verifier_channel = VerifierChannel::new(&mut transcript);
			verifier_channel.verify_grind(BITS).unwrap();
			// The challenger absorbed the same nonce on both sides, so the next draw agrees.
			assert_eq!(IPVerifierChannel::<B128>::sample(&mut verifier_channel), challenge);
		}
		transcript.finalize().unwrap();

		// A zero-bit grind writes no nonce and moves no challenger, so the two transcripts below
		// are byte for byte the same and both sample the same challenge.
		let write = |bits: Option<usize>| {
			let mut channel = ProverChannel::new(ProverTranscript::new(StdChallenger::default()));
			if let Some(bits) = bits {
				channel.grind(bits);
			}
			let challenge = IPProverChannel::<B128>::sample(&mut channel);
			(ProverChannel::into_transcript(channel).finalize(), challenge)
		};
		assert_eq!(write(Some(0)), write(None));
	}

	#[test]
	fn a_grind_checked_at_the_wrong_difficulty_is_rejected() {
		// Invariant: the sampler reads four bytes whatever the difficulty, so a mismatch leaves
		// both challengers in step and shows up only as work the prover never did.
		//
		// Fixture state: four bits are ground and twenty-four demanded, a gap wide enough that a
		// nonce satisfying the larger demand by accident turns up once in a million.
		let mut prover_channel =
			ProverChannel::new(ProverTranscript::new(StdChallenger::default()));
		prover_channel.grind(4);

		let mut transcript = ProverChannel::into_transcript(prover_channel).into_verifier();
		let mut verifier_channel = VerifierChannel::new(&mut transcript);
		let err = verifier_channel
			.verify_grind(24)
			.expect_err("four bits of work cannot satisfy a twenty-four bit demand");
		let TranscriptError::InsufficientWork { bits, sampled } = err else {
			panic!("expected unmet proof of work, got {err}")
		};
		assert_eq!(bits, 24);
		assert_ne!(sampled, 0);
	}

	#[test]
	fn test_merkle_channel_borrowed_transcript() {
		let mut rng = StdRng::seed_from_u64(0);

		let scalars = random_scalars::<B128>(&mut rng, 1 << LOG_LEN);
		let data = FieldBuffer::<P, _>::from_values(&scalars);

		let mut prover_transcript = ProverTranscript::new(StdChallenger::default());
		{
			let mut prover_channel = ProverChannel::new(&mut prover_transcript);
			let commitment = prover_channel.send_merkle_commitment(data.as_view(), LEAF_SIZE);
			let indices = sample_indices(&mut prover_channel);
			prover_channel.send_openings(&commitment, data.as_view(), &indices);
		}

		let mut verifier_transcript = prover_transcript.into_verifier();
		{
			let mut verifier_channel = VerifierChannel::new(&mut verifier_transcript);
			let commitment = verifier_channel
				.recv_merkle_commitment(LEAF_SIZE, DEPTH)
				.unwrap();
			let indices = (0..N_QUERIES)
				.map(|_| verifier_channel.sample_bits(DEPTH))
				.collect::<Vec<_>>();
			let values = verifier_channel
				.recv_openings(&commitment, &indices)
				.unwrap();
			for (chunk, index) in values.chunks(LEAF_SIZE).zip(&indices) {
				let index = index.as_u64() as usize;
				assert_eq!(chunk, &scalars[index * LEAF_SIZE..(index + 1) * LEAF_SIZE]);
			}
		}
		verifier_transcript.finalize().unwrap();
	}

	#[test]
	fn test_merkle_channel_rejects_openings_at_wrong_index() {
		let mut rng = StdRng::seed_from_u64(0);

		let scalars = random_scalars::<B128>(&mut rng, 1 << LOG_LEN);
		let data = FieldBuffer::<P, _>::from_values(&scalars);

		let mut prover_channel =
			ProverChannel::new(ProverTranscript::new(StdChallenger::default()));
		let commitment = prover_channel.send_merkle_commitment(data.as_view(), LEAF_SIZE);
		let indices = sample_indices(&mut prover_channel);
		prover_channel.send_openings(&commitment, data.as_view(), &indices);

		let transcript = prover_channel.into_transcript().into_verifier();
		let mut verifier_channel = VerifierChannel::new(transcript);
		let commitment = verifier_channel
			.recv_merkle_commitment(LEAF_SIZE, DEPTH)
			.unwrap();
		let _ = (0..N_QUERIES)
			.map(|_| verifier_channel.sample_bits(DEPTH))
			.collect::<Vec<_>>();

		// Requesting openings at indices other than the ones the prover opened must fail.
		let wrong_indices = indices
			.iter()
			.map(|&index| index ^ Word::ONE)
			.collect::<Vec<_>>();
		assert!(
			verifier_channel
				.recv_openings(&commitment, &wrong_indices)
				.is_err()
		);

		// Drop the transcript without finalizing; the tampered read left it misaligned.
		let _ = verifier_channel.into_transcript();
	}

	#[test]
	fn test_merkle_channel_rejects_wrong_root() {
		let mut rng = StdRng::seed_from_u64(0);

		let scalars = random_scalars::<B128>(&mut rng, 1 << LOG_LEN);
		let data = FieldBuffer::<P, _>::from_values(&scalars);
		let other_scalars = random_scalars::<B128>(&mut rng, 1 << LOG_LEN);
		let other_data = FieldBuffer::<P, _>::from_values(&other_scalars);

		// Commit one buffer but open the other, so the openings do not match the commitment.
		let mut prover_channel =
			ProverChannel::new(ProverTranscript::new(StdChallenger::default()));
		let commitment = prover_channel.send_merkle_commitment(data.as_view(), LEAF_SIZE);
		let other_commitment =
			prover_channel.send_merkle_commitment(other_data.as_view(), LEAF_SIZE);
		let indices = sample_indices(&mut prover_channel);
		prover_channel.send_openings(&other_commitment, other_data.as_view(), &indices);
		let _ = commitment;

		let transcript = prover_channel.into_transcript().into_verifier();
		let mut verifier_channel = VerifierChannel::new(transcript);
		let commitment = verifier_channel
			.recv_merkle_commitment(LEAF_SIZE, DEPTH)
			.unwrap();
		let _other_commitment = verifier_channel
			.recv_merkle_commitment(LEAF_SIZE, DEPTH)
			.unwrap();
		let indices = (0..N_QUERIES)
			.map(|_| verifier_channel.sample_bits(DEPTH))
			.collect::<Vec<_>>();

		// The openings on the tape are bound to `other_commitment`, so verifying them against
		// `commitment` must fail.
		assert!(
			verifier_channel
				.recv_openings(&commitment, &indices)
				.is_err()
		);

		let _ = verifier_channel.into_transcript();
	}

	/// VENDOR.md change 34: two queries at one position. The proof carries the leaf and its path
	/// once, the verifier returns the values for both queries, a proof that writes the repeated
	/// opening is refused, and so is a proof whose single opening is changed.
	#[test]
	fn a_repeated_position_is_opened_once() {
		use binius_core::word::Word;
		use binius_iop::merkle_tree::MerkleTreeScheme;

		let mut rng = StdRng::seed_from_u64(0);
		let scalars = random_scalars::<B128>(&mut rng, 1 << LOG_LEN);
		let data = FieldBuffer::<P, _>::from_values(&scalars);
		let word = |i: usize| Word::from_u64(i as u64);

		let prove = |indices: &[usize]| {
			let mut channel = ProverChannel::new(ProverTranscript::new(StdChallenger::default()));
			let commitment = channel.send_merkle_commitment(data.as_view(), LEAF_SIZE);
			let words = indices.iter().map(|&i| word(i)).collect::<Vec<_>>();
			channel.send_openings(&commitment, data.as_view(), &words);
			channel.into_transcript().finalize()
		};
		let verify = |proof: Vec<u8>, indices: &[usize]| -> Result<Vec<B128>, ()> {
			let transcript = binius_transcript::VerifierTranscript::new(StdChallenger::default(), proof);
			let mut channel = VerifierChannel::new(transcript);
			let commitment = channel.recv_merkle_commitment(LEAF_SIZE, DEPTH).map_err(|_| ())?;
			let words = indices.iter().map(|&i| word(i)).collect::<Vec<_>>();
			let values = channel.recv_openings(&commitment, &words).map_err(|_| ())?;
			channel.into_transcript().finalize().map_err(|_| ())?;
			Ok(values)
		};
		let leaf = |i: usize| scalars[i * LEAF_SIZE..(i + 1) * LEAF_SIZE].to_vec();

		// Five queries, two of them at position 9 and two at position 40: three openings.
		let collided = [9usize, 40, 9, 3, 40];
		let distinct = [9usize, 40, 3];
		let proof = prove(&collided);
		let values = verify(proof.clone(), &collided).expect("the de-duplicated proof verifies");
		assert_eq!(values, collided.iter().flat_map(|&i| leaf(i)).collect::<Vec<_>>());

		// The layer depth follows the query count (5), the openings the distinct positions (3).
		let scheme = BinaryMerkleTreeProver::<B128, StdHashSuite>::new();
		let layer_depth = scheme.scheme().optimal_verify_layer(collided.len(), DEPTH);
		let one_opening = LEAF_SIZE * 16 + (DEPTH - layer_depth) * 32;
		assert_eq!(proof.len(), 32 + (32 << layer_depth) + distinct.len() * one_opening);

		// A proof with one opening a query (the format before the change) is refused: the
		// verifier reads three openings and the tape has bytes left.
		let mut repeated = proof[..32 + (32 << layer_depth)].to_vec();
		for &index in &collided {
			let at = distinct.iter().position(|&d| d == index).unwrap();
			let start = 32 + (32 << layer_depth) + at * one_opening;
			repeated.extend_from_slice(&proof[start..start + one_opening]);
		}
		assert_eq!(repeated.len(), proof.len() + 2 * one_opening);
		assert!(verify(repeated, &collided).is_err());

		// The single opening of a repeated position is bound: any byte of it changed is refused.
		let start = 32 + (32 << layer_depth);
		for offset in (start..start + one_opening).step_by(7) {
			let mut bad = proof.clone();
			bad[offset] ^= 1;
			assert!(verify(bad, &collided).is_err(), "byte {offset}");
		}
		// The same tape read for other positions is refused.
		assert!(verify(proof, &[9, 40, 9, 3, 41]).is_err());
	}

	/// VENDOR.md change 35: the cap on the layer sent in full. Prover and verifier under one cap
	/// agree and the layer is the capped one; under different caps the proof is refused.
	#[test]
	fn the_layer_cap_is_shared_by_prover_and_verifier() {
		use binius_core::word::Word;

		let mut rng = StdRng::seed_from_u64(0);
		let scalars = random_scalars::<B128>(&mut rng, 1 << LOG_LEN);
		let data = FieldBuffer::<P, _>::from_values(&scalars);
		let indices = [1usize, 2, 3, 5, 8, 13, 21, 34, 55]
			.map(|i| Word::from_u64(i as u64));

		let prove = |cap: usize| {
			let mut channel = ProverChannel::new(ProverTranscript::new(StdChallenger::default()));
			channel.set_layer_cap(cap);
			let commitment = channel.send_merkle_commitment(data.as_view(), LEAF_SIZE);
			channel.send_openings(&commitment, data.as_view(), &indices);
			channel.into_transcript().finalize()
		};
		let verify = |proof: Vec<u8>, cap: usize| -> bool {
			let transcript = binius_transcript::VerifierTranscript::new(StdChallenger::default(), proof);
			let mut channel = VerifierChannel::new(transcript);
			channel.set_layer_cap(cap);
			let commitment = channel.recv_merkle_commitment(LEAF_SIZE, DEPTH).unwrap();
			channel.recv_openings(&commitment, &indices).is_ok()
				&& channel.into_transcript().finalize().is_ok()
		};
		// Nine queries: the rule's layer is at depth 4 (16 digests); a cap of 2 sends 4 digests
		// and two more siblings a query.
		let (rule, capped) = (prove(usize::MAX), prove(2));
		let opening = |layer: usize| LEAF_SIZE * 16 + (DEPTH - layer) * 32;
		assert_eq!(rule.len(), 32 + 16 * 32 + 9 * opening(4));
		assert_eq!(capped.len(), 32 + 4 * 32 + 9 * opening(2));
		assert!(verify(rule.clone(), usize::MAX) && verify(capped.clone(), 2));
		assert!(verify(prove(7), usize::MAX), "a cap above the rule changes nothing");
		assert!(!verify(rule, 2) && !verify(capped, usize::MAX));
	}

	/// Finding F-1: a salted commitment opens, the salt is hashed into the leaf, and the opening
	/// costs exactly the salt per query more.
	#[test]
	fn salted_commitment_round_trip_and_tamper() {
		use binius_iop::merkle_tree::leaf_salt_len;
		use binius_transcript::VerifierTranscript;

		const LOG_LEAF: usize = 1;
		const DEPTH: usize = 6;
		let salt_size = leaf_salt_len::<B128>();
		assert_eq!(salt_size, 2);
		let mut rng = StdRng::seed_from_u64(0);
		let data = FieldBuffer::<PackedGhash2x128b>::from_values(&random_scalars::<B128>(
			&mut rng,
			1 << (DEPTH + LOG_LEAF),
		));
		let salts = random_scalars::<B128>(&mut rng, salt_size << DEPTH);
		let indices = [3u64, 17, 40].map(Word);

		let prove = |salted: bool| {
			let mut transcript = ProverTranscript::new(HasherChallenger::<StdDigest>::default());
			let mut channel = ProverMerkleTranscriptChannel::<_, _, B128, StdHashSuite>::new(
				&mut transcript,
			);
			let commitment = if salted {
				channel.send_salted_merkle_commitment(
					data.as_view(),
					1 << LOG_LEAF,
					salt_size,
					salts.clone(),
				)
			} else {
				channel.send_merkle_commitment(data.as_view(), 1 << LOG_LEAF)
			};
			channel.send_openings(&commitment, data.as_view(), &indices);
			transcript.finalize()
		};
		let verify = |proof: Vec<u8>, salt_size: usize| {
			let mut transcript =
				VerifierTranscript::new(HasherChallenger::<StdDigest>::default(), proof);
			let mut channel = VerifierMerkleTranscriptChannel::<_, _, B128, StdHashSuite>::new(
				&mut transcript,
			);
			let commitment = channel
				.recv_salted_merkle_commitment(1 << LOG_LEAF, salt_size, DEPTH)
				.unwrap();
			channel.recv_openings(&commitment, &indices)
		};

		let plain = prove(false);
		let salted = prove(true);
		assert_eq!(salted.len(), plain.len() + indices.len() * salt_size * 16);

		let values = verify(salted.clone(), salt_size).unwrap();
		for (q, index) in indices.iter().enumerate() {
			for k in 0..1 << LOG_LEAF {
				assert_eq!(
					values[(q << LOG_LEAF) + k],
					data.get(((index.0 as usize) << LOG_LEAF) + k)
				);
			}
		}

		// The verifier of a plain commitment refuses the salted proof and the other way round.
		assert!(verify(salted.clone(), 0).is_err());
		assert!(verify(plain, salt_size).is_err());

		// Every byte of the first opened leaf's salt is bound: 32 root + 4 layer digests, then
		// the leaf's two values, then its salt.
		let salt_at = 32 + 4 * 32 + 2 * 16;
		for offset in salt_at..salt_at + salt_size * 16 {
			let mut bad = salted.clone();
			bad[offset] ^= 1;
			assert!(verify(bad, salt_size).is_err(), "salt byte {offset} is not bound");
		}
	}
}
