// Copyright 2026 The Binius Developers

//! Channel abstraction for verifiers of protocols using Merkle commitments.
//!
//! This module provides the [`MerkleIPVerifierChannel`] trait, which extends
//! [`IPVerifierChannel`] with the ability to receive Merkle commitments and openings of the
//! committed leaves. Protocols like FRI and BaseFold interact with the prover through these
//! operations instead of reading commitments and opening proofs from a transcript directly.
//!
//! The [`VerifierMerkleTranscriptChannel`] implementation wraps a [`VerifierTranscript`] and
//! verifies openings with a [`BinaryMerkleTreeScheme`]: commitment roots are read as observed
//! messages, while opening proofs are read as unobserved decommitment advice bound to the
//! already-observed roots.

use std::{borrow::BorrowMut, marker::PhantomData};

use binius_core::word::Word;
use binius_field::{BinaryField, Field};
use binius_hash::HashSuite;
use binius_ip::channel::{IPVerifierChannel, WordIPVerifierChannel};
use binius_transcript::{VerifierTranscript, fiat_shamir::Challenger};
use binius_utils::{DeserializeBytes, FixedSizeSerializeBytes};
use digest::Output;

use crate::{
	channel::grinding::GrindingVerifierChannel,
	merkle_tree::{BinaryMerkleTreeScheme, Commitment, MerkleTreeScheme},
};

/// An extension of [`WordIPVerifierChannel`] that can receive and open Merkle commitments.
///
/// Query indices are [`Self::Word`](WordIPVerifierChannel::Word)s, since a protocol samples them
/// with [`WordIPVerifierChannel::sample_bits`] and a channel that builds a circuit carries them as
/// wires.
pub trait MerkleIPVerifierChannel<F: Field>: WordIPVerifierChannel<F> {
	/// A Merkle commitment.
	type Commitment: Clone;

	/// Receives a Merkle commitment for a tree with the given depth and leaf size.
	///
	/// The leaves of the Merkle tree each contain exactly `leaf_size` field elements.
	fn recv_merkle_commitment(
		&mut self,
		leaf_size: usize,
		depth: usize,
	) -> Result<Self::Commitment, Error> {
		self.recv_salted_merkle_commitment(leaf_size, 0, depth)
	}

	/// Receives a Merkle commitment whose leaves each hash `leaf_size` field elements followed by
	/// `salt_size` salt elements.
	///
	/// [`Self::recv_openings`] reads the salt of every opened leaf from the proof, hashes it with
	/// the leaf, and returns the `leaf_size` values only. (Yugen local change, finding F-1.)
	fn recv_salted_merkle_commitment(
		&mut self,
		leaf_size: usize,
		salt_size: usize,
		depth: usize,
	) -> Result<Self::Commitment, Error>;

	/// Receives a multi-opening of leaves, bound by a Merkle commitment.
	///
	/// Each commitment is associated with the `leaf_size` and `depth` requested when received with
	/// [`Self::recv_merkle_commitment`]. All indices must be less than `2^depth`.
	///
	/// Returns `indices.len() * leaf_size` elements, where each chunk of `leaf_size`
	/// contiguous elements corresponds to one provided index.
	///
	/// Positions are de-duplicated (Yugen local change, VENDOR.md change 34): the proof carries
	/// a leaf and a path for the first occurrence of each index only, and a later occurrence
	/// returns the first one's values.
	fn recv_openings(
		&mut self,
		commitment: &Self::Commitment,
		indices: &[Self::Word],
	) -> Result<Vec<Self::Elem>, Error>;

	/// Receives the full committed vector, bound by a Merkle commitment.
	///
	/// Returns `leaf_size << depth` elements, in leaf order.
	fn recv_committed_vector(
		&mut self,
		commitment: &Self::Commitment,
	) -> Result<Vec<Self::Elem>, Error>;

	/// Sets the deepest layer a multi-opening may send in full: [`Self::recv_openings`] reads
	/// the layer at depth `min(rule, cap, tree depth)`, where `rule` is
	/// `MerkleTreeScheme::optimal_verify_layer`. `usize::MAX` leaves the rule alone. (Yugen
	/// local change, VENDOR.md change 35: the cap is a field of the parameter row, carried by
	/// `FRIParams::layer_cap`.)
	fn set_layer_cap(&mut self, cap: usize);

	/// Whether this channel takes the FRI query phase as *query groups* (Yugen local change,
	/// VENDOR.md change 41): the cap layers, the terminal codeword and the terminal fold stay
	/// with the caller's run, and the per-query work (leaf hashes, branch climbs, folds, the
	/// terminal entry check) is handed over through [`Self::defer_queries`]. A channel that
	/// verifies a transcript natively answers `false` and nothing changes for it.
	fn query_groups(&self) -> bool {
		false
	}

	/// With query groups: receives what [`Self::recv_openings`] receives for `commitment` at
	/// `indices`, checks the cap layer against the root, and keeps the openings for the
	/// groups instead of returning their values.
	fn recv_openings_deferred(
		&mut self,
		_commitment: &Self::Commitment,
		_indices: &[Self::Word],
	) -> Result<(), Error> {
		unimplemented!("a channel that answers query_groups() implements this")
	}

	/// With query groups: hands over the per-query work of one FRI query phase. `indices` are
	/// the sampled query indices, `challenges` every fold challenge of the phase,
	/// `first_coset` the first coset of the terminal codeword (received and checked by the
	/// caller). The channel must make every query pass
	/// `FRIQueryVerifier::verify_queries` on exactly these values.
	fn defer_queries(
		&mut self,
		_params: &crate::fri::FRIParams<F>,
		_indices: &[Self::Word],
		_challenges: &[Self::Elem],
		_first_coset: &[Self::Elem],
	) -> Result<(), Error>
	where
		F: BinaryField,
	{
		unimplemented!("a channel that answers query_groups() implements this")
	}
}

/// For each index, the position of its first occurrence in `indices` (Yugen local change,
/// VENDOR.md change 34). `first[j] == j` exactly when the proof carries an opening for query `j`.
pub fn first_occurrences(indices: &[usize]) -> Vec<usize> {
	let mut seen = std::collections::HashMap::with_capacity(indices.len());
	indices
		.iter()
		.enumerate()
		.map(|(j, &index)| *seen.entry(index).or_insert(j))
		.collect()
}

/// A [`MerkleIPVerifierChannel`] over a [`VerifierTranscript`], verifying openings with a
/// [`BinaryMerkleTreeScheme`].
///
/// The transcript is held through a [`BorrowMut`] bound, so the channel can own the transcript or
/// mutably borrow one.
pub struct VerifierMerkleTranscriptChannel<T, Challenger_, F, H: HashSuite> {
	transcript: T,
	scheme: BinaryMerkleTreeScheme<F, H>,
	/// The deepest layer sent in full (`usize::MAX`: the scheme's rule alone).
	layer_cap: usize,
	_challenger_marker: PhantomData<Challenger_>,
}

impl<T, Challenger_, F, H: HashSuite> VerifierMerkleTranscriptChannel<T, Challenger_, F, H> {
	/// Constructs a channel over the transcript with a default Merkle tree scheme.
	pub fn new(transcript: T) -> Self {
		Self::with_scheme(transcript, BinaryMerkleTreeScheme::new())
	}

	/// Constructs a channel over the transcript with the given Merkle tree scheme.
	pub const fn with_scheme(transcript: T, scheme: BinaryMerkleTreeScheme<F, H>) -> Self {
		Self {
			transcript,
			scheme,
			layer_cap: usize::MAX,
			_challenger_marker: PhantomData,
		}
	}

	/// Returns the wrapped transcript.
	pub fn into_transcript(self) -> T {
		self.transcript
	}
}

/// A Merkle commitment received over a transcript channel.
#[derive(Debug, Clone)]
pub struct TranscriptMerkleCommitment<Digest> {
	/// The commitment root and tree depth.
	pub commitment: Commitment<Digest>,
	/// The number of `F` elements in each leaf.
	pub leaf_size: usize,
	/// The number of salt elements hashed after each leaf's values (0 for a plain commitment).
	pub salt_size: usize,
}

impl<F, T, Challenger_, H> IPVerifierChannel<F>
	for VerifierMerkleTranscriptChannel<T, Challenger_, F, H>
where
	F: Field,
	T: BorrowMut<VerifierTranscript<Challenger_>>,
	Challenger_: Challenger,
	H: HashSuite,
{
	type Elem = F;

	fn recv_one(&mut self) -> Result<F, binius_ip::channel::Error> {
		self.transcript.borrow_mut().recv_one()
	}

	fn recv_many(&mut self, n: usize) -> Result<Vec<F>, binius_ip::channel::Error> {
		self.transcript.borrow_mut().recv_many(n)
	}

	fn recv_array<const N: usize>(&mut self) -> Result<[F; N], binius_ip::channel::Error> {
		self.transcript.borrow_mut().recv_array()
	}

	fn sample(&mut self) -> F {
		IPVerifierChannel::sample(self.transcript.borrow_mut())
	}

	fn observe_one(&mut self, val: F) -> F {
		self.transcript.borrow_mut().observe_one(val)
	}

	fn observe_many(&mut self, vals: &[F]) -> Vec<F> {
		self.transcript.borrow_mut().observe_many(vals)
	}

	fn assert_zero(&mut self, val: F) -> Result<(), binius_ip::channel::Error> {
		self.transcript.borrow_mut().assert_zero(val)
	}
}

impl<F, T, Challenger_, H> WordIPVerifierChannel<F>
	for VerifierMerkleTranscriptChannel<T, Challenger_, F, H>
where
	F: BinaryField,
	T: BorrowMut<VerifierTranscript<Challenger_>>,
	Challenger_: Challenger,
	H: HashSuite,
{
	type Word = Word;

	fn observe_words(&mut self, words: &[Word]) -> Vec<Word> {
		WordIPVerifierChannel::<F>::observe_words(self.transcript.borrow_mut(), words)
	}

	fn subset_sum(&mut self, elems: &[F], word: &Word) -> F {
		WordIPVerifierChannel::<F>::subset_sum(self.transcript.borrow_mut(), elems, word)
	}

	fn select(&mut self, elems: &[F], word: &Word) -> F {
		WordIPVerifierChannel::<F>::select(self.transcript.borrow_mut(), elems, word)
	}

	fn sample_bits(&mut self, bits: usize) -> Word {
		WordIPVerifierChannel::<F>::sample_bits(self.transcript.borrow_mut(), bits)
	}

	fn pack_words(&mut self, words: &[Word]) -> Vec<F> {
		WordIPVerifierChannel::<F>::pack_words(self.transcript.borrow_mut(), words)
	}
}

impl<T, Challenger_, F, H: HashSuite> GrindingVerifierChannel
	for VerifierMerkleTranscriptChannel<T, Challenger_, F, H>
where
	T: BorrowMut<VerifierTranscript<Challenger_>>,
	Challenger_: Challenger,
{
	fn verify_grind(&mut self, bits: usize) -> Result<(), binius_transcript::Error> {
		// Zero difficulty is not a grind, so the tape holds no nonce to read here.
		if bits == 0 {
			return Ok(());
		}
		self.transcript.borrow_mut().verify_grind(bits)?;
		Ok(())
	}
}

impl<F, T, Challenger_, H> MerkleIPVerifierChannel<F>
	for VerifierMerkleTranscriptChannel<T, Challenger_, F, H>
where
	F: BinaryField + FixedSizeSerializeBytes,
	T: BorrowMut<VerifierTranscript<Challenger_>>,
	Challenger_: Challenger,
	H: HashSuite,
	Output<H::LeafHash>: DeserializeBytes,
{
	type Commitment = TranscriptMerkleCommitment<Output<H::LeafHash>>;

	fn recv_salted_merkle_commitment(
		&mut self,
		leaf_size: usize,
		salt_size: usize,
		depth: usize,
	) -> Result<Self::Commitment, Error> {
		let root = self.transcript.borrow_mut().message().read()?;
		// VENDOR.md change 45 (a count; nothing reads it back).
		crate::merkle_tree::count::event(|| crate::merkle_tree::count::Event::Commit {
			depth,
			leaf_size,
			salt_size,
			keys: binius_transcript::fiat_shamir::spbcs::trace::keys(),
		});
		Ok(TranscriptMerkleCommitment {
			commitment: Commitment { root, depth },
			leaf_size,
			salt_size,
		})
	}

	fn recv_openings(
		&mut self,
		commitment: &Self::Commitment,
		indices: &[Word],
	) -> Result<Vec<F>, Error> {
		let tree_depth = commitment.commitment.depth;
		let indices = indices
			.iter()
			.map(|index| index.as_u64() as usize)
			.collect::<Vec<_>>();
		assert!(indices.iter().all(|&index| index < 1 << tree_depth)); // precondition

		// Read and verify the optimal internal layer once, then verify every opening against it.
		let layer_depth = self
			.scheme
			.optimal_verify_layer(indices.len(), tree_depth)
			.min(self.layer_cap);
		let mut advice = self.transcript.borrow_mut().decommitment();
		let layer_digests = advice.read_vec(1 << layer_depth)?;
		self.scheme
			.verify_layer(&commitment.commitment.root, layer_depth, &layer_digests)?;

		let first = first_occurrences(&indices);
		let leaf_size = commitment.leaf_size;
		crate::merkle_tree::count::event(|| crate::merkle_tree::count::Event::Openings {
			depth: tree_depth,
			leaf_size,
			salt_size: commitment.salt_size,
			layer_depth,
			records: indices.len(),
			distinct: first.iter().enumerate().filter(|(j, f)| *f == j).count(),
		});
		let mut values = Vec::with_capacity(indices.len() * leaf_size);
		for (j, &index) in indices.iter().enumerate() {
			// A repeated position was opened and verified at its first occurrence; the proof
			// carries nothing for it (VENDOR.md change 34).
			if first[j] != j {
				values.extend_from_within(first[j] * leaf_size..(first[j] + 1) * leaf_size);
				continue;
			}
			// A salted leaf arrives as its values followed by its salt; both are hashed.
			let leaf =
				advice.read_scalar_slice::<F>(commitment.leaf_size + commitment.salt_size)?;
			self.scheme.verify_opening(
				index,
				&leaf,
				layer_depth,
				tree_depth,
				&layer_digests,
				&mut advice,
			)?;
			values.extend_from_slice(&leaf[..commitment.leaf_size]);
		}
		Ok(values)
	}

	fn recv_committed_vector(&mut self, commitment: &Self::Commitment) -> Result<Vec<F>, Error> {
		assert_eq!(commitment.salt_size, 0, "a salted commitment is never opened in full");
		let len = commitment.leaf_size << commitment.commitment.depth;
		let data = self
			.transcript
			.borrow_mut()
			.decommitment()
			.read_scalar_slice::<F>(len)?;
		self.scheme
			.verify_vector(&commitment.commitment.root, &data, commitment.leaf_size)?;
		crate::merkle_tree::count::event(|| crate::merkle_tree::count::Event::Vector {
			depth: commitment.commitment.depth,
			leaf_size: commitment.leaf_size,
		});
		Ok(data)
	}

	fn set_layer_cap(&mut self, cap: usize) {
		self.layer_cap = cap;
	}
}

/// Error type for Merkle channel operations.
#[derive(Debug, thiserror::Error)]
pub enum Error {
	#[error("IP channel error: {0}")]
	IPChannel(#[from] binius_ip::channel::Error),
	#[error("Merkle tree error: {0}")]
	MerkleTree(#[from] crate::merkle_tree::Error),
	#[error("transcript error: {0}")]
	Transcript(#[from] binius_transcript::Error),
}
