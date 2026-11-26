// Copyright 2026 The Binius Developers

//! Zero-knowledge proving configuration for Binius64 constraint systems.
//!
//! This module provides [`ZKProver`], which wraps the Binius64 IOP prover with a
//! Spartan-based zero-knowledge wrapper. The prover counterpart to
//! [`binius_verifier::zk_config::ZKVerifier`].

use std::{marker::PhantomData, sync::Arc};

use binius_compute::BufferPool;
use binius_core::constraint_system::{ConstraintSystem, InoutSegment, ValueVec};
use binius_field::{arch::ChallengeField as B128, PackedField};
use binius_hash_prover::ParallelHashSuite;
use binius_iop_prover::basefold::compiler::BaseFoldProverCompiler;
use binius_ip::channel::WordIPVerifierChannel;
use binius_math::ntt::{NeighborsLastMultiThread, domain_context::GaoMateerPreExpanded};
use binius_spartan_frontend::constraint_system::WitnessLayout;
use binius_spartan_prover::wrapper::{ReplayChannel, ZKWrappedProverChannel};
use binius_transcript::{ProverTranscript, fiat_shamir::Challenger};
use binius_utils::{DeserializeBytes, SerializeBytes, serialization::SerializationError};
use binius_verifier::{IOPVerifier, zk_config::ZKVerifier};
use bytes::{Buf, BufMut};
use digest::Output;
use rand::CryptoRng;

use crate::{IOPProver, protocols::shift::KeyCollection};

type ProverNTT<F> = NeighborsLastMultiThread<GaoMateerPreExpanded<F>>;

/// Zero-knowledge prover for Binius64 constraint systems.
///
/// Wraps the Binius64 IOP prover with a Spartan-based ZK wrapper. Call [`Self::setup`] with
/// a [`ZKVerifier`], then [`Self::prove`] with witness data and a proof transcript.
pub struct ZKProver<P, H>
where
	P: PackedField<Scalar = B128>,
	H: ParallelHashSuite,
{
	inner_iop_prover: IOPProver,
	inner_iop_verifier: IOPVerifier,
	outer_iop_prover: binius_spartan_prover::IOPProver<B128>,
	/// Shared with the verifier via an `Arc`, not owned outright.
	/// Setup skips deep-cloning the layout, and each `prove` shares it with a reference-count
	/// bump.
	outer_layout: Arc<WitnessLayout<B128>>,
	basefold_compiler: BaseFoldProverCompiler<P, ProverNTT<B128>>,
	/// The pool that recycles this prover's working buffers. It lives for the prover's lifetime,
	/// so blocks freed by one `prove` call are reused by the next. The inner IOP proof and the
	/// outer wrapper proof share it, since they run sequentially.
	pool: BufferPool,
	/// The prover creates its Merkle transcript channels with the hash suite `H`.
	_hash_marker: PhantomData<H>,
}

impl<P, H> ZKProver<P, H>
where
	P: PackedField<Scalar = B128>,
	H: ParallelHashSuite,
	Output<H::LeafHash>: SerializeBytes,
{
	/// Constructs a ZK prover from a [`ZKVerifier`].
	pub fn setup(zk_verifier: &ZKVerifier<H>) -> Result<Self, Error> {
		let key_collection = {
			let _guard = tracing::debug_span!("Build key collection").entered();
			KeyCollection::build(
				zk_verifier.inner_iop_verifier().constraint_system(),
				InoutSegment::Public,
			)
		};
		Self::setup_with_key_collection(zk_verifier, key_collection)
	}

	/// Constructs a ZK prover from a verifier and a prebuilt [`KeyCollection`], skipping the
	/// dominant key-collection build. Private: external callers use [`Self::setup`], or
	/// [`DeserializeBytes::deserialize`] to reuse a serialized prover.
	fn setup_with_key_collection(
		zk_verifier: &ZKVerifier<H>,
		key_collection: KeyCollection,
	) -> Result<Self, Error> {
		// Build the inner IOPProver.
		//
		// Yugen local change (VENDOR.md change 20): the prover's replay of the inner verifier
		// drops the wiring claim, so its verifier object holds no wiring matrix, and it shares the
		// verifier's constraint system; the pin cloned the verifier (matrix included) twice.
		let inner = zk_verifier.inner_iop_verifier();
		let inner_iop_verifier =
			IOPVerifier::new_deferring_wiring_shared(inner.constraint_system_arc(), inner.log_public_words());
		let inner_iop_prover = IOPProver::new(inner_iop_verifier.clone(), key_collection);

		// Reuse the padded outer constraint system and layout the verifier already built.
		//
		// Invariant: the verifier builds, pads, and lays out the wrapper circuit once.
		// - It keeps that result for its own verification.
		// - The prover's outer circuit is identical to it.
		// - Reusing the result skips a redundant rebuild.
		//
		// The layout is shared via `Arc`, so the prover and verifier hold one allocation, not two.
		let outer_cs = zk_verifier.outer_iop_verifier().constraint_system().clone();
		let outer_layout = zk_verifier.outer_layout_arc();
		let outer_iop_prover = binius_spartan_prover::IOPProver::new(outer_cs);

		// Build the BaseFold prover compiler from the verifier compiler.
		let log_domain_size = zk_verifier.basefold_compiler().max_log_domain_size();
		let domain_context = {
			let _guard = tracing::debug_span!("Precompute NTT domain").entered();
			GaoMateerPreExpanded::generate(log_domain_size)
		};
		let log_num_shares = binius_utils::rayon::current_num_threads().ilog2() as usize;
		let ntt = NeighborsLastMultiThread::new(domain_context, log_num_shares);
		let basefold_compiler =
			BaseFoldProverCompiler::from_verifier_compiler(zk_verifier.basefold_compiler(), ntt);

		Ok(Self {
			inner_iop_prover,
			inner_iop_verifier,
			outer_iop_prover,
			outer_layout,
			basefold_compiler,
			pool: BufferPool::new(),
			_hash_marker: PhantomData,
		})
	}

	/// A prover from stored parts (Yugen local change, VENDOR.md change 22): no [`ZKVerifier`]
	/// is set up, so the wrapper circuit is not built here and no wiring matrix is held.
	///
	/// `outer_cs` and `outer_layout` are the compiled wrapper circuit and its layout before
	/// padding, as [`ZKVerifier::setup_with_queries`] obtains them from `compile`; `schedule` is
	/// that verifier's oracle schedule (`basefold_compiler().oracle_schedule()`). The caller
	/// vouches that the parts belong to `constraint_system` under `log_inv_rate`,
	/// `n_test_queries` and the layout's derivation mode: a prover built from parts that do not
	/// produces proofs the verifier refuses. The parts are release artefacts and must be
	/// authenticated before they are passed here.
	pub fn from_parts(
		constraint_system: Arc<ConstraintSystem>,
		key_collection: KeyCollection,
		outer_cs: binius_spartan_frontend::constraint_system::ConstraintSystem<B128>,
		outer_layout: WitnessLayout<B128>,
		schedule: binius_iop::channel::OracleSchedule,
		log_inv_rate: usize,
		n_test_queries: usize,
		salt_bits: usize,
		layer_cap: usize,
	) -> Result<Self, Error> {
		use binius_spartan_frontend::constraint_system::BlindingInfo;
		use binius_spartan_verifier::constraint_system::ConstraintSystemPadded;

		let log_public_words = constraint_system.log_public_words(InoutSegment::Public);
		let inner_iop_verifier =
			IOPVerifier::new_deferring_wiring_shared(constraint_system, log_public_words);
		let inner_iop_prover = IOPProver::new(inner_iop_verifier.clone(), key_collection);

		let blinding_info = BlindingInfo::for_fri_queries(n_test_queries);
		let outer_cs = ConstraintSystemPadded::new(outer_cs, blinding_info);
		let outer_layout = Arc::new(outer_layout.with_blinding(*outer_cs.blinding_info()));
		let outer_iop_prover = binius_spartan_prover::IOPProver::new(outer_cs);

		let merkle_scheme = binius_iop::merkle_tree::BinaryMerkleTreeScheme::<B128, H>::new();
		let verifier_compiler = binius_iop::basefold::compiler::BaseFoldVerifierCompiler::new_salted(
			&merkle_scheme,
			schedule,
			log_inv_rate,
			n_test_queries,
			salt_bits,
		)
		.with_layer_cap(layer_cap);
		let domain_context = GaoMateerPreExpanded::generate(verifier_compiler.max_log_domain_size());
		let log_num_shares = binius_utils::rayon::current_num_threads().ilog2() as usize;
		let ntt = NeighborsLastMultiThread::new(domain_context, log_num_shares);
		let basefold_compiler =
			BaseFoldProverCompiler::from_verifier_compiler(&verifier_compiler, ntt);

		Ok(Self {
			inner_iop_prover,
			inner_iop_verifier,
			outer_iop_prover,
			outer_layout,
			basefold_compiler,
			pool: BufferPool::new(),
			_hash_marker: PhantomData,
		})
	}

	/// The compiled wrapper circuit's padded constraint system (VENDOR.md change 22).
	pub const fn outer_constraint_system(
		&self,
	) -> &binius_spartan_verifier::constraint_system::ConstraintSystemPadded<B128> {
		self.outer_iop_prover.constraint_system()
	}

	/// Returns a reference to the inner IOP prover.
	pub const fn inner_iop_prover(&self) -> &IOPProver {
		&self.inner_iop_prover
	}

	/// Returns a reference to the KeyCollection.
	pub const fn key_collection(&self) -> &crate::protocols::shift::KeyCollection {
		self.inner_iop_prover.key_collection()
	}

	/// Generates a ZK proof for a witness.
	pub fn prove<Challenger_: Challenger>(
		&self,
		witness: &ValueVec,
		mut rng: impl CryptoRng,
		transcript: &mut ProverTranscript<Challenger_>,
	) -> Result<(), Error> {
		// The replay closure captures the public words as a borrowed slice.
		let inout_words = witness.inout();

		// Working buffers for this proof are drawn from the prover's pool, recycling blocks freed
		// by earlier proofs. The inner IOP proof and the outer wrapper proof (run inside
		// `finish`) share it via the `A = &BufferPool` allocator.
		let alloc = &self.pool;

		// Create BaseFold prover channel and wrap with outer prover.
		let basefold_channel = self
			.basefold_compiler
			.create_channel_from_transcript::<H, Challenger_, _, _>(transcript, &mut rng, alloc);
		let mut wrapped_channel = ZKWrappedProverChannel::new(
			basefold_channel,
			&self.outer_iop_prover,
			Arc::clone(&self.outer_layout),
			&alloc,
			&mut rng,
			{
				let inner_iop_verifier = &self.inner_iop_verifier;
				move |replay_channel: &mut ReplayChannel<B128>| {
					// A faithful replay of the verifier's call sequence, which observes the
					// statement before delegating.
					let inout = replay_channel.observe_words(inout_words);
					// The wiring claim is dropped, as it is in the symbolic build: the verifier
					// checks it over the public segment, outside the wrapper circuit, so there is
					// nothing here to fill.
					let _ = inner_iop_verifier
						.verify(&inout, replay_channel)
						.expect("replay verification should not fail");
				}
			},
		);

		// Run the inner IOP proof through the wrapped channel.
		{
			let inner_cs = self.inner_iop_prover.constraint_system();
			let _scope = tracing::debug_span!(
				"Binius64",
				n_hidden_words = inner_cs.n_hidden_words(InoutSegment::Public),
				n_bitand = inner_cs.and_constraints.len(),
				n_intmul = inner_cs.imul_constraints.len(),
			)
			.entered();

			self.inner_iop_prover
				.prove::<_, P, _>(witness, &mut wrapped_channel, &alloc)?;
		}

		// Finish runs the outer spartan proof.
		{
			let outer_cs = self.outer_iop_prover.constraint_system();
			let _scope = tracing::debug_span!(
				"ZK Wrapper",
				n_witness = outer_cs.n_private(),
				n_constraints = outer_cs.mul_constraints().len(),
			)
			.entered();

			wrapped_channel.finish(rng)?;
		}

		Ok(())
	}

	/// Generates a ZK signature of knowledge over `message`.
	///
	/// Binds `message` into the transcript before any other data, then runs the ordinary
	/// [`Self::prove`] logic. See [`binius_verifier::signature`] for details.
	pub fn prove_sig<Challenger_: Challenger>(
		&self,
		witness: &ValueVec,
		message: &[u8],
		mut rng: impl CryptoRng,
		transcript: &mut ProverTranscript<Challenger_>,
	) -> Result<(), Error> {
		// Yugen local change (VENDOR.md changes 31, 47): the 80-byte proof salt, from the caller's
		// generator, opens the proof; salt and message enter the challenge-input prefix.
		let mut salt = [0u8; binius_transcript::fiat_shamir::spbcs::SALT_BYTES];
		rng.fill_bytes(&mut salt);
		transcript.bind_statement(salt, message);
		self.prove(witness, rng, transcript)
	}
}

/// Serializes the seed a [`ZKProver`] is built from — constraint system, `log_inv_rate`, and the
/// prebuilt [`KeyCollection`]. On [`DeserializeBytes::deserialize`] the key collection (the
/// dominant setup cost) is reused as-is while the cheaper derived state is recomputed.
impl<P, H> SerializeBytes for ZKProver<P, H>
where
	P: PackedField<Scalar = B128>,
	H: ParallelHashSuite,
	Output<H::LeafHash>: SerializeBytes + DeserializeBytes,
{
	fn serialize(&self, mut write_buf: impl BufMut) -> Result<(), SerializationError> {
		const VERSION: u32 = 1;
		VERSION.serialize(&mut write_buf)?;
		self.inner_iop_verifier
			.constraint_system()
			.serialize(&mut write_buf)?;
		self.basefold_compiler
			.fri_params()
			.rs_code()
			.log_inv_rate()
			.serialize(&mut write_buf)?;
		self.inner_iop_prover.key_collection().serialize(write_buf)
	}
}

impl<P, H> DeserializeBytes for ZKProver<P, H>
where
	P: PackedField<Scalar = B128>,
	H: ParallelHashSuite,
	Output<H::LeafHash>: SerializeBytes + DeserializeBytes,
{
	fn deserialize(mut read_buf: impl Buf) -> Result<Self, SerializationError> {
		const VERSION: u32 = 1;
		let version = u32::deserialize(&mut read_buf)?;
		if version != VERSION {
			return Err(SerializationError::InvalidConstruction {
				name: "ZKProver::version",
			});
		}
		let constraint_system = ConstraintSystem::deserialize(&mut read_buf)?;
		let log_inv_rate = usize::deserialize(&mut read_buf)?;
		let key_collection = KeyCollection::deserialize(&mut read_buf)?;
		let zk_verifier = ZKVerifier::setup(constraint_system, log_inv_rate)
			.map_err(|_| SerializationError::InvalidConstruction { name: "ZKProver" })?;
		Self::setup_with_key_collection(&zk_verifier, key_collection)
			.map_err(|_| SerializationError::InvalidConstruction { name: "ZKProver" })
	}
}

/// Error type for ZK proving.
#[derive(Debug, thiserror::Error)]
pub enum Error {
	#[error("inner proving error: {0}")]
	InnerProving(#[from] crate::error::Error),
	#[error("outer proving error: {0}")]
	OuterProving(#[from] binius_spartan_prover::Error),
}
