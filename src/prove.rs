//! Proving and verifying the leaf, with the statement identifier bound into the transcript.
//!
//! Binius64 at the pin absorbs the public words and every commitment before the first
//! challenge, but not the constraint system, the rate or any name for the circuit
//! (`docs/transcript-binding.md`). This wrapper binds them in the spBCS transcript
//! (`yugen-proofs/docs/qrom-compilation.md` section 2; VENDOR.md change 31): every proof opens
//! with a fresh 80-byte salt `s`, and the transcript's challenge inputs begin with
//! `0x20 || "Yugen/spBCS/B/v1" || s || BE32(len) || StatementId::bytes()`; the public words are
//! the first item after that prefix.

use binius_core::{constraint_system::ValueVec, word::Word};
use binius_field::arch::OptimalPackedChallenge;
use binius_hash::{HashSuite, StdHashSuite};
use binius_prover::{Prover, zk_config::ZKProver};
use binius_transcript::{ProverTranscript, VerifierTranscript};
use binius_utils::SerializeBytes;
use binius_verifier::{Verifier, config::StdChallenger, zk_config::ZKVerifier};
use digest::Digest;

use crate::{params::Row, witness::Public};

/// The Binius64 commit vendored in `vendor/binius64` (VENDOR.md).
pub const BINIUS64_PIN: &str = "e0eca3f60a70afff7d131a6668e987195fb37e93";
/// Version of the identifier layout below.
pub const ID_LABEL: &[u8] = b"YugenProofB2/statement-id/v2";

/// Everything that fixes which statement a proof is for, apart from the public inputs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StatementId {
	/// Name of the circuit, for example `wallet/mode0`.
	pub circuit: &'static str,
	/// SHA-256 of the serialized constraint system: the verifying key.
	pub cs_digest: [u8; 32],
	pub zero_knowledge: bool,
	/// Layout of the zero-knowledge wrapper: `true` for the pin's (derived wires in the public
	/// segment, recomputed by the verifier), `false` for committed derivation (VENDOR.md
	/// change 8). The wallet uses the pin's. Always `false` for a transparent proof.
	pub wrapper_derives_public: bool,
	/// The parameter row: level, rate, queries, grinding, digest, challenge field, tree bound
	/// (`params::Row`). A proof under one row is refused under any other.
	pub row: Row,
}

impl StatementId {
	/// The identifier under the build's row at a rate.
	pub fn new(circuit: &'static str, cs: &binius_core::constraint_system::ConstraintSystem, log_inv_rate: usize, zk: bool) -> Self {
		Self::with_row(circuit, cs, Row::of_build(log_inv_rate), zk)
	}

	pub fn with_row(circuit: &'static str, cs: &binius_core::constraint_system::ConstraintSystem, row: Row, zk: bool) -> Self {
		let mut buf = Vec::new();
		cs.serialize(&mut buf).expect("serialize constraint system");
		StatementId {
			circuit,
			cs_digest: <<StdHashSuite as HashSuite>::LeafHash as Digest>::digest(&buf).into(),
			zero_knowledge: zk,
			wrapper_derives_public: false,
			row,
		}
	}

	/// The identifier of a circuit whose verifying key is given by its digest (a stamped system:
	/// `stamp::key_digest`), not by one serialized constraint system.
	pub fn from_digest(circuit: &'static str, cs_digest: [u8; 32], log_inv_rate: usize) -> Self {
		StatementId {
			circuit,
			cs_digest,
			zero_knowledge: false,
			wrapper_derives_public: false,
			row: Row::of_build(log_inv_rate),
		}
	}

	/// The bytes whose digest opens the transcript. Every field has a fixed length or a length
	/// prefix.
	pub fn bytes(&self) -> Vec<u8> {
		let mut m = Vec::new();
		m.extend_from_slice(&(ID_LABEL.len() as u32).to_le_bytes());
		m.extend_from_slice(ID_LABEL);
		m.extend_from_slice(BINIUS64_PIN.as_bytes());
		m.extend_from_slice(b"hash-suite:sha256;");
		m.extend_from_slice(&(self.circuit.len() as u32).to_le_bytes());
		m.extend_from_slice(self.circuit.as_bytes());
		m.extend_from_slice(&self.cs_digest);
		// 0 transparent, 2 zero-knowledge with committed derivation, 3 zero-knowledge with the
		// pin's wrapper layout and public transpositions computed directly (VENDOR.md change 24,
		// task W-1). 1 was the pin's layout with the hinted public transpositions: retired, so a
		// proof made before change 24 is under another identifier.
		m.push(match (self.zero_knowledge, self.wrapper_derives_public) {
			(false, _) => 0,
			(true, true) => 3,
			(true, false) => 2,
		});
		m.extend_from_slice(&self.row.bytes());
		m
	}
}

pub const WALLET_MODE0: &str = "wallet/mode0";

#[derive(Debug)]
pub enum VerifyError {
	/// A public-input precheck of yugen-spec section 11.1.1 failed (`P8` or `C0`).
	Precheck(&'static str),
	Proof(String),
}

/// Transparent (not zero-knowledge) prover and verifier of one circuit. Used by tests and
/// measurements; the wallet uses [`ZkLeaf`].
pub struct PlainLeaf {
	pub id: StatementId,
	pub verifier: Verifier<StdHashSuite>,
	pub prover: Prover<OptimalPackedChallenge, StdHashSuite>,
}

impl PlainLeaf {
	pub fn setup(name: &'static str, cs: &binius_core::constraint_system::ConstraintSystem, log_inv_rate: usize) -> Self {
		Self::setup_row(name, cs, Row::of_build(log_inv_rate))
	}

	pub fn setup_row(name: &'static str, cs: &binius_core::constraint_system::ConstraintSystem, row: Row) -> Self {
		let verifier = row.verifier(cs.clone());
		let prover = Prover::setup(verifier.clone()).expect("prover setup");
		PlainLeaf { id: StatementId::with_row(name, cs, row, false), verifier, prover }
	}

	pub fn prove(&self, values: &ValueVec) -> Vec<u8> {
		self.try_prove(values).expect("prove")
	}

	/// The prover under a caller-chosen proof salt: for test vectors only.
	pub fn prove_with_salt(&self, values: &ValueVec, salt: [u8; binius_transcript::fiat_shamir::spbcs::SALT_BYTES]) -> Vec<u8> {
		let mut t = ProverTranscript::new(StdChallenger::default());
		t.bind_statement(salt, &self.id.bytes());
		self.prover.prove(values, &mut t).expect("prove");
		t.finalize()
	}

	/// Runs the prover on any value vector, satisfying or not.
	pub fn try_prove(&self, values: &ValueVec) -> Result<Vec<u8>, String> {
		let mut t = ProverTranscript::new(StdChallenger::default());
		t.bind_statement(crate::prove::fresh_salt(), &self.id.bytes());
		self.prover.prove(values, &mut t).map_err(|e| e.to_string())?;
		Ok(t.finalize())
	}

	pub fn verify_words(&self, inout: &[Word], proof: &[u8]) -> Result<(), VerifyError> {
		let mut t = VerifierTranscript::new(StdChallenger::default(), proof.to_vec());
		t.bind_statement(&self.id.bytes()).map_err(|e| VerifyError::Proof(e.to_string()))?;
		self.verifier.verify(inout, &mut t).map_err(|e| VerifyError::Proof(e.to_string()))?;
		t.finalize().map_err(|e| VerifyError::Proof(e.to_string()))
	}
}

/// Zero-knowledge prover and verifier of one circuit (Binius64's own zero-knowledge mode).
pub struct ZkLeaf {
	pub id: StatementId,
	pub verifier: ZKVerifier<StdHashSuite>,
	pub prover: ZKProver<OptimalPackedChallenge, StdHashSuite>,
}

impl ZkLeaf {
	/// The wrapper layout is the pin's (the lead architect's decision of 2026-11-19: committed
	/// derivation costs the wallet 2.3 to 2.9 times the proving time and 2 GB more, and the hazard
	/// it removed is removed in both layouts by the builder-word check, VENDOR.md change 8 a).
	pub fn setup(name: &'static str, cs: &binius_core::constraint_system::ConstraintSystem, log_inv_rate: usize) -> Self {
		Self::setup_with_derivation(name, cs, log_inv_rate, true)
	}

	/// `derive_public = true` is the pin's wrapper layout; `false` is committed derivation
	/// (`docs/parameters.md` section 3.2). The statement identifier distinguishes the two.
	pub fn setup_with_derivation(name: &'static str, cs: &binius_core::constraint_system::ConstraintSystem, log_inv_rate: usize, derive_public: bool) -> Self {
		Self::setup_row(name, cs, Row::of_build(log_inv_rate), derive_public)
	}

	pub fn setup_row(name: &'static str, cs: &binius_core::constraint_system::ConstraintSystem, row: Row, derive_public: bool) -> Self {
		let verifier = row.zk_verifier(cs.clone(), derive_public);
		let prover = ZKProver::setup(&verifier).expect("prover setup");
		let mut id = StatementId::with_row(name, cs, row, true);
		id.wrapper_derives_public = derive_public;
		ZkLeaf { id, verifier, prover }
	}

	/// Every mask and pad is drawn from the thread's operating-system-seeded cryptographic
	/// generator; the caller cannot supply another one (docs/zero-knowledge.md, F-4).
	pub fn prove(&self, values: &ValueVec) -> Vec<u8> {
		let mut t = ProverTranscript::new(StdChallenger::default());
		self.prover.prove_sig(values, &self.id.bytes(), rand::rng(), &mut t).expect("prove");
		t.finalize()
	}

	pub fn verify_words(&self, inout: &[Word], proof: &[u8]) -> Result<(), VerifyError> {
		let mut t = VerifierTranscript::new(StdChallenger::default(), proof.to_vec());
		self.verifier
			.verify_sig(inout, &self.id.bytes(), &mut t)
			.map_err(|e| VerifyError::Proof(e.to_string()))?;
		t.finalize().map_err(|e| VerifyError::Proof(e.to_string()))
	}
}

/// A fresh 80-byte proof salt from the thread's operating-system-seeded cryptographic generator
/// (`yugen-proofs/docs/qrom-compilation.md` section 2.1: one per proof, leaf and node alike).
pub fn fresh_salt() -> [u8; binius_transcript::fiat_shamir::spbcs::SALT_BYTES] {
	use rand::RngExt;
	let mut salt = [0u8; binius_transcript::fiat_shamir::spbcs::SALT_BYTES];
	rand::rng().fill(&mut salt);
	salt
}

fn public_words(p: &Public) -> Vec<Word> {
	p.words().into_iter().map(Word::from_u64).collect()
}

/// A leaf-proof verifier as the specification requires it: PC-1 and PC-2 on the public inputs
/// first, then the proof of the mode-0 circuit.
pub fn verify_wallet_plain(leaf: &PlainLeaf, consensus_auth_mode: u64, p: &Public, proof: &[u8]) -> Result<(), VerifyError> {
	p.precheck(consensus_auth_mode).map_err(VerifyError::Precheck)?;
	if consensus_auth_mode != 0 {
		return Err(VerifyError::Precheck("P8"));
	}
	leaf.verify_words(&public_words(p), proof)
}

pub fn verify_wallet_zk(leaf: &ZkLeaf, consensus_auth_mode: u64, p: &Public, proof: &[u8]) -> Result<(), VerifyError> {
	p.precheck(consensus_auth_mode).map_err(VerifyError::Precheck)?;
	if consensus_auth_mode != 0 {
		return Err(VerifyError::Precheck("P8"));
	}
	leaf.verify_words(&public_words(p), proof)
}

pub const WALLET_MODE1: &str = "wallet/mode1";

/// The leaf-proof verifier where mode 1 is in force: PC-1 and PC-2 on the public inputs first,
/// then the proof of the mode-1 circuit (`statement1`). `leaf` must be set up for that circuit
/// under [`WALLET_MODE1`].
pub fn verify_wallet1_plain(leaf: &PlainLeaf, consensus_auth_mode: u64, p: &Public, proof: &[u8]) -> Result<(), VerifyError> {
	p.precheck(consensus_auth_mode).map_err(VerifyError::Precheck)?;
	if consensus_auth_mode != 1 {
		return Err(VerifyError::Precheck("P8"));
	}
	leaf.verify_words(&public_words(p), proof)
}

pub fn verify_wallet1_zk(leaf: &ZkLeaf, consensus_auth_mode: u64, p: &Public, proof: &[u8]) -> Result<(), VerifyError> {
	p.precheck(consensus_auth_mode).map_err(VerifyError::Precheck)?;
	if consensus_auth_mode != 1 {
		return Err(VerifyError::Precheck("P8"));
	}
	leaf.verify_words(&public_words(p), proof)
}
