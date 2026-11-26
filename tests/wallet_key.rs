//! The stored prover key (`src/artefact.rs`): a proof made from it verifies under a verifier
//! set up the ordinary way, has the ordinary size, and a key that does not belong to the
//! statement is refused.

use std::io::Cursor;

use binius_core::word::Word;
use yugen_proof_b2::{
	artefact::{Expected, KeyError, WalletProver, write_prover_key},
	params::{Level, Row},
	prove::{StatementId, WALLET_MODE0, ZkLeaf},
	statement,
	witness::{Public, Witness, fill},
};

fn instance() -> (Public, Witness) {
	let path = format!("{}/vectors/statement.json", env!("CARGO_MANIFEST_DIR"));
	let v: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
	let v = v["vectors"].as_array().unwrap().iter().find(|v| v["name"] == "valid-shape-1").unwrap().clone();
	(Public::from_json(&v["public"]).unwrap(), Witness::from_json(&v["witness"]).unwrap())
}

fn load(key: &[u8], expected: &Expected) -> Result<WalletProver, KeyError> {
	WalletProver::load_from(|| Ok((Cursor::new(key), key.len() as u64)), expected)
}

/// Fold-round trees of the wallet leaf proof at the pin's rate 1/8 row.
const FOLD_TREES: usize = 3;

#[test]
fn a_proof_from_the_stored_key_verifies_and_wrong_keys_are_refused() {
	const RATE: usize = 3;
	let (public, witness) = instance();
	let st = statement::build(None);
	let values = fill(&st, &public, &witness.raw(&public)).unwrap();
	let cs = st.circuit.constraint_system();
	// The ordinary way: `ZkLeaf::setup`, the shipped wrapper layout.
	let leaf = ZkLeaf::setup(WALLET_MODE0, cs, RATE);
	let ordinary = leaf.prove(&values);

	let mut key = Vec::new();
	let key_digest = write_prover_key(&leaf.id, &leaf.verifier, &mut key).unwrap();
	let expected = Expected { id: leaf.id.clone(), key_digest };

	let prover = load(&key, &expected).unwrap_or_else(|e| panic!("load: {e:?}"));
	let words: Vec<Word> = public.words().into_iter().map(Word::from_u64).collect();
	let proof = prover.prove(&values);
	leaf.verify_words(&words, &proof).expect("the stored key's proof verifies");
	// A proof's length depends on its query positions (repeated positions are opened once,
	// VENDOR.md change 34); the expanded tapes, one opening a query, have one length.
	binius_iop_prover::merkle_channel::measurement::expand_repeated_openings(true);
	let (expanded, expanded_ordinary) = (prover.prove(&values), leaf.prove(&values));
	binius_iop_prover::merkle_channel::measurement::expand_repeated_openings(false);
	assert_eq!(expanded.len(), expanded_ordinary.len(), "same size as the ordinary prover's proof, opening for opening");
	assert!(proof.len() <= expanded.len() && ordinary.len() <= expanded.len());
	if Row::build_level() == Level::Pin96 {
		// 283,216 before VENDOR.md change 24 (W-1); 283,152 after it; plus the proof
		// salt of the spBCS transcript (change 31); plus the 256-bit salts of the fold-round
		// trees (change 35): 32 bytes on each of the 116 openings of each of FOLD_TREES trees.
		assert_eq!(expanded.len(), 283_152 + binius_transcript::fiat_shamir::spbcs::SALT_BYTES + FOLD_TREES * 116 * 32);
	}
	// Fresh randomness every proof: two proofs of one witness differ.
	assert_ne!(proof, prover.prove(&values));
	// A wrong public input is still refused.
	let mut bad = words.clone();
	bad[0] = Word::from_u64(bad[0].as_u64() ^ 1);
	assert!(leaf.verify_words(&bad, &proof).is_err());

	// Not the published file.
	let mut other = expected.clone();
	other.key_digest[0] ^= 1;
	assert!(matches!(load(&key, &other), Err(KeyError::KeyDigest)));

	// Another statement: verifying key, row, wrapper layout, circuit name. The file digest is
	// the right one in each case, so the refusal comes from the statement binding.
	let mut other = expected.clone();
	other.id.cs_digest[5] ^= 0x40;
	assert!(matches!(load(&key, &other), Err(KeyError::Statement)));
	let mut other = expected.clone();
	// Another row of the build: rate 1/4, or 1/16 in the `johnson` build (no row at 1/4 there).
	other.id.row = Row::of_build(if cfg!(feature = "johnson") { RATE + 1 } else { RATE - 1 });
	assert!(matches!(load(&key, &other), Err(KeyError::Statement)));
	let mut other = expected.clone();
	other.id.wrapper_derives_public = false;
	assert!(matches!(load(&key, &other), Err(KeyError::Statement)));
	let mut other = expected.clone();
	other.id.circuit = "wallet/mode1";
	assert!(matches!(load(&key, &other), Err(KeyError::Statement)));

	// A key whose constraint system was altered, republished under its own digest and carrying
	// the right identifier: refused, because the system's digest is not the verifying key.
	let mut forged = key.clone();
	let at = forged.len() / 4; // inside the constraint system section
	forged[at] ^= 1;
	let forged_digest: [u8; 32] = <sha2_digest::Sha as digest::Digest>::digest(&forged).into();
	let other = Expected { id: leaf.id.clone(), key_digest: forged_digest };
	assert!(matches!(load(&forged, &other), Err(KeyError::VerifyingKey | KeyError::Malformed(_))));

	// Truncated.
	let cut = &key[..key.len() - 9];
	let cut_digest: [u8; 32] = <sha2_digest::Sha as digest::Digest>::digest(cut).into();
	assert!(load(cut, &Expected { id: leaf.id.clone(), key_digest: cut_digest }).is_err());
}

mod sha2_digest {
	use binius_hash::{HashSuite, StdHashSuite};
	pub type Sha = <StdHashSuite as HashSuite>::LeafHash;
}
