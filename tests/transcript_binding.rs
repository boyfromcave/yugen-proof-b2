//! What a leaf proof is bound to: the statement identifier (circuit name, constraint-system
//! digest, rate, zero-knowledge flag, security level), every public word, and its own bytes.

mod common;

/// The rate (as `log_inv_rate`) the cases prove at, and the other rate of the "another rate"
/// case. A category 1 or pin build has rows at rates 1/2 and 1/4 and the cases run there, as
/// they always did. The `johnson` build has rows only at rates 1/8 and 1/16 (the candidate rows
/// of 111 and 82 queries; 107 and 80 before calculator revision 9, `params::Row::new`, `Level::Cat1Johnson`): `Row::new` refuses rates
/// 1/2 and 1/4 there, so in that build, and in that build only, the same cases run at the rows
/// it has. Nothing a case asserts differs between the builds.
#[cfg(not(feature = "johnson"))]
const RATE: usize = 1;
#[cfg(not(feature = "johnson"))]
const OTHER_RATE: usize = 2;
#[cfg(feature = "johnson")]
const RATE: usize = 3;
#[cfg(feature = "johnson")]
const OTHER_RATE: usize = 4;

use binius_core::word::Word;
use yugen_proof_b2::{
	cx::{Config, Group},
	params::{FieldId, Level, MerkleHash, Row},
	prove::{PlainLeaf, StatementId, WALLET_MODE0, ZkLeaf},
	statement,
	witness::{Public, Witness, fill},
};

fn instance() -> (Public, Witness) {
	let vectors = common::load("statement");
	let v = vectors.iter().find(|v| v["name"] == "valid-shape-1").unwrap();
	(Public::from_json(&v["public"]).unwrap(), Witness::from_json(&v["witness"]).unwrap())
}

fn words(p: &Public) -> Vec<Word> {
	p.words().into_iter().map(Word::from_u64).collect()
}

/// A proof for one circuit does not verify under another circuit with the same public inputs,
/// in either direction, although one witness satisfies both.
#[test]
fn a_proof_is_bound_to_its_circuit() {
	let (public, witness) = instance();
	let raw = witness.raw(&public);
	let a = statement::build(None);
	// Circuit B: the statement without the root check. Same public words, another system.
	let b = statement::build_with(Config { skip: Some(Group::Root), ..Config::default() });
	let (va, vb) = (fill(&a, &public, &raw).unwrap(), fill(&b, &public, &raw).unwrap());
	let (ca, cb) = (a.circuit.constraint_system(), b.circuit.constraint_system());
	let w = words(&public);

	let (la, lb) = (PlainLeaf::setup(WALLET_MODE0, ca, RATE), PlainLeaf::setup(WALLET_MODE0, cb, RATE));
	assert_ne!(la.id.cs_digest, lb.id.cs_digest);
	let (pa, pb) = (la.prove(&va), lb.prove(&vb));
	la.verify_words(&w, &pa).unwrap();
	lb.verify_words(&w, &pb).unwrap();
	assert!(la.verify_words(&w, &pb).is_err());
	assert!(lb.verify_words(&w, &pa).is_err());

	let (za, zb) = (ZkLeaf::setup(WALLET_MODE0, ca, RATE), ZkLeaf::setup(WALLET_MODE0, cb, RATE));
	let (qa, qb) = (za.prove(&va), zb.prove(&vb));
	za.verify_words(&w, &qa).unwrap();
	zb.verify_words(&w, &qb).unwrap();
	assert!(za.verify_words(&w, &qb).is_err());
	assert!(zb.verify_words(&w, &qa).is_err());
}

/// With the constraint system held fixed, each field of the identifier alone decides whether a
/// proof verifies: this is the binding the wrapper adds, since the library does not absorb any
/// of them.
#[test]
fn a_proof_is_bound_to_every_field_of_the_identifier() {
	let (public, witness) = instance();
	let st = statement::build(None);
	let values = fill(&st, &public, &witness.raw(&public)).unwrap();
	let cs = st.circuit.constraint_system();
	let w = words(&public);
	let mut leaf = PlainLeaf::setup(WALLET_MODE0, cs, RATE);
	let proof = leaf.prove(&values);
	leaf.verify_words(&w, &proof).unwrap();
	let good = leaf.id.clone();
	let row = good.row;
	let variants: Vec<(&str, StatementId)> = vec![
		("circuit name", StatementId { circuit: "wallet/mode1", ..good.clone() }),
		("constraint-system digest", {
			let mut id = good.clone();
			id.cs_digest[0] ^= 1;
			id
		}),
		("zero-knowledge flag", StatementId { zero_knowledge: true, ..good.clone() }),
		("row: level", StatementId { row: Row { level: if row.level == Level::Cat1 { Level::Pin96 } else { Level::Cat1 }, ..row }, ..good.clone() }),
		("row: round target", StatementId { row: Row { round_centibits: row.round_centibits + 1, ..row }, ..good.clone() }),
		("row: rate", StatementId { row: Row { log_inv_rate: OTHER_RATE as u8, ..row }, ..good.clone() }),
		("row: queries", StatementId { row: Row { n_queries: row.n_queries + 1, ..row }, ..good.clone() }),
		("row: grinding", StatementId { row: Row { grinding_bits: 1, ..row }, ..good.clone() }),
		("row: digest length", StatementId { row: Row { digest_bits: 264, ..row }, ..good.clone() }),
		("row: challenge field", StatementId { row: Row { field: if row.field == FieldId::Ghash128 { FieldId::GhashSq256 } else { FieldId::Ghash128 }, ..row }, ..good.clone() }),
		("row: tree bound", StatementId { row: Row { tree_proofs: row.tree_proofs + 1, ..row }, ..good.clone() }),
		("row: cell", StatementId { row: Row { cell_bits: if row.cell_bits == 128 { 256 } else { 128 }, ..row }, ..good.clone() }),
		("row: salt length", StatementId { row: Row { salt_bits: if row.salt_bits == 512 { 256 } else { 512 }, ..row }, ..good.clone() }),
		("row: cap layer", StatementId { row: Row { layer_cap: row.layer_cap + 1, ..row }, ..good.clone() }),
		("row: proximity parameter", StatementId { row: Row { proximity_m: if row.proximity_m == 10 { 0 } else { 10 }, ..row }, ..good.clone() }),
		("row: Merkle hash", StatementId { row: Row { merkle_hash: if row.merkle_hash == MerkleHash::Sha256 { MerkleHash::Blake3 } else { MerkleHash::Sha256 }, ..row }, ..good.clone() }),
		("row: stream", StatementId { row: Row { stream: if row.stream == yugen_proof_b2::params::Stream::Shake256 { yugen_proof_b2::params::Stream::Sha256Ctr } else { yugen_proof_b2::params::Stream::Shake256 }, ..row }, ..good.clone() }),
	];
	for (what, id) in variants {
		assert_ne!(id.bytes(), good.bytes());
		leaf.id = id;
		assert!(leaf.verify_words(&w, &proof).is_err(), "{what} is not bound");
	}
	leaf.id = good;
	leaf.verify_words(&w, &proof).unwrap();
	// A proof made at another rate is refused by this rate's verifier.
	let other = PlainLeaf::setup(WALLET_MODE0, cs, OTHER_RATE);
	assert!(leaf.verify_words(&w, &other.prove(&values)).is_err());
	// A proof for one row never verifies under another: a row of the same field and rate with
	// more queries. Each verifier refuses the other's proof, and a verifier set up for one row
	// refuses the other row's proof even when handed that proof's identifier.
	let more = Row { n_queries: row.n_queries + 16, ..row };
	let mut other = PlainLeaf::setup_row(WALLET_MODE0, cs, more);
	let other_proof = other.prove(&values);
	other.verify_words(&w, &other_proof).unwrap();
	assert!(leaf.verify_words(&w, &other_proof).is_err());
	assert!(other.verify_words(&w, &proof).is_err());
	other.id = leaf.id.clone();
	assert!(other.verify_words(&w, &proof).is_err(), "a verifier of another row accepts under a borrowed identifier");
	leaf.id.row = more;
	assert!(leaf.verify_words(&w, &other_proof).is_err(), "a verifier of another row accepts under a borrowed identifier");
}

#[test]
fn a_proof_is_bound_to_every_public_word_and_to_its_bytes() {
	let (public, witness) = instance();
	let st = statement::build(None);
	let values = fill(&st, &public, &witness.raw(&public)).unwrap();
	let cs = st.circuit.constraint_system();
	let w = words(&public);
	let plain = PlainLeaf::setup(WALLET_MODE0, cs, RATE);
	let zk = ZkLeaf::setup(WALLET_MODE0, cs, RATE);
	let (proof, zproof) = (plain.prove(&values), zk.prove(&values));
	assert_eq!(w.len(), statement::N_PUBLIC);
	for i in 0..w.len() {
		for bit in [0u32, 63] {
			let mut bad = w.clone();
			bad[i] = Word::from_u64(bad[i].as_u64() ^ (1 << bit));
			assert!(plain.verify_words(&bad, &proof).is_err(), "public word {i} bit {bit}");
			if bit == 0 {
				assert!(zk.verify_words(&bad, &zproof).is_err(), "public word {i} (zk)");
			}
		}
	}
	assert!(plain.verify_words(&w[..35], &proof).is_err());
	for (p, name) in [(&proof, "plain"), (&zproof, "zk")] {
		let step = p.len() / 97;
		let mut refused = 0;
		for at in (0..p.len()).step_by(step) {
			let mut bad = p.to_vec();
			bad[at] ^= 0x40;
			let res = std::panic::catch_unwind(|| {
				if name == "plain" { plain.verify_words(&w, &bad).is_err() } else { zk.verify_words(&w, &bad).is_err() }
			});
			assert!(res.unwrap_or(true), "{name}: byte {at} changed and the proof verifies");
			refused += 1;
		}
		assert!(plain.verify_words(&w, &p[..p.len() - 1]).is_err() || name == "zk");
		println!("{name}: {refused} single-byte changes refused");
	}
}
