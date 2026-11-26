//! The programmed transcript of VENDOR.md change 48 (feature `programmed-transcript`, tests only):
//! the groundwork of the simulator tests SB-1 and SB-2 (`yugen-proofs` `docs/zk-composition.md`
//! 5.2.5). Challenges come from a seed, not from the transcript; the verifier replays the same
//! seed. What is shown here: the real zero-knowledge prover and the unmodified verifier agree
//! under a programmed transcript at a toy statement and at the wallet leaf; another seed is
//! refused; the challenges a prover sees are the seed's whatever the witness (the property a
//! simulator relies on); the ledger of observed and sampled bytes is the same on both sides, so
//! each prover message is an event a test can tag. SB-1's witness-free simulator and SB-2's
//! determined-value replay are built on this and are not here (`docs/parameters.md` 20).
#![cfg(feature = "programmed-transcript")]

use binius_core::{constraint_system::ValueVec, word::Word};
use binius_frontend::CircuitBuilder;
use binius_transcript::{
	ProverTranscript, VerifierTranscript,
	fiat_shamir::programmed::{Event, Ledger, ProgrammedChallenger},
};
use yugen_proof_b2::{
	prove::ZkLeaf,
	statement04,
	witness04::{Public, Witness, fill},
};

fn prove(leaf: &ZkLeaf, values: &ValueVec, seed: &[u8]) -> (Vec<u8>, Ledger) {
	let (c, ledger) = ProgrammedChallenger::new(seed);
	let mut t = ProverTranscript::new(c);
	leaf.prover.prove_sig(values, &leaf.id.bytes(), rand::rng(), &mut t).expect("prove");
	(t.finalize(), ledger)
}

fn verify(leaf: &ZkLeaf, inout: &[Word], proof: &[u8], seed: &[u8]) -> (Result<(), String>, Ledger) {
	let (c, ledger) = ProgrammedChallenger::new(seed);
	let mut t = VerifierTranscript::new(c, proof.to_vec());
	let r = leaf.verifier.verify_sig(inout, &leaf.id.bytes(), &mut t).map_err(|e| e.to_string());
	let r = r.and_then(|()| t.finalize().map_err(|e| e.to_string()));
	(r, ledger)
}

fn sampled(l: &Ledger) -> Vec<Vec<u8>> {
	l.borrow().iter().filter_map(|e| if let Event::Sampled(v) = e { Some(v.clone()) } else { None }).collect()
}

/// Toy statement: `y = x AND (x XOR k)` for a public `y`.
fn toy(x: u64) -> (ZkLeaf, ValueVec, Vec<Word>) {
	let b = CircuitBuilder::new();
	let y = b.add_inout();
	let xw = b.add_witness();
	let k = b.add_constant_64(0x5a5a_0f0f_3c3c_9696);
	let z = b.band(xw, b.bxor(xw, k));
	b.assert_eq("toy", z, y);
	let c = b.build();
	let mut f = c.new_witness_filler();
	f[xw] = Word::from_u64(x);
	f[y] = Word::from_u64(x & (x ^ 0x5a5a_0f0f_3c3c_9696));
	c.populate_wire_witness(&mut f).unwrap();
	let values = f.into_value_vec();
	let inout = values.inout().to_vec();
	(ZkLeaf::setup("toy/programmed", c.constraint_system(), 3), values, inout)
}

fn check(leaf: &ZkLeaf, values: &ValueVec, inout: &[Word], what: &str) -> usize {
	let (proof, pl) = prove(leaf, values, b"seed-1");
	let (ok, vl) = verify(leaf, inout, &proof, b"seed-1");
	ok.unwrap_or_else(|e| panic!("{what}: programmed proof refused: {e}"));
	// Both sides draw the same challenges and observe the same bytes.
	assert_eq!(*pl.borrow(), *vl.borrow(), "{what}: ledgers differ");
	let (bad, _) = verify(leaf, inout, &proof, b"seed-2");
	assert!(bad.is_err(), "{what}: accepted under another seed");
	// The default (spBCS) verifier refuses a programmed proof.
	assert!(leaf.verify_words(inout, &proof).is_err(), "{what}");
	let n = pl.borrow().len();
	println!("PROGRAMMED {what}: proof {} B, {n} ledger events, {} sampled bytes", proof.len(), sampled(&pl).iter().map(Vec::len).sum::<usize>());
	n
}

#[test]
fn toy_statement_under_a_programmed_transcript() {
	let (leaf, v1, io1) = toy(0x0123_4567_89ab_cdef);
	check(&leaf, &v1, &io1, "toy");
	// The challenges are the seed's: two witnesses (and two public inputs), one challenge stream.
	let (_, v2, _) = toy(0xfedc_ba98_7654_3210);
	let (_, l1) = prove(&leaf, &v1, b"seed-1");
	let (_, l2) = prove(&leaf, &v2, b"seed-1");
	assert_eq!(sampled(&l1), sampled(&l2), "challenges depend on the witness");
	assert_ne!(*l1.borrow(), *l2.borrow(), "prover messages do not depend on the witness?");
}

#[test]
fn wallet_leaf_under_a_programmed_transcript() {
	let path = format!("{}/vectors/0.4.5/statement.json", env!("CARGO_MANIFEST_DIR"));
	let all: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
	let pick = |name: &str| {
		let v = all["vectors"].as_array().unwrap().iter().find(|v| v["name"] == name).unwrap();
		(Public::from_json(&v["public"]).unwrap(), Witness::from_json(&v["witness"]).unwrap())
	};
	let st = statement04::build(None);
	let leaf = ZkLeaf::setup("wallet/mode0/0.4", st.circuit.constraint_system(), 3);
	let (p1, w1) = pick("valid-shape-1");
	let v1 = fill(&st, &p1, &w1.raw(&p1)).unwrap();
	let io1: Vec<Word> = p1.words().into_iter().map(Word::from_u64).collect();
	check(&leaf, &v1, &io1, "wallet leaf 0.4");
	let (p2, w2) = pick("valid-shape-2");
	let v2 = fill(&st, &p2, &w2.raw(&p2)).unwrap();
	let (_, l1) = prove(&leaf, &v1, b"seed-1");
	let (_, l2) = prove(&leaf, &v2, b"seed-1");
	assert_eq!(sampled(&l1), sampled(&l2), "challenges depend on the witness");
}
