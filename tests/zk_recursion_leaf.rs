//! The circuit that verifies the zero-knowledge wallet leaf proof (parameters task B-1, B-2).
//!
//! Build with the frontend's fusion and common-subexpression passes off
//! (`ZKREC_PASSES=fusion,cse`): with them on the compile step alone passes the 6 GB rule of this
//! machine. The test is ignored by default because of its memory; run it through
//! `bench/guard.sh`.
#![cfg(feature = "recursion")]

mod common;

use binius_core::word::Word;
use binius_frontend::CircuitStat;
use binius_recursion::{Discharge, ZkRecording, ZkRecursiveCircuit};
use yugen_proof_b2::{
	prove::{WALLET_MODE0, ZkLeaf},
	statement,
	witness::{Public, Witness, fill},
};

const LEAF_LOG_INV_RATE: usize = 3;

#[test]
#[ignore = "about 5 GB resident; run under bench/guard.sh with ZKREC_PASSES=fusion,cse"]
fn the_bundle_side_circuit_accepts_a_real_zero_knowledge_leaf_proof() {
	// Prove one real leaf, then keep only what the circuit needs.
	let (verifier, id, inout, proof, other_inout) = {
		let st = statement::build(None);
		let vectors = common::load("statement");
		let v = &vectors[0];
		let public = Public::from_json(&v["public"]).unwrap();
		let witness = Witness::from_json(&v["witness"]).unwrap();
		let values = fill(&st, &public, &witness.raw(&public)).unwrap();
		let leaf = ZkLeaf::setup(WALLET_MODE0, st.circuit.constraint_system(), LEAF_LOG_INV_RATE);
		let proof = leaf.prove(&values);
		let words = |p: &Public| p.words().into_iter().map(Word::from_u64).collect::<Vec<_>>();
		let inout = words(&public);
		leaf.verify_words(&inout, &proof).unwrap();
		let mut other = public.clone();
		other.fee += 1;
		(leaf.verifier.clone(), leaf.id.bytes(), inout, proof, words(&other))
	};
	println!("ZKLEAF leaf proof {} bytes, {} public words", proof.len(), inout.len());
	if std::env::var_os("ZKREC_PASSES").is_none() {
		// SAFETY: the only test of this binary; the prover's threads read no environment.
		unsafe { std::env::set_var("ZKREC_PASSES", "fusion,cse") };
	}

	let recursive = ZkRecursiveCircuit::build(verifier, Some(&id), Discharge::Deferred).unwrap();
	let stat = CircuitStat::collect(recursive.circuit());
	println!(
		"ZKLEAF verifier circuit of the zero-knowledge leaf, three wiring evaluations deferred: {} gates, {} AND, {} BMUL, {} ZERO; {} deferred public words",
		stat.n_gates,
		stat.n_and_constraints,
		stat.n_bmul_constraints,
		stat.n_zero_constraints,
		recursive.n_deferred_words()
	);

	// The real proof satisfies the circuit; its public values are the leaf's 36 public words
	// followed by claims that hold.
	let witness = recursive.witness(&inout, proof.clone()).unwrap();
	assert_eq!(&witness.inout()[..inout.len()], &inout[..]);
	recursive.check_deferred(witness.inout()).unwrap();

	// The same proof under other public inputs does not.
	assert!(recursive.witness(&other_inout, proof.clone()).is_err());

	// A proof with one flipped byte does not (the byte is in the first commitment).
	let mut bad = proof.clone();
	bad[7] ^= 1;
	assert!(recursive.witness(&inout, bad).is_err());

	// A circuit built for another statement identifier refuses the proof: checked at toy size
	// in `vendor/binius64/crates/recursion/tests/zk_recursion.rs`.
}

/// The same verifier recorded with query groups (VENDOR.md change 43; parameters section 15):
/// the slot made of the residue and the stamped group holds on a real zero-knowledge leaf
/// proof, its public words are the leaf's 36 words followed by the claims the single circuit
/// exports, and it refuses another statement, a changed proof byte, a changed opening and a
/// changed private word of a group.
#[test]
#[ignore = "about 4.5 GB; run under bench/guard.sh"]
fn a_zero_knowledge_leaf_proof_verifies_as_a_residue_and_query_groups() {
	use std::rc::Rc;

	use yugen_proof_b2::groups::GroupedSlot;

	let (verifier, id, inout, proof, other_inout) = {
		let st = statement::build(None);
		let vectors = common::load("statement");
		let v = &vectors[0];
		let public = Public::from_json(&v["public"]).unwrap();
		let witness = Witness::from_json(&v["witness"]).unwrap();
		let values = fill(&st, &public, &witness.raw(&public)).unwrap();
		let leaf = ZkLeaf::setup(WALLET_MODE0, st.circuit.constraint_system(), LEAF_LOG_INV_RATE);
		let proof = leaf.prove(&values);
		let words = |p: &Public| p.words().into_iter().map(Word::from_u64).collect::<Vec<_>>();
		let inout = words(&public);
		leaf.verify_words(&inout, &proof).unwrap();
		let mut other = public.clone();
		other.fee += 1;
		(leaf.verifier.clone(), leaf.id.bytes(), inout, proof, words(&other))
	};
	for unit in [2usize, 5] {
		let shared = Rc::new(binius_recursion::Shared::new());
		let mut recording = ZkRecording::record_with(Rc::clone(&shared), &verifier, Some(&id), Discharge::Deferred, Some(unit)).unwrap();
		let groups = recording.take_query_groups().expect("the query phase is recorded as groups");
		drop(shared);
		let (slot, statement, shared) = recording.finish(true);
		let recorded = binius_recursion::build_shared(shared);
		let n_queries = groups.n_queries;
		let grouped = GroupedSlot::new(&recorded.circuit, groups);
		assert_eq!(grouped.groups.n_groups(), n_queries.div_ceil(unit));
		println!(
			"ZKLEAF with groups of {unit}: {} queries in {} groups; residue {} AND rows, group {} AND rows, slot {} AND rows",
			n_queries,
			grouped.groups.n_groups(),
			recorded.circuit.constraint_system().and_constraints.len(),
			grouped.groups.recorded.circuit.constraint_system().and_constraints.len(),
			grouped.cs.and_constraints.len()
		);
		let fill = |inout: &[Word], proof: Vec<u8>| {
			let mut filler = recorded.circuit.new_witness_filler();
			for (&wire, &word) in statement.iter().zip(inout) {
				filler[wire] = word;
			}
			let kept = slot.fill_groups(&verifier, Some(&id), &recorded.inputs, &mut filler, inout, proof, unit)?;
			recorded.circuit.populate_wire_witness(&mut filler).map_err(binius_recursion::Error::Unsatisfied)?;
			grouped.values(filler, &kept)
		};
		let values = fill(&inout, proof.clone()).unwrap();
		grouped.cs.verify(&values).unwrap();
		assert_eq!(&values.inout()[..inout.len()], &inout[..]);
		slot.check_deferred(&verifier, &values.inout()[inout.len()..]).unwrap();

		assert!(fill(&other_inout, proof.clone()).is_err(), "another statement");
		let mut bad = proof.clone();
		bad[7] ^= 1;
		assert!(fill(&inout, bad).is_err(), "a changed proof byte");
		let mut bad = proof.clone();
		let at = bad.len() * 2 / 3;
		bad[at] ^= 1;
		assert!(fill(&inout, bad).is_err(), "a changed opening byte");
		// A changed private word of the last group: the whole system no longer holds.
		let mut private = values.non_public().to_vec();
		let at = ((grouped.groups.n_groups() - 1) << grouped.layout.log_block) + 7;
		private[at] = Word(private[at].0 ^ 1);
		let changed = grouped.cs.value_vec_from_data(values.inout(), &private);
		assert!(grouped.cs.verify(&changed).is_err(), "a changed private word of a group");
	}
}
