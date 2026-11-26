//! Build requirements BR-1 to BR-4 of `yugen-proofs/docs/binius-johnson-row.md` section 5.3
//! (hypotheses H7 and H8' of its Lemma J3), on the wallet leaf, transparent and zero knowledge.
//! BR-5 and the node proof: `docs/parameters.md` section 9.6.

mod common;

use yugen_proof_b2::{
	prove::{PlainLeaf, WALLET_MODE0, ZkLeaf, verify_wallet_plain, verify_wallet_zk},
	statement,
	witness::{Public, Witness, fill},
};

use binius_iop::basefold::channel::opening_census;

fn vector(i: usize) -> (Public, Witness) {
	let vectors = common::load("statement");
	let v = &vectors[i];
	(Public::from_json(&v["public"]).unwrap(), Witness::from_json(&v["witness"]).unwrap())
}

/// BR-1: verifying one proof runs the batched opening exactly once, over every commitment the
/// verifier received. BR-2 (b): every commitment's round is an operand of a batched relation.
#[test]
fn one_batched_opening_a_proof_over_every_commitment() {
	let st = statement::build(None);
	let cs = st.circuit.constraint_system();
	let (public, witness) = vector(0);
	let values = fill(&st, &public, &witness.raw(&public)).unwrap();

	let plain = PlainLeaf::setup(WALLET_MODE0, cs, 3);
	let proof = plain.prove(&values);
	opening_census::take();
	verify_wallet_plain(&plain, 0, &public, &proof).unwrap();
	let calls = opening_census::take();
	assert_eq!(calls.len(), 1, "transparent leaf: one batched opening");
	let (n, rounds) = &calls[0];
	assert_eq!(*n, 1, "transparent leaf: one round commitment (the trace)");
	assert!((0..*n).all(|r| rounds.contains(&r)), "every commitment is in a relation: {rounds:?}");

	let zk = ZkLeaf::setup(WALLET_MODE0, cs, 3);
	let proof = zk.prove(&values);
	opening_census::take();
	verify_wallet_zk(&zk, 0, &public, &proof).unwrap();
	let calls = opening_census::take();
	assert_eq!(calls.len(), 1, "zero-knowledge leaf: one batched opening");
	let (n, rounds) = &calls[0];
	assert_eq!(*n, 2, "zero-knowledge leaf: two round commitments (pad and trace; wrapper and mask)");
	assert!((0..*n).all(|r| rounds.contains(&r)), "every commitment is in a relation: {rounds:?}");
	assert!(rounds.iter().all(|r| r < n), "no relation names a commitment outside the proof");
}

/// BR-3: a commitment root is read from the proof's own bytes: a proof in which the 32 bytes of
/// a root are replaced by the corresponding root of another valid proof of the same circuit is
/// refused. The first root of a proof is its first 32 bytes after nothing else (the trace root of
/// a transparent proof; the pad-and-trace root of a zero-knowledge one), read before any
/// challenge (`docs/transcript-binding.md`).
#[test]
fn a_root_taken_from_another_proof_is_refused() {
	let st = statement::build(None);
	let cs = st.circuit.constraint_system();
	let (public_a, witness_a) = vector(0);
	let (public_b, witness_b) = vector(1);
	let values_a = fill(&st, &public_a, &witness_a.raw(&public_a)).unwrap();
	let values_b = fill(&st, &public_b, &witness_b.raw(&public_b)).unwrap();

	let plain = PlainLeaf::setup(WALLET_MODE0, cs, 3);
	let (a, b) = (plain.prove(&values_a), plain.prove(&values_b));
	assert_ne!(a[..32], b[..32], "two witnesses commit to two roots");
	let mut swapped = a.clone();
	swapped[..32].copy_from_slice(&b[..32]);
	verify_wallet_plain(&plain, 0, &public_a, &a).unwrap();
	assert!(verify_wallet_plain(&plain, 0, &public_a, &swapped).is_err());

	let zk = ZkLeaf::setup(WALLET_MODE0, cs, 3);
	let (a, b) = (zk.prove(&values_a), zk.prove(&values_b));
	assert_ne!(a[..32], b[..32]);
	let mut swapped = a.clone();
	swapped[..32].copy_from_slice(&b[..32]);
	verify_wallet_zk(&zk, 0, &public_a, &a).unwrap();
	assert!(verify_wallet_zk(&zk, 0, &public_a, &swapped).is_err());
	// Two proofs of one witness under fresh masks and salts also differ in every root.
	let c = zk.prove(&values_a);
	assert_ne!(a[..32], c[..32]);
}

/// BR-4 (H7): the lift level of every oracle, the fold arities and the terminal dimension are
/// fixed when the verifier is set up from the constraint system, before any proof exists, and
/// two set-ups of one circuit agree.
#[test]
fn lift_levels_are_fixed_by_the_circuit_shape() {
	let st = statement::build(None);
	let cs = st.circuit.constraint_system();
	let shape = |zk: &ZkLeaf| {
		let f = zk.verifier.basefold_compiler().fri_params();
		(
			f.input_oracles().iter().map(|o| (o.log_lift, o.log_early_batch_size, o.log_later_batch_size)).collect::<Vec<_>>(),
			f.fold_arities().to_vec(),
			f.log_len(),
			f.log_batch_size(),
			f.n_test_queries(),
			f.index_bits(),
		)
	};
	let (one, two) = (ZkLeaf::setup(WALLET_MODE0, cs, 3), ZkLeaf::setup(WALLET_MODE0, cs, 3));
	let before = shape(&one);
	assert_eq!(before, shape(&two));
	// Referee condition C-4 (`johnson-row-referee-2.md` section 7): no committed level has
	// message dimension 1, i.e. the terminal dimension is at least 2 (`log_terminal_dim >= 1`),
	// at every rate the build has a leaf row for.
	for rate in [3usize, 4] {
		let zk = ZkLeaf::setup(WALLET_MODE0, cs, rate);
		let f = zk.verifier.basefold_compiler().fri_params();
		println!("BR-4 leaf shape at rate 1/{}: {} queries, log_terminal_dim {}, fold arities {:?}", 1 << rate, f.n_test_queries(), f.n_final_challenges(), f.fold_arities());
		assert!(f.n_final_challenges() >= 1, "the terminal dimension is at least 2");
		// Referee condition C-7: the leaf of the rate-1/16 row is proven and verified once.
		if rate == 4 {
			let (public, witness) = vector(0);
			let values = fill(&st, &public, &witness.raw(&public)).unwrap();
			let proof = zk.prove(&values);
			verify_wallet_zk(&zk, 0, &public, &proof).unwrap();
			println!("BR-4 leaf at rate 1/16: {} queries, proof {} bytes, verified", f.n_test_queries(), proof.len());
		}
	}
	// Proofs of two different witnesses verify under the same, unchanged parameters.
	for i in 0..2 {
		let (public, witness) = vector(i);
		let values = fill(&st, &public, &witness.raw(&public)).unwrap();
		let proof = one.prove(&values);
		verify_wallet_zk(&one, 0, &public, &proof).unwrap();
		assert_eq!(before, shape(&one));
	}
}

/// BR-5: the in-circuit verifier of a leaf proof performs one batched opening a verified proof,
/// over that proof's two commitments. The recorder runs the verifier's own code over the
/// builder channel, so the census counts what the circuit contains. (BR-1 on a node proof and
/// BR-5 on a merge slot are asserted by `recbench lnode` and `recbench lslot`, where the node
/// proofs are made.)
#[cfg(feature = "recursion")]
#[test]
fn the_recorded_leaf_verifier_opens_once() {
	use binius_recursion::{Discharge, Shared, ZkRecording};
	use std::rc::Rc;
	let st = statement::build(None);
	let cs = st.circuit.constraint_system();
	let verifier = yugen_proof_b2::params::Row::of_build(3).zk_verifier(cs.clone(), true);
	let mut id = yugen_proof_b2::prove::StatementId::new(WALLET_MODE0, cs, 3, true);
	id.wrapper_derives_public = true;
	opening_census::take();
	let shared = Rc::new(Shared::new());
	let recording = ZkRecording::record(Rc::clone(&shared), &verifier, Some(&id.bytes()), Discharge::Deferred).unwrap();
	let calls = opening_census::take();
	assert_eq!(calls.len(), 1, "one batched opening a recorded leaf verification");
	let (n, rounds) = &calls[0];
	assert_eq!(*n, 2, "over the leaf proof's two commitments");
	assert!((0..*n).all(|r| rounds.contains(&r)) && rounds.iter().all(|r| r < n));
	// Two verifications in one circuit: two openings, each over its own proof's commitments.
	let second = ZkRecording::record(Rc::clone(&shared), &verifier, Some(&id.bytes()), Discharge::Deferred).unwrap();
	let calls = opening_census::take();
	assert_eq!(calls.len(), 1);
	assert_eq!(calls[0].0, 2);
	drop((recording, second));
}
