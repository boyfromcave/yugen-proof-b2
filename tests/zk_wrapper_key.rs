//! RT-B9 of the guest-equivalence review (`yugen-proofs/docs/b-guest-equivalence-review.md`
//! section 4) at toy size: the leaf slot's zero-knowledge wrapper checks `claim = ciphertext -
//! key` with the key a wire of the inner proof's precommit segment that the verifier does not
//! hold (`vendor/binius64/crates/recursion/src/zk.rs`, `verify_multi_oracle_relation`); that
//! segment is opened by a deferred claim, checked natively after the slot
//! (`ZkSlot::check_deferred`). A key that disagrees with the ciphertext in one element makes
//! the precommit segment's evaluation other than the claimed one: here the deferred
//! precommit claim's value is changed in one element and the deferred check refuses it, while
//! the honest claims pass.
//!
//! What this test does not do: re-prove an inner proof with a prover that writes a
//! disagreeing key (the pinned prover always writes `key = ciphertext - claim`); the refusal
//! is shown at the deferred claim that such a proof would have to carry.
//!
//! Provenance: Original (the Ycash developers, 2026); the toy statement follows
//! `vendor/binius64/crates/recursion/tests/zk_recursion.rs` (VENDOR.md change 6).
#![cfg(feature = "recursion")]

use binius_core::word::Word;
use binius_field::arch::OptimalPackedChallenge;
use binius_frontend::CircuitBuilder;
use binius_hash::StdHashSuite;
use binius_prover::zk_config::ZKProver;
use binius_recursion::{Discharge, ZkRecursiveCircuit, symbolic::ELEM_WIRES};
use binius_transcript::ProverTranscript;
use binius_verifier::{config::StdChallenger, zk_config::ZKVerifier};
use rand::{SeedableRng, rngs::StdRng};

const MESSAGE: &[u8] = b"rt-b9 toy statement identifier";

#[test]
#[ignore = "about 4 GB while the recursive circuit compiles; run under bench/guard.sh"]
fn rtb9_a_precommit_claim_off_by_one_element_is_refused_by_the_deferred_check() {
	let b = CircuitBuilder::new();
	let input: [_; 2] = std::array::from_fn(|_| b.add_inout());
	let secret = b.add_witness();
	let mut acc = b.band(b.bxor(input[0], secret), input[1]);
	for round in 0..24 {
		let mixed = b.band(b.bxor(acc, secret), input[round % 2]);
		acc = b.bxor(b.shl(mixed, 7), b.shr(acc, 3));
	}
	b.mark_inout(acc);
	let circuit = b.build();
	let mut filler = circuit.new_witness_filler();
	filler[input[0]] = Word::from_u64(0x0123_4567_89ab_cdef);
	filler[input[1]] = Word::from_u64(0xfedc_ba98_7654_3210);
	filler[secret] = Word::from_u64(0x5eed);
	circuit.populate_wire_witness(&mut filler).unwrap();
	let witness = filler.into_value_vec();
	let verifier = ZKVerifier::<StdHashSuite>::setup(circuit.constraint_system().clone(), 3).unwrap();
	let prover = ZKProver::<OptimalPackedChallenge, StdHashSuite>::setup(&verifier).unwrap();
	let mut transcript = ProverTranscript::new(StdChallenger::default());
	prover.prove_sig(&witness, MESSAGE, StdRng::seed_from_u64(9), &mut transcript).unwrap();
	let proof = transcript.finalize();

	if std::env::var_os("ZKREC_PASSES").is_none() {
		// SAFETY: the only test of this binary; nothing else reads the environment meanwhile.
		unsafe { std::env::set_var("ZKREC_PASSES", "fusion,cse") };
	}
	let recursive = ZkRecursiveCircuit::build(verifier, Some(MESSAGE), Discharge::Deferred).unwrap();
	let values = recursive.witness(witness.inout(), proof).unwrap();
	let inout = values.inout().to_vec();
	recursive.check_deferred(&inout).unwrap();

	// Where the claims sit: `inner inputs | inner value` (the inner block), then `r_x | lambda |
	// per segment (public, precommit, private): point, value`.
	let (n_inner_inputs, n_r_x, n_point) = recursive.slot().claim_layout().expect("deferred");
	let n = witness.inout().len();
	let inner_words = ELEM_WIRES * (n_inner_inputs + 1);
	let elem = |e: usize| n + inner_words + ELEM_WIRES * e;
	let public_value = elem(n_r_x + 1 + n_point[0]);
	let precommit_value = elem(n_r_x + 1 + n_point[0] + 1 + n_point[1]);
	let private_value = elem(n_r_x + 1 + n_point[0] + 1 + n_point[1] + 1 + n_point[2]);
	assert_eq!(private_value + ELEM_WIRES, inout.len(), "the layout covers the deferred words");
	for (at, what) in [(precommit_value, "the precommit (key) claim"), (public_value, "the public claim"), (private_value, "the private claim")] {
		for word in 0..ELEM_WIRES {
			let mut bad = inout.clone();
			bad[at + word] = Word(bad[at + word].0 ^ 1);
			assert!(recursive.check_deferred(&bad).is_err(), "{what}, word {word}");
		}
	}
}
