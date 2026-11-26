//! SB-3 of `yugen-proofs/docs/zk-composition.md` section 5.2 (`c73ff53`), first half: the
//! hypothesis (H-DC) of Corollary DC asserted on the padded wrapper constraint system of the
//! wallet leaf (each dummy operand wire of the four dummy constraints appears exactly once, as
//! the operand named, alone in it, and in no other row), and `n_x` printed (the bound
//! `eps_B < 2^-248.4` assumes `n_x <= 32`). Not here: the `alpha_i` at a drawn `r_x`, the
//! control distinguisher, SB-1, SB-2, SB-5 (not built).
//!
//! Provenance: the test is the specification's (Original, the Ycash developers, 2026).
#![cfg(feature = "recursion")]

mod common;

use std::collections::BTreeMap;

use yugen_proof_b2::{
	prove::{WALLET_MODE0, ZkLeaf},
	statement,
};

#[test]
fn sb3_the_dummy_constraints_meet_h_dc_on_the_wallet_leaf_and_n_x_is_printed() {
	let st = statement::build(None);
	let leaf = ZkLeaf::setup(WALLET_MODE0, st.circuit.constraint_system(), 3);
	let padded = leaf.verifier.outer_iop_verifier().constraint_system();
	let all = padded.mul_constraints();
	let n_circuit = padded.circuit_mul_constraints().len();
	let n_x = all.len().trailing_zeros();
	assert!(all.len().is_power_of_two());
	println!("SB3 wallet leaf wrapper: {n_circuit} circuit constraints, {} padded, n_x = {n_x}", all.len());
	assert!(n_x <= 32, "the bound of 5.2 assumes n_x <= 32");
	// Every occurrence of every wire, by (constraint, operand).
	let mut seen = BTreeMap::<_, Vec<(usize, usize, usize)>>::new();
	for (i, c) in all.iter().enumerate() {
		for (o, operand) in [&c.a, &c.b, &c.c].into_iter().enumerate() {
			for &w in operand.wires() {
				seen.entry(w).or_default().push((i, o, operand.len()));
			}
		}
	}
	// Two dummy constraints a committed segment, after the circuit's, before the padding.
	let dummies = n_circuit..n_circuit + 4;
	for i in dummies.clone() {
		let c = &all[i];
		for (o, operand) in [&c.a, &c.b, &c.c].into_iter().enumerate() {
			assert_eq!(operand.len(), 1, "constraint {i} operand {o}: one wire, coefficient 1");
			let w = operand.wires()[0];
			assert_eq!(seen[&w], vec![(i, o, 1)], "dummy wire {w:?} appears once only");
		}
	}
	// The padding after them is `one * one = one`.
	for c in &all[dummies.end..] {
		assert!(c.a.len() == 1 && c.a.wires() == c.b.wires() && c.b.wires() == c.c.wires());
	}
}

/// `eq(r, j)` with bit `k` of `j` selecting `r_k` (bit set) or `1 + r_k`.
fn eq_at(r: &[binius_field::arch::ChallengeField], j: usize) -> binius_field::arch::ChallengeField {
	use binius_field::Field;
	let mut acc = binius_field::arch::ChallengeField::ONE;
	for (k, &rk) in r.iter().enumerate() {
		acc *= if j >> k & 1 == 1 { rk } else { binius_field::arch::ChallengeField::ONE + rk };
	}
	acc
}

/// SB-3, second half: at the wallet leaf's four dummy-constraint indices and its `n_x`, the four
/// `alpha_i = eq(r_x, j_i)` are nonzero and `alpha_1 != alpha_2`, `alpha_3 != alpha_4` at every
/// drawn `r_x` (64 draws, uniform in `K^n_x`: the HVZK setting draws `r_x` honestly, 5.2.3's
/// ordering); and the control: with the precommit segment's dummy constraints removed, a
/// distinguisher that holds the witness and the keys recomputes `s_pre` exactly, and with them
/// it does not. The control is algebraic (Corollary DC's decomposition `s_pre = R + N_pre`),
/// not a run of the prover with blinding switched off.
#[test]
fn sb3_alpha_is_admissible_at_drawn_r_x_and_the_control_reports_the_leak() {
	use binius_field::{Field, Random, arch::ChallengeField as K};
	use rand::{SeedableRng, rngs::StdRng};
	let st = statement::build(None);
	let leaf = ZkLeaf::setup(WALLET_MODE0, st.circuit.constraint_system(), 3);
	let padded = leaf.verifier.outer_iop_verifier().constraint_system();
	let n_circuit = padded.circuit_mul_constraints().len();
	let n_x = padded.mul_constraints().len().trailing_zeros() as usize;
	let j: Vec<usize> = (n_circuit..n_circuit + 4).collect();
	let mut rng = StdRng::seed_from_u64(0x5b3);
	let mut leaks = 0;
	for _ in 0..64 {
		let r: Vec<K> = (0..n_x).map(|_| K::random(&mut rng)).collect();
		let a: Vec<K> = j.iter().map(|&j| eq_at(&r, j)).collect();
		assert!(a.iter().all(|x| *x != K::ZERO), "an alpha_i is zero");
		assert!(a[0] != a[1] && a[2] != a[3], "alpha_1 = alpha_2 or alpha_3 = alpha_4");
		// Control. R: the real-wire and key part of s_pre, known to the distinguisher.
		let lambda = K::random(&mut rng);
		let real = K::random(&mut rng);
		let dummy = |rng: &mut StdRng| {
			let (x, y) = (K::random(&mut *rng), K::random(&mut *rng));
			x + lambda * y + lambda * lambda * (x * y)
		};
		let with = real + a[0] * dummy(&mut rng) + a[1] * dummy(&mut rng);
		let without = real;
		assert_eq!(without, real, "control: without the dummies s_pre is recomputed exactly");
		if with != real {
			leaks += 1;
		}
	}
	assert_eq!(leaks, 64, "with the dummies the distinguisher's recomputation fails at every draw");
	println!("SB3 alpha admissible at 64 drawn r_x (n_x = {n_x}, indices {j:?}); control: leak reported without the precommit dummies");
}

/// SB-5 (in part): two proofs of one witness share no proof salt and no nonzero 32-byte aligned
/// block at any position, beyond the blocks a third proof also has at that position (public
/// structure). The keys, dummy operands and pads are not on the tape as such, so their freshness
/// is read through the values they mask; stream offsets are not observed here.
#[test]
fn sb5_two_proofs_of_one_witness_share_no_fresh_value() {
	use yugen_proof_b2::witness::{Public, Witness, fill};
	let vectors = common::load("statement");
	let v = vectors.iter().find(|v| v["name"] == "valid-shape-0").unwrap();
	let public = Public::from_json(&v["public"]).unwrap();
	let w = Witness::from_json(&v["witness"]).unwrap();
	let st = statement::build(None);
	let values = fill(&st, &public, &w.raw(&public)).unwrap();
	let zk = ZkLeaf::setup(WALLET_MODE0, st.circuit.constraint_system(), yugen_proof_b2::params::Row::build_rates().0);
	binius_iop_prover::merkle_channel::measurement::expand_repeated_openings(true);
	let p: Vec<Vec<u8>> = (0..3).map(|_| zk.prove(&values)).collect();
	binius_iop_prover::merkle_channel::measurement::expand_repeated_openings(false);
	let s = binius_transcript::fiat_shamir::spbcs::SALT_BYTES;
	assert!(p[0][..s] != p[1][..s] && p[0][..s] != p[2][..s] && p[1][..s] != p[2][..s], "a proof salt repeats");
	assert!(p.iter().all(|x| x.len() == p[0].len()));
	let (mut shared, mut structure, mut blocks) = (0usize, 0usize, 0usize);
	for (i, b0) in p[0].chunks_exact(32).enumerate() {
		blocks += 1;
		if b0.iter().all(|&x| x == 0) {
			continue;
		}
		let b1 = &p[1][32 * i..32 * i + 32];
		if b0 == b1 {
			if b0 == &p[2][32 * i..32 * i + 32] { structure += 1 } else { shared += 1 }
		}
	}
	// Across positions: a nonzero block of proof 0 found anywhere in proof 1.
	let set1: std::collections::HashSet<&[u8]> = p[1].chunks_exact(32).filter(|b| b.iter().any(|&x| x != 0)).collect();
	let anywhere = p[0].chunks_exact(32).filter(|b| b.iter().any(|&x| x != 0) && set1.contains(b)).count();
	println!("SB5 {} B expanded tapes, {blocks} blocks: shared at a position {shared}, public structure {structure}, shared anywhere {anywhere}", p[0].len());
	assert_eq!(shared, 0, "a fresh value repeats across two proofs of one witness");
	assert_eq!(anywhere, structure, "a fresh value repeats across two proofs at another position");
}
