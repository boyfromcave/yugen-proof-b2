//! Pad independence (Lemma 7.2 of the Binius64 Blueprint) through the code, at the real sizes
//! of the wallet leaf proof (docs/zero-knowledge.md, finding F-5 (a)).
//!
//! For every zero-knowledge round oracle of the leaf's proof system, at the leaf's real length
//! and query count `q`: the `q` pad coordinates, encoded by the real encoder in the committed
//! (relabeled) order, give a `q x q` matrix of full rank at the positions `0..q` and at random
//! sets of `q` distinct codeword positions. So any `q` opened symbols of `Enc(M_r)` are uniform
//! and independent of the rest of the round oracle. Without the relabeling the rank collapses at
//! the low positions, which is the pitfall of a linear evaluation domain.

use std::collections::BTreeSet;

use binius_compute::GlobalAllocator;
use binius_field::{Field, Ghash128b as F, PackedGhash1x128b as P, arithmetic_traits::InvertOrZero};
use binius_iop::basefold::layout::zk_commit_index;
use binius_math::{
	FieldBuffer,
	ntt::{NeighborsLastSingleThread, domain_context::GaoMateerOnTheFly},
	reed_solomon::ReedSolomonCode,
};
use yugen_proof_b2::statement;

fn rank(mut rows: Vec<Vec<F>>) -> usize {
	let n_cols = rows.first().map_or(0, Vec::len);
	let mut rank = 0;
	for col in 0..n_cols {
		let Some(pivot) = (rank..rows.len()).find(|&row| rows[row][col] != F::ZERO) else {
			continue;
		};
		rows.swap(rank, pivot);
		let inverse = rows[rank][col].invert_or_zero();
		let pivot_row = rows[rank].clone();
		for (index, row) in rows.iter_mut().enumerate() {
			if index != rank && row[col] != F::ZERO {
				let factor = row[col] * inverse;
				for (entry, &pivot_entry) in row[col..].iter_mut().zip(&pivot_row[col..]) {
					*entry -= factor * pivot_entry;
				}
			}
		}
		rank += 1;
	}
	rank
}

fn check(log_inv_rate: usize) {
	let built = statement::build(None);
	// The pin's wrapper layout (derived wires public): its second round oracle is 2^17 wires.
	// With committed derivation (VENDOR.md change 8) that round is 2^20 wires, and this test
	// then needs more than 12 GB: at that size it is **not run** (2026-11-19). The property
	// tested is the encoder's at a round's length and query count; round 1 is the same in both
	// layouts.
	let verifier = yugen_proof_b2::params::Row::of_build(log_inv_rate).zk_verifier(built.circuit.constraint_system().clone(), true);
	let compiler = verifier.basefold_compiler();
	let q = compiler.fri_params().n_test_queries();
	let mut n_zk = 0;
	for (round, layout) in compiler.layouts().iter().enumerate() {
		if !layout.is_zk {
			continue;
		}
		n_zk += 1;
		assert_eq!(layout.pad_len, q, "round {round}: one pad coordinate per query");
		let log_len = layout.log_len;
		let code = ReedSolomonCode::<F>::new(log_len, log_inv_rate);
		let ntt = NeighborsLastSingleThread::new(GaoMateerOnTheFly::<F>::generate(code.log_len()));

		// One pad coordinate is encoded at a time and only the opened positions of its codeword
		// are kept (fifteenth agent, 2026-11-20): the assertions are the ones this test always
		// made, on the same codewords and the same position sets; holding all `q` codewords of
		// a round at once, twice, took 12.67 GiB at the category 1 rows (`docs/parameters.md`
		// 11.5) and now takes one codeword.
		let low = (0..q).collect::<Vec<_>>();
		let mut x = 0x9e37_79b9_7f4a_7c15u64 ^ (round as u64);
		let mut next = || {
			x ^= x << 13;
			x ^= x >> 7;
			x ^= x << 17;
			(x % (1u64 << code.log_len())) as usize
		};
		let random_sets = (0..6)
			.map(|_| {
				let mut positions = BTreeSet::new();
				while positions.len() < q {
					positions.insert(next());
				}
				positions.into_iter().collect::<Vec<_>>()
			})
			.collect::<Vec<_>>();
		// `opened[set][coordinate][position]`: the codeword of the coordinate at the set's positions.
		let encode_at = |relabel: bool, sets: &[&Vec<usize>]| {
			let mut opened = vec![Vec::with_capacity(q); sets.len()];
			for coordinate in layout.pad() {
				let mut message = FieldBuffer::<P>::zeros(log_len);
				let at = if relabel { zk_commit_index(coordinate, log_len) } else { coordinate };
				message.set(at, F::ONE);
				let codeword = code.encode_batch(&ntt, message.as_view(), 0, &GlobalAllocator);
				for (set, opened) in sets.iter().zip(&mut opened) {
					opened.push(set.iter().map(|&position| codeword.get(position)).collect::<Vec<F>>());
				}
			}
			opened
		};
		// The matrix of the original test has a row per position and a column per coordinate.
		let rank_of = |by_coordinate: &Vec<Vec<F>>| rank((0..q).map(|position| by_coordinate.iter().map(|column| column[position]).collect()).collect());

		let sets = std::iter::once(&low).chain(&random_sets).collect::<Vec<_>>();
		let opened = encode_at(true, &sets);
		assert_eq!(rank_of(&opened[0]), q, "round {round}: positions 0..q");
		for by_coordinate in &opened[1..] {
			assert_eq!(rank_of(by_coordinate), q, "round {round}: random positions");
		}
		drop(opened);

		// Without the relabeling the pad does not reach the low positions.
		let low_rank = rank_of(&encode_at(false, &[&low])[0]);
		assert!(low_rank < q, "round {round}: unrelabeled rank {low_rank} of {q}");
		println!(
			"PADRANK rate 1/{} round {round} log_len {log_len} q {q}: rank {q} at 0..q and 6 random sets; unrelabeled rank at 0..q {low_rank}",
			1 << log_inv_rate
		);
	}
	assert_eq!(n_zk, 2, "both round oracles of the zero-knowledge proof are masked");
}

#[test]
fn pad_is_independent_at_leaf_size_rate_half() {
	// Rate 1/2; in the `johnson` build, which has no row there, its other rate, 1/16.
	check(if cfg!(feature = "johnson") { 4 } else { 1 });
}

#[test]
fn pad_is_independent_at_leaf_size_rate_eighth() {
	check(3);
}
