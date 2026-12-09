//! Core-seconds of one native wiring evaluation of the wallet leaf (VENDOR.md change 49): the
//! chunked evaluator of the pin against the regrouped one, single thread, same random points, and
//! the matrix's shape. Run through the heavy slot: `cargo run --release --features cat1t,blake3
//! --example wirebench [reps]`.
use std::time::Instant;

use binius_field::{Field, arch::ChallengeField as F};
use binius_math::multilinear::sparse::{
	GroupedSparseBitVector, evaluate_grouped_b1_multilinear_native, evaluate_sparse_b1_multilinear_native,
};
use rand::{SeedableRng, rngs::StdRng};
use yugen_proof_b2::{prove::{ZkLeaf, WALLET_MODE0}, statement04};

fn main() {
	let reps: usize = std::env::args().nth(1).map(|s| s.parse().unwrap()).unwrap_or(10);
	let st = statement04::build(None);
	let leaf = ZkLeaf::setup(WALLET_MODE0, st.circuit.constraint_system(), 3);
	let w = leaf.verifier.inner_iop_verifier().wiring();
	let mut rng = StdRng::seed_from_u64(1);
	let segs = [(w.public_segment(), w.log_public_words()), (w.hidden_segment(), w.log_segment_words())];
	let t = Instant::now();
	let grouped = segs.map(|(s, lw)| GroupedSparseBitVector::new(s, 4 + 2 * 9, lw) // wiring.rs LOG_TERM_BITS);
	println!("grouping, once per worker: {:.3} s", t.elapsed().as_secs_f64());
	for ((s, _), g) in segs.iter().zip(&grouped) {
		let (terms, pairs, highs) = g.counts();
		println!("segment log_len {}: terms {terms}, (constraint, column+shift) groups {pairs}, constraints {highs}", s.log_len());
	}
	let points = (0..reps)
		.map(|_| segs.map(|(s, _)| (0..s.log_len()).map(|_| <F as binius_field::Random>::random(&mut rng)).collect::<Vec<_>>()))
		.collect::<Vec<_>>();
	let t = Instant::now();
	let before = points.iter().map(|p| [0, 1].map(|i| evaluate_sparse_b1_multilinear_native(segs[i].0, &p[i]))).collect::<Vec<_>>();
	let tb = t.elapsed().as_secs_f64() / reps as f64;
	let t = Instant::now();
	let after = points.iter().map(|p| [0, 1].map(|i| evaluate_grouped_b1_multilinear_native(&grouped[i], &p[i]))).collect::<Vec<_>>();
	let ta = t.elapsed().as_secs_f64() / reps as f64;
	assert_eq!(before, after);
	println!("core-seconds per wiring check: before {tb:.4}, after {ta:.4} ({:.1}x), {reps} points, equal", tb / ta);
}
