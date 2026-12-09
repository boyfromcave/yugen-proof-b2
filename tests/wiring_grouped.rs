//! VENDOR.md change 49: the regrouped native evaluation of the wiring matrix returns, bit for bit,
//! the chunked evaluation it replaces, on the wallet leaf's own matrix (both segments)
//! at random points and at vertices of the hypercube; and the wiring claim's
//! verdict therefore cannot change. `examples/wirebench.rs` times the two.

use binius_field::{Field, arch::ChallengeField as F};
use binius_math::multilinear::sparse::{
	GroupedSparseBitVector, SparseBitVector, evaluate_grouped_b1_multilinear_native,
	evaluate_sparse_b1_multilinear_native,
};
use rand::{RngExt, SeedableRng, rngs::StdRng};
use yugen_proof_b2::{prove::{ZkLeaf, WALLET_MODE0}, statement04};

/// The operand column and the two shifts below an operand term's word (wiring.rs LOG_TERM_BITS).
const LOG_TERM_BITS: usize = 4 + 2 * 9;

fn random_point(rng: &mut StdRng, n: usize) -> Vec<F> {
	(0..n).map(|_| <F as binius_field::Random>::random(&mut *rng)).collect()
}

fn check_segment(seg: &SparseBitVector, log_words: usize, rng: &mut StdRng) {
	let grouped = GroupedSparseBitVector::new(seg, LOG_TERM_BITS, log_words);
	assert_eq!(grouped.counts().0, seg.indices().len());
	for _ in 0..3 {
		let point = random_point(rng, seg.log_len());
		assert_eq!(
			evaluate_grouped_b1_multilinear_native(&grouped, &point),
			evaluate_sparse_b1_multilinear_native(seg, &point)
		);
	}
	// At a vertex the multilinear reads one bit: a set one and, one bit away, most likely a clear one.
	let k = seg.indices()[rng.random_range(0..seg.indices().len())];
	for index in [k, k ^ 1 << (seg.log_len() - 1)] {
		let vertex = (0..seg.log_len()).map(|i| if index >> i & 1 == 1 { F::ONE } else { F::ZERO }).collect::<Vec<_>>();
		let bit = evaluate_sparse_b1_multilinear_native(seg, &vertex);
		assert_eq!(evaluate_grouped_b1_multilinear_native(&grouped, &vertex), bit);
		assert_eq!(bit == F::ONE, seg.indices().binary_search(&index).is_ok());
	}
}

#[test]
fn the_grouped_wiring_evaluation_is_the_chunked_one_on_the_wallet_leaf() {
	let st = statement04::build(None);
	let leaf = ZkLeaf::setup(WALLET_MODE0, st.circuit.constraint_system(), 3);
	let w = leaf.verifier.inner_iop_verifier().wiring();
	let mut rng = StdRng::seed_from_u64(49);
	check_segment(w.public_segment(), w.log_public_words(), &mut rng);
	check_segment(w.hidden_segment(), w.log_segment_words(), &mut rng);
}

/// End to end through `WiringInfo`: the native call the verifier makes (`call_native`, grouped,
/// built behind its `OnceLock`) against the pin's chunked path and the symbolic `call`, on the
/// wallet leaf's matrix. `WIRING_LEAF_POINTS` sets the number of random points (default 20).
#[test]
fn the_wallet_leaf_wiring_call_native_is_the_chunked_one() {
	use binius_field::util::FieldFn;
	let st = statement04::build(None);
	let leaf = ZkLeaf::setup(WALLET_MODE0, st.circuit.constraint_system(), 3);
	let w = leaf.verifier.inner_iop_verifier().wiring();
	let n: usize = std::env::var("WIRING_LEAF_POINTS").ok().and_then(|s| s.parse().ok()).unwrap_or(20);
	let mut rng = StdRng::seed_from_u64(52);
	for i in 0..n {
		let vals = random_point(&mut rng, 1 + w.hidden_segment().log_len());
		let grouped = FieldFn::<F>::call_native(w, &vals);
		assert_eq!(grouped, w.call_native_chunked(&vals));
		if i < 2 {
			assert_eq!(grouped, FieldFn::<F>::call::<F>(w, &vals));
		}
	}
}
