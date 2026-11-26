//! The fold needs 256-bit challenges (lemma rev 5): a uniform node refuses in any other build.
use yugen_proof_b2::fold;

#[test]
fn the_fold_is_allowed_exactly_when_challenges_are_256_bits() {
	let wide = core::mem::size_of::<binius_verifier::config::B128>() == 32;
	assert_eq!(fold::FOLD_FIELD_OK, wide);
	assert_eq!(fold::require_challenge256().is_ok(), wide);
	assert_eq!(wide, cfg!(feature = "cat1"), "challenge256 comes with cat1 / cat1t");
}

/// Without 256-bit challenges a uniform node is refused at construction.
#[test]
#[cfg(all(feature = "recursion", not(feature = "cat1")))]
#[should_panic(expected = "needs 256-bit challenges")]
fn a_uniform_node_is_refused_without_challenge256() {
	use yugen_proof_b2::node::{LeafLayout, NodeMain, Uniform};
	let _ = NodeMain::build_internal0(0, Uniform { leaf: LeafLayout { n_inner_vars: 9, n_r_x: 3, n_point: [2, 3, 4] }, n_wiring: 5 });
}
