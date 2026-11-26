// Copyright 2026 The Binius Developers

//! A smoke test that the channel records arithmetic into a circuit that compiles.

use binius_field::arch::ChallengeField as B128;
use binius_frontend::CircuitStat;
use binius_ip::channel::IPVerifierChannel;
use binius_recursion::Binius64BuilderChannel;

/// Reads three elements off the proof; with `assert`, also records that `a * b == c`.
fn three_elements(assert: bool) -> (usize, CircuitStat) {
	let mut channel = Binius64BuilderChannel::new();
	let a = channel.recv_one().unwrap();
	let b = channel.recv_one().unwrap();
	let c = channel.recv_one().unwrap();
	if assert {
		channel.assert_zero(a * b - c).unwrap();
	}
	let recorded = channel.build();
	(recorded.inputs.len(), CircuitStat::collect(&recorded.circuit))
}

#[test]
fn records_received_arithmetic_as_constraints() {
	// Yugen (VENDOR.md change 33): the counts are taken against the same channel without the
	// assertion. Since change 31 the transcript opens with the spBCS prefix (85 bytes), so the
	// three observed elements complete a SHA-256 block and the circuit holds that compression's
	// constraints besides the two this test is about; at the pin the 48 observed bytes stayed
	// in the buffer and the circuit held nothing else.
	let (inputs, with) = three_elements(true);
	let (_, without) = three_elements(false);

	// Three elements at two wires each, in the order the verifier read them.
	assert_eq!(inputs, 6);

	// One GHASH multiplication is one BMUL constraint.
	assert_eq!(with.n_bmul_constraints - without.n_bmul_constraints, 1);
	assert_eq!(with.n_bmul_constraints, 1);
	// The assertion lands in the ZERO column, one per word of the element.
	assert_eq!(with.n_zero_constraints - without.n_zero_constraints, 2);
}

#[test]
fn folds_constants_without_constraints() {
	let mut channel = Binius64BuilderChannel::new();

	// A product of build-time constants is decided while building, so it records nothing, and
	// asserting a zero constant succeeds without a constraint.
	let two = binius_recursion::SymbolicElem::Constant(B128::new(2));
	let three = binius_recursion::SymbolicElem::Constant(B128::new(3));
	let product = two * &three;
	channel
		.assert_zero(product.clone() - product)
		.expect("a constant zero satisfies the assertion");

	let stat = CircuitStat::collect(&channel.build().circuit);
	assert_eq!(stat.n_bmul_constraints, 0);
	assert_eq!(stat.n_zero_constraints, 0);
}
