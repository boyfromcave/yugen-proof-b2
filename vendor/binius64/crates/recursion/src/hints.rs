// Copyright 2026 The Binius Developers

//! Values a circuit cannot compute, supplied at witness time.
//!
//! A circuit has no division, so an inverse arrives as a hint.
//! The evaluator derives it from wires the circuit already holds, which keeps it out of the
//! circuit's inputs and out of the replay's way.
//!
//! A hint on its own constrains nothing, so whoever calls one owes the constraints that pin its
//! result. The inverse gadget does that where it calls this.

use binius_core::word::Word;
use binius_field::{arch::ChallengeField as B128, arithmetic_traits::InvertOrZero};
use binius_frontend::Hint;

/// Reads a `(lo, hi)` wire pair as a field element.
fn elem_of(words: &[Word]) -> B128 {
	crate::symbolic::elem_of_words(words)
}

fn write_elem(value: B128, words: &mut [Word]) {
	for (slot, word) in words.iter_mut().zip(crate::symbolic::elem_words(value)) {
		*slot = Word::from_u64(word);
	}
}

pub struct InvertOrZeroHint;

impl Hint for InvertOrZeroHint {
	const NAME: &'static str = "binius_recursion::invert_or_zero";

	fn shape(&self, _dimensions: &[usize]) -> (usize, usize) {
		(crate::symbolic::ELEM_WIRES, crate::symbolic::ELEM_WIRES)
	}

	fn execute(&self, _dimensions: &[usize], inputs: &[Word], outputs: &mut [Word]) {
		write_elem(elem_of(inputs).invert_or_zero(), outputs);
	}
}
