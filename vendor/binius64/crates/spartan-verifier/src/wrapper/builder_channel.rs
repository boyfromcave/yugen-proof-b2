// Copyright 2026 The Binius Developers

//! [`IronSpartanBuilderChannel`]: an [`IPVerifierChannel`] that symbolically executes a verifier
//! and records the computation as constraints on a [`ConstraintBuilder`].

use std::{
	cell::RefCell,
	rc::{Rc, Weak},
};

use binius_core::word::Word;
use binius_field::{BinaryField, Field};
use binius_iop::channel::{IOPVerifierChannel, OracleSpec, TransparentEvalFn};
use binius_ip::channel::{
	IPVerifierChannel, WordIPVerifierChannel, n_packed_elems, select_word, subset_sum_word,
};
use binius_spartan_frontend::circuit_builder::{CircuitBuilder, ConstraintBuilder};

use super::circuit_elem::CircuitElem;

/// A channel that symbolically executes a verifier, building up an IronSpartan constraint system.
///
/// Instead of performing actual verification, this channel records all operations as constraints
/// in a [`ConstraintBuilder`]. The typical usage pattern is:
///
/// 1. Construct a fresh [`IronSpartanBuilderChannel`] via [`Self::new`]
/// 2. Run the verifier on the channel (e.g., `verify_iop`)
/// 3. The channel's `finish()` method returns the [`ConstraintBuilder`] with all recorded
///    constraints
pub struct IronSpartanBuilderChannel<F: Field> {
	builder: Rc<RefCell<ConstraintBuilder<F>>>,
}

/// A word of the wrapper circuit under construction (Yugen local change, VENDOR.md change 8).
///
/// The wrapper circuit is built once and used for every statement and every transcript, so the
/// only words whose bits exist while building are those the protocol description fixes
/// ([`BuilderWord::Fixed`], lifted with `From<Word>`). A statement word or a sampled word has no
/// value at build time ([`BuilderWord::Unknown`]). At the pin both were a plain [`Word`], zero
/// for the unknown ones, and [`IronSpartanBuilderChannel::subset_sum`] and
/// [`IronSpartanBuilderChannel::select`] settled their choice on that zero: a verifier that
/// selected by a statement or sampled word would have compiled into a wrapper circuit for the
/// wrong computation. Here that verifier does not build.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BuilderWord {
	/// A word fixed by the protocol description.
	Fixed(Word),
	/// A word whose value differs from proof to proof.
	Unknown,
}

impl From<Word> for BuilderWord {
	fn from(word: Word) -> Self {
		Self::Fixed(word)
	}
}

impl std::ops::Shr<u32> for BuilderWord {
	type Output = Self;

	fn shr(self, rhs: u32) -> Self {
		match self {
			Self::Fixed(word) => Self::Fixed(word >> rhs),
			Self::Unknown => Self::Unknown,
		}
	}
}

impl BuilderWord {
	fn fixed(self, operation: &str) -> Word {
		match self {
			Self::Fixed(word) => word,
			Self::Unknown => panic!(
				"the wrapped verifier calls `{operation}` with a statement or sampled word: the 				 wrapper circuit has no bits for it and cannot record the choice"
			),
		}
	}
}

impl<F: Field> Default for IronSpartanBuilderChannel<F> {
	fn default() -> Self {
		Self::new()
	}
}

impl<F: Field> IronSpartanBuilderChannel<F> {
	/// Creates a new builder channel with committed derivation: the result of an operation on
	/// public wires is a private wire with its defining constraint, and the wrapper's public
	/// segment is `[constants | inout]` (Yugen local change, VENDOR.md change 8).
	pub fn new() -> Self {
		Self {
			builder: Rc::new(RefCell::new(ConstraintBuilder::committed())),
		}
	}

	/// The pin's layout: derived wires in the public segment, recomputed by the verifier. Kept
	/// for the comparison measurement only.
	pub fn with_public_derivation() -> Self {
		Self {
			builder: Rc::new(RefCell::new(ConstraintBuilder::new())),
		}
	}

	fn alloc_inout_elem(&self) -> CircuitElem<F, ConstraintBuilder<F>> {
		let wire = self.builder.borrow_mut().alloc_inout();
		CircuitElem::wire(&self.builder, wire)
	}

	fn alloc_precommit_elem(&self) -> CircuitElem<F, ConstraintBuilder<F>> {
		let wire = self.builder.borrow_mut().alloc_precommit();
		CircuitElem::wire(&self.builder, wire)
	}

	/// Consumes the channel and returns the underlying [`ConstraintBuilder`].
	///
	/// This must be called after all `CircuitElem` values derived from this channel have been
	/// dropped, as it requires sole ownership of the builder via `Rc::try_unwrap`.
	pub fn finish(self) -> ConstraintBuilder<F> {
		Rc::try_unwrap(self.builder)
			.expect("CircuitElem values should only hold Weak references")
			.into_inner()
	}
}

impl<F: Field> IPVerifierChannel<F> for IronSpartanBuilderChannel<F> {
	type Elem = CircuitElem<F, ConstraintBuilder<F>>;

	fn recv_one(&mut self) -> Result<Self::Elem, binius_ip::channel::Error> {
		// For each element that the inner prover sends, the wrapped prover allocates a one-time-pad
		// encryption key in the precommit segment and encrypts the underlying value before sending.
		// Here the verifier gets the encryption key from the precommit segment and decrypts.
		let inout = self.alloc_inout_elem();
		let key = self.alloc_precommit_elem();
		Ok(inout - key)
	}

	fn recv_public_claim(&mut self) -> Result<Self::Elem, binius_ip::channel::Error> {
		// A claim is public, so the wrapped prover sends it unencrypted: one inout wire, no
		// precommit key. What it leaves behind is a public-derivable wire, which is what the
		// checks reading it need it to be.
		Ok(self.alloc_inout_elem())
	}

	fn sample(&mut self) -> Self::Elem {
		self.alloc_inout_elem()
	}

	fn observe_one(&mut self, _val: F) -> Self::Elem {
		self.alloc_inout_elem()
	}

	fn assert_zero(&mut self, val: Self::Elem) -> Result<(), binius_ip::channel::Error> {
		match val {
			// A compile-time constant is checked here; a non-zero one is an unsatisfiable
			// assertion.
			CircuitElem::Constant(c) => {
				if c == F::ZERO {
					Ok(())
				} else {
					Err(binius_ip::channel::Error::InvalidAssert)
				}
			}
			// Record the assertion as a constraint over the wire (whether public-derivable or
			// private). The outer verifier enforces it; with derived wires there is no need to
			// special-case public values out of the constraint system.
			CircuitElem::Wire { builder, wire } => {
				assert!(Weak::ptr_eq(&Rc::downgrade(&self.builder), &builder));
				self.builder.borrow_mut().assert_zero(wire);
				Ok(())
			}
		}
	}
}

impl<F: BinaryField> WordIPVerifierChannel<F> for IronSpartanBuilderChannel<F> {
	type Word = BuilderWord;

	// The outer verifier rebinds the public inputs, so the wrapper records no Fiat-Shamir state.
	// The statement differs from proof to proof: its words have no value here.
	fn observe_words(&mut self, words: &[Word]) -> Vec<BuilderWord> {
		vec![BuilderWord::Unknown; words.len()]
	}

	fn subset_sum(&mut self, elems: &[Self::Elem], word: &BuilderWord) -> Self::Elem {
		// Only a word the protocol fixes settles which elements the sum runs over.
		subset_sum_word(elems, word.fixed("subset_sum"))
	}

	fn select(&mut self, elems: &[Self::Elem], word: &BuilderWord) -> Self::Elem {
		select_word(elems, word.fixed("select"))
	}

	fn sample_bits(&mut self, _bits: usize) -> BuilderWord {
		BuilderWord::Unknown
	}

	fn pack_words(&mut self, words: &[BuilderWord]) -> Vec<Self::Elem> {
		// The words are the statement, and this circuit is built once to be reused across every
		// statement, so the packed elements cannot be settled here: a constant would fix the
		// statement it was built against into the circuit. They enter as inout wires instead, which
		// `ZKWrappedVerifierChannel` and `ReplayChannel` fill with the concrete packing.
		(0..n_packed_elems::<F>(words.len()))
			.map(|_| self.alloc_inout_elem())
			.collect()
	}
}

impl<F: Field> IOPVerifierChannel<F> for IronSpartanBuilderChannel<F> {
	type Oracle = ();

	fn remaining_oracle_specs(&self) -> &[OracleSpec] {
		&[]
	}

	fn recv_oracle(
		&mut self,
		_len: usize,
		_is_witness_dependent: bool,
	) -> Result<Self::Oracle, binius_iop::channel::Error> {
		Ok(())
	}

	fn verify_multi_oracle_relation(
		&mut self,
		_operands: impl IntoIterator<Item = (Self::Oracle, TransparentEvalFn<Self::Elem>)>,
		claim: Self::Elem,
	) -> Result<(), binius_iop::channel::Error> {
		// The target of a relation is a linear image of the witness, so the prover sends it
		// encrypted under its own key, like any other value. The circuit decrypts it and checks it
		// against the claim; the compiler checks the relation against the ciphertext, with the key
		// read from the precommit oracle.
		let decrypted_claim = self.recv_one()?;
		self.assert_zero(claim - decrypted_claim)?;
		Ok(())
	}
}
