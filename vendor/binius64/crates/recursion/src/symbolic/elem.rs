// Copyright 2026 The Binius Developers

//! The GHASH-field element a circuit-building channel carries.

use std::{
	array,
	iter::{Product, Sum},
	ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign},
	rc::{Rc, Weak},
};

use binius_field::{
	ExtensionField, Field, FieldOps,
	arch::{CHALLENGE_WORDS, ChallengeField as B128, challenge_from_words, challenge_to_words},
	arithmetic_traits::{InvertOrZero, Square},
};
use binius_frontend::{CircuitBuilder, Wire};

use crate::shared::Shared;

/// An element of `GF(2^128)` that is either fixed while the circuit is built or carried by a pair
/// of wires.
///
/// The wire pair is the `(lo, hi)` split the frontend's `bmul` gate takes, so one field
/// multiplication is one BMUL constraint and addition is two XORs, which the constraint system
/// absorbs into its operands for free.
///
/// A `Constant` folds while the circuit is built. That matters more than it looks: the verifier's
/// arithmetic is full of build-time constants — subspace bases, Lagrange weights, eq-indicator
/// evaluations at fixed points — and folding them costs no constraints at all.
#[derive(Clone)]
pub enum SymbolicElem {
	Constant(B128),
	Wires {
		shared: Weak<Shared>,
		w: ElemWires,
	},
}

/// Wires of one element: the words of `challenge_to_words`, in its order (Yugen local change,
/// VENDOR.md change 30: two wires in the pin's field, four in the 256-bit challenge field).
pub const ELEM_WIRES: usize = CHALLENGE_WORDS;

/// The wires of one element.
pub type ElemWires = [Wire; ELEM_WIRES];

/// The words an element's wires carry.
pub fn elem_words(value: B128) -> [u64; ELEM_WIRES] {
	challenge_to_words(value)
}

/// The element a group of [`ELEM_WIRES`] words carries.
pub fn elem_of_words(words: &[binius_core::word::Word]) -> B128 {
	let words: [u64; ELEM_WIRES] = array::from_fn(|i| words[i].as_u64());
	challenge_from_words(&words)
}

/// The field product on wires: one BMUL row in the pin's field, four in the 256-bit field
/// (`ext::ext_mul`).
fn mul_wires(builder: &CircuitBuilder, a: ElemWires, b: ElemWires) -> ElemWires {
	if ELEM_WIRES == 2 {
		let (lo, hi) = builder.bmul(a[0], a[1], b[0], b[1]);
		array::from_fn(|i| [lo, hi][i % 2])
	} else {
		let a4: super::ext::ExtWires = array::from_fn(|i| a[i % ELEM_WIRES]);
		let b4: super::ext::ExtWires = array::from_fn(|i| b[i % ELEM_WIRES]);
		let c = super::ext::ext_mul(builder, a4, b4);
		array::from_fn(|i| c[i])
	}
}

impl SymbolicElem {
	/// Constructs a wire-backed element anchored to the shared builder.
	pub fn wires(shared: &Rc<Shared>, w: ElemWires) -> Self {
		Self::Wires {
			shared: Rc::downgrade(shared),
			w,
		}
	}

	/// An element from a slice of exactly [`ELEM_WIRES`] wires.
	pub fn from_wire_slice(shared: &Rc<Shared>, wires: &[Wire]) -> Self {
		assert_eq!(wires.len(), ELEM_WIRES); // precondition
		Self::wires(shared, array::from_fn(|i| wires[i]))
	}

	/// The shared builder this element is anchored to, if it is wire-backed.
	pub fn shared(&self) -> Option<Rc<Shared>> {
		match self {
			Self::Constant(_) => None,
			Self::Wires { shared, .. } => Some(
				shared
					.upgrade()
					.expect("a SymbolicElem outlived the channel that created it"),
			),
		}
	}

	/// Lowers to a `(lo, hi)` wire pair, materializing a `Constant` on the builder.
	pub fn to_wires(&self, builder: &CircuitBuilder) -> ElemWires {
		match self {
			Self::Constant(value) => elem_words(*value).map(|word| builder.add_constant_64(word)),
			Self::Wires { w, .. } => *w,
		}
	}

	/// Combines two elements, folding at the field level when both are constants and otherwise
	/// running `gate` over the wire pairs on the shared builder.
	fn combine(
		&self,
		rhs: &Self,
		fold: impl Fn(B128, B128) -> B128,
		gate: impl Fn(&CircuitBuilder, ElemWires, ElemWires) -> ElemWires,
	) -> Self {
		let shared = match (self, rhs) {
			(Self::Constant(a), Self::Constant(b)) => return Self::Constant(fold(*a, *b)),
			(Self::Wires { shared, .. }, _) | (_, Self::Wires { shared, .. }) => shared,
		};
		let Some(owner) = shared.upgrade() else {
			panic!("a SymbolicElem outlived the channel that created it");
		};
		let builder = owner.builder();
		let w = gate(builder, self.to_wires(builder), rhs.to_wires(builder));
		Self::wires(&owner, w)
	}
}

// In characteristic 2 negation is the identity.
impl Neg for SymbolicElem {
	type Output = Self;

	fn neg(self) -> Self {
		self
	}
}

impl Add<&Self> for SymbolicElem {
	type Output = Self;

	fn add(self, rhs: &Self) -> Self {
		self.combine(
			rhs,
			|a, b| a + b,
			|builder, a, b| array::from_fn(|i| builder.bxor(a[i], b[i])),
		)
	}
}

impl Mul<&Self> for SymbolicElem {
	type Output = Self;

	fn mul(self, rhs: &Self) -> Self {
		// A constant factor of zero or one settles the product without a constraint, which is
		// worth catching: the verifier multiplies by eq-indicator terms and Lagrange weights that
		// are often one or zero at build time.
		if matches!(&self, Self::Constant(c) if *c == B128::ZERO)
			|| matches!(rhs, Self::Constant(c) if *c == B128::ZERO)
		{
			return Self::Constant(B128::ZERO);
		}
		if matches!(rhs, Self::Constant(c) if *c == B128::ONE) {
			return self;
		}
		if matches!(&self, Self::Constant(c) if *c == B128::ONE) {
			return rhs.clone();
		}
		// Yugen local change (VENDOR.md change 42): in the 256-bit field a constant of the
		// 128-bit subfield multiplies a wire element in two BMUL rows.
		if ELEM_WIRES == 4 {
			let sub = |elem: &Self| match elem {
				Self::Constant(c) => {
					let words = elem_words(*c);
					(words[2 % ELEM_WIRES] == 0 && words[3 % ELEM_WIRES] == 0).then_some(words)
				}
				Self::Wires { .. } => None,
			};
			let pair = match (sub(&self), sub(rhs)) {
				(Some(_), Some(_)) | (None, None) => None,
				(Some(words), None) => Some((rhs, words)),
				(None, Some(words)) => Some((&self, words)),
			};
			if let Some((elem, words)) = pair
				&& let Some(owner) = elem.shared()
			{
				let builder = owner.builder();
				let a = elem.to_wires(builder);
				let a4: super::ext::ExtWires = array::from_fn(|i| a[i % ELEM_WIRES]);
				let c = [builder.add_constant_64(words[0]), builder.add_constant_64(words[1])];
				let out = super::ext::ext_mul_sub(builder, a4, c);
				return Self::wires(&owner, array::from_fn(|i| out[i]));
			}
		}
		self.combine(
			rhs,
			|a, b| a * b,
			mul_wires,
		)
	}
}

impl Sub<&Self> for SymbolicElem {
	type Output = Self;

	// Subtraction is addition in characteristic 2, which is what the shared `combine` records.
	#[allow(clippy::suspicious_arithmetic_impl)]
	fn sub(self, rhs: &Self) -> Self {
		self + rhs
	}
}

macro_rules! by_value {
	($trait:ident, $method:ident) => {
		impl $trait for SymbolicElem {
			type Output = Self;

			fn $method(self, rhs: Self) -> Self {
				self.$method(&rhs)
			}
		}
	};
}
by_value!(Add, add);
by_value!(Sub, sub);
by_value!(Mul, mul);

macro_rules! assign {
	($trait:ident, $method:ident, $op:ident) => {
		impl $trait for SymbolicElem {
			fn $method(&mut self, rhs: Self) {
				*self = self.clone().$op(&rhs);
			}
		}
		impl $trait<&Self> for SymbolicElem {
			fn $method(&mut self, rhs: &Self) {
				*self = self.clone().$op(rhs);
			}
		}
	};
}
assign!(AddAssign, add_assign, add);
assign!(SubAssign, sub_assign, sub);
assign!(MulAssign, mul_assign, mul);

impl Sum for SymbolicElem {
	fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
		iter.fold(Self::Constant(B128::ZERO), |acc, x| acc + x)
	}
}

impl<'a> Sum<&'a Self> for SymbolicElem {
	fn sum<I: Iterator<Item = &'a Self>>(iter: I) -> Self {
		iter.fold(Self::Constant(B128::ZERO), |acc, x| acc + x)
	}
}

impl Product for SymbolicElem {
	fn product<I: Iterator<Item = Self>>(iter: I) -> Self {
		iter.fold(Self::Constant(B128::ONE), |acc, x| acc * x)
	}
}

impl<'a> Product<&'a Self> for SymbolicElem {
	fn product<I: Iterator<Item = &'a Self>>(iter: I) -> Self {
		iter.fold(Self::Constant(B128::ONE), |acc, x| acc * x)
	}
}

impl Square for SymbolicElem {
	fn square(self) -> Self {
		// Yugen local change (VENDOR.md change 42): three BMUL rows in the 256-bit field.
		if ELEM_WIRES == 4
			&& let Some(owner) = self.shared()
		{
			let builder = owner.builder();
			let a = self.to_wires(builder);
			let a4: super::ext::ExtWires = array::from_fn(|i| a[i % ELEM_WIRES]);
			let out = super::ext::ext_square(builder, a4);
			return Self::wires(&owner, array::from_fn(|i| out[i]));
		}
		self.clone() * &self
	}
}

impl InvertOrZero for SymbolicElem {
	fn invert_or_zero(self) -> Self {
		let Some(owner) = self.shared() else {
			// A constant inverts while the circuit is built.
			let Self::Constant(value) = self else {
				unreachable!("only a constant has no shared builder")
			};
			return Self::Constant(value.invert_or_zero());
		};
		let builder = owner.builder();
		let x = self.to_wires(builder);
		// The value still arrives as a hint, since a circuit cannot divide. What follows is what
		// makes it binding.
		let out = builder.call_hint(crate::hints::InvertOrZeroHint, &[], &x);
		let inv: ElemWires = array::from_fn(|i| out[i]);
		constrain_inverse(builder, x, inv);
		Self::wires(&owner, inv)
	}
}

/// Pins a hinted inverse to its input, so a prover cannot supply anything else.
///
/// # Why both assertions are needed
///
/// Write `p` for the product of the value and its claimed inverse, then assert:
///
/// ```text
///     x * p == x        at x != 0 this divides down to x * inv == 1
///     inv * p == inv    at x == 0 this reads inv * 0 == inv, forcing inv == 0
/// ```
///
/// Neither suffices alone, and the cheaper combined form is unsound:
///
/// - Keeping only the first admits any claimed inverse at `x = 0`, since both sides vanish.
/// - Adding the two into one assertion admits `inv = x`, since in characteristic 2 that also
///   vanishes on both sides.
///
/// # Cost
///
/// 3 BMUL constraints, and 4 ZERO constraints for the two asserted wire pairs.
fn constrain_inverse(builder: &CircuitBuilder, x: ElemWires, inv: ElemWires) {
	// The product both assertions are phrased over, computed once and reused.
	let p = mul_wires(builder, x, inv);

	// First assertion: scaling that product by the value returns the value itself.
	builder.assert_eq_v("x_times_p", mul_wires(builder, x, p), x);

	// Second assertion: scaling it by the claimed inverse returns the claimed inverse.
	builder.assert_eq_v("inv_times_p", mul_wires(builder, inv, p), inv);
}

impl From<B128> for SymbolicElem {
	fn from(value: B128) -> Self {
		Self::Constant(value)
	}
}

impl FieldOps for SymbolicElem {
	type Scalar = B128;

	fn zero() -> Self {
		Self::Constant(B128::ZERO)
	}

	fn one() -> Self {
		Self::Constant(B128::ONE)
	}

	/// A transposition is 192 AND rows a 64 x 64 block (VENDOR.md change 42).
	fn transposition_is_costly() -> bool {
		true
	}

	fn square_transpose<FSub: Field>(elems: &mut [Self])
	where
		B128: ExtensionField<FSub>,
	{
		let degree = <B128 as ExtensionField<FSub>>::DEGREE;
		assert_eq!(elems.len(), degree); // precondition
		if degree == 1 {
			return;
		}
		// The network below reads bit `j` of a wire pair as subfield coefficient `j`, which is only
		// the decomposition asked for when the subfield is the bit field.
		assert_eq!(
			degree,
			B128::ORDER_EXPONENT,
			"square_transpose over B128 is implemented for the trivial and the bit subfield only"
		);
		// That reading also depends on bit `j` of an element's words being coefficient `j`, so
		// confirm it rather than assume it (Yugen: through `challenge_from_words`, which holds for
		// the pin's field and for `GhashSq256b`).
		assert!(
			(0..degree).all(|i| {
				let mut words = [0u64; ELEM_WIRES];
				words[i / BLOCK] = 1 << (i % BLOCK);
				<B128 as ExtensionField<FSub>>::basis(i) == challenge_from_words(&words)
			}),
			"the bit transpose assumes basis(i) is bit i of the words"
		);

		// All-constant inputs transpose while the circuit is built.
		let Some(owner) = elems.iter().find_map(Self::shared) else {
			let mut values = elems
				.iter()
				.map(|elem| match elem {
					Self::Constant(value) => *value,
					Self::Wires { .. } => unreachable!("no element is wire-backed here"),
				})
				.collect::<Vec<_>>();
			<B128 as ExtensionField<FSub>>::square_transpose(&mut values);
			for (elem, value) in elems.iter_mut().zip(values) {
				*elem = Self::Constant(value);
			}
			return;
		};

		// One subcircuit gathers all the constraints under a single path.
		let builder = owner.builder().subcircuit("square_transpose");

		// Row i of the matrix is element i's bits. Rows are taken 64 at a time (band `h`) and
		// columns one wire at a time (wire `k`): block (h, k) is wire k of elements 64h to
		// 64h + 63, and the transposed matrix has block (k, h) = block (h, k)^T, so output
		// element 64k + r has, as its wire h, row r of block (h, k)^T.
		//
		// Yugen local change (VENDOR.md change 30): a band whose 64 elements are all the
		// constant zero (the upper half of a form-T ring-switch message, which
		// `TensorAlgebra::new` pads) is not transposed: wire h of every output is then the
		// constant zero. The pin's 128 x 128 case is the same code with two bands and two wires.
		let zero = builder.add_constant_64(0);
		let mut out = vec![[zero; ELEM_WIRES]; degree];
		for band in 0..ELEM_WIRES {
			let rows = &elems[band * BLOCK..(band + 1) * BLOCK];
			if rows
				.iter()
				.all(|elem| matches!(elem, Self::Constant(c) if *c == B128::ZERO))
			{
				continue;
			}
			// Elements settled at build time become constant rows of the matrix at this point.
			let words = rows
				.iter()
				.map(|elem| elem.to_wires(&builder))
				.collect::<Vec<_>>();
			for wire in 0..ELEM_WIRES {
				let mut block: [Wire; BLOCK] = array::from_fn(|row| words[row][wire]);
				transpose_64(&builder, &mut block);
				for row in 0..BLOCK {
					out[wire * BLOCK + row][band] = block[row];
				}
			}
		}
		for (elem, w) in elems.iter_mut().zip(out) {
			*elem = Self::wires(&owner, w);
		}
	}
}

/// Rows in one of the four square blocks the 128 x 128 transpose splits into.
const BLOCK: usize = binius_core::word::Word::BITS;

/// Transposes in place the 64 x 64 bit matrix whose row `i` is wire `i` and column `j` is bit `j`.
///
/// # Algorithm
///
/// A `2h x 2h` block transposes by swapping its two off-diagonal `h x h` halves, then transposing
/// each of its four `h x h` sub-blocks:
///
/// ```text
///     [ P  Q ]  swap   [ P  R ]  recurse   [ P^T  R^T ]
///     [ R  S ]  ---->  [ Q  S ]  ------>   [ Q^T  S^T ]
/// ```
///
/// Six stages take `h` from 32 down to 1.
/// Each stage visits every wire pair straddling a block's midline and trades the bits their two
/// halves must exchange:
///
/// ```text
///     t    = ((row >> h) ^ mate) & MASK      MASK selects bit p where p mod 2h < h
///     mate = mate ^ t
///     row  = row ^ (t << h)
/// ```
///
/// # Cost
///
/// - The mask is the only non-linear step, so one exchange costs one AND constraint.
/// - A stage exchanges 32 pairs, so the six stages together cost 192.
fn transpose_64(builder: &CircuitBuilder, rows: &mut [Wire; BLOCK]) {
	// Start with the two largest sub-blocks and halve them every stage, down to single bits.
	let mut h = BLOCK / 2;
	while h >= 1 {
		// One mask per stage, shared by all 32 exchanges in it.
		let mask = builder.add_constant_64(low_mask(h));
		// Blocks of this stage begin at multiples of 2h, each contributing h straddling pairs.
		for base in (0..BLOCK).step_by(2 * h) {
			for row in base..base + h {
				// A row and its mate h rows down hold the two halves that must change places.
				let (r0, r1) = (rows[row], rows[row + h]);
				// Line the upper row's high half up with the lower row, then keep only the bits
				// belonging to the sub-block being swapped.
				let exchanged = builder.bxor(builder.shr(r0, h as u32), r1);
				let t = builder.band(exchanged, mask);
				// XOR is its own inverse, so folding that difference into both rows swaps them.
				rows[row] = builder.bxor(r0, builder.shl(t, h as u32));
				rows[row + h] = builder.bxor(r1, t);
			}
		}
		h /= 2;
	}
}

/// The mask selecting bit `p` exactly where `p mod 2h < h`: `h` ones, `h` zeros, repeating.
///
/// At `h = 8` this is `0x00ff00ff00ff00ff`, and at `h = 1` it is `0x5555555555555555`.
const fn low_mask(h: usize) -> u64 {
	// One run of h ones, at the bottom of the word.
	let mut mask = (1u64 << h) - 1;
	// Doubling the stride doubles the number of runs, so the word fills in six steps at worst
	// rather than one step per run.
	let mut stride = 2 * h;
	while stride < BLOCK {
		mask |= mask << stride;
		stride *= 2;
	}
	mask
}

#[cfg(test)]
mod tests {
	use std::rc::Rc;

	use binius_core::word::Word;
	use binius_field::BinaryField1b as B1;
	use binius_frontend::{CircuitStat, PopulateError};
	use rand::{RngExt, SeedableRng, rngs::StdRng};

	use super::*;

	fn random_elem(rng: &mut StdRng) -> B128 {
		let words: [u64; ELEM_WIRES] = array::from_fn(|_| rng.random::<u64>());
		challenge_from_words(&words)
	}
	use crate::shared::Shared;

	/// Builds the inverse constraints over an inverse the caller chooses, and reports what filling
	/// said about them.
	///
	/// Both sides enter on public wires, so the claimed inverse is the caller's rather than the
	/// hint's. That is what lets a test play the part of a prover supplying a forgery.
	fn run_inverse_claim(x: B128, inv: B128) -> Result<(), PopulateError> {
		let shared = Rc::new(Shared::new());
		let builder = shared.builder();
		let x_wires: ElemWires = array::from_fn(|_| builder.add_inout());
		let inv_wires: ElemWires = array::from_fn(|_| builder.add_inout());
		constrain_inverse(builder, x_wires, inv_wires);

		let circuit = Rc::try_unwrap(shared)
			.unwrap_or_else(|_| panic!("no SymbolicElem or SymbolicWord should still be alive"))
			.into_builder()
			.build();
		let mut w = circuit.new_witness_filler();
		for (wires, value) in [(x_wires, x), (inv_wires, inv)] {
			for (wire, word) in wires.iter().zip(elem_words(value)) {
				w[*wire] = Word(word);
			}
		}
		circuit.populate_wire_witness(&mut w)
	}

	#[test]
	fn the_inverse_constraints_admit_exactly_the_inverse() {
		// Invariant: the two assertions together pin the inverse, and each rules out a forgery the
		// other would let through.
		let mut rng = StdRng::seed_from_u64(0);
		let x = random_elem(&mut rng);

		// The honest witness, at a random value and at zero.
		run_inverse_claim(x, x.invert_or_zero()).expect("the true inverse must be admitted");
		run_inverse_claim(B128::ZERO, B128::ZERO).expect("zero inverts to zero");

		// Mutation: the two forgeries a weaker scheme admits.
		//
		//     inv = 0 at x = 0   the first assertion alone cannot see it, since both sides vanish
		//     inv = x            the tempting combined assertion cannot see it, for the same reason
		run_inverse_claim(B128::ZERO, B128::ONE).expect_err("zero has no nonzero inverse");
		run_inverse_claim(x, x).expect_err("a value is not its own inverse");
	}

	#[test]
	fn square_transpose_matches_native_at_one_and_per_exchange() {
		// Invariant: the in-circuit transpose agrees with the field's own, and the mask on each
		// exchange is its only non-linear step.
		//
		// Fixture state: 128 elements on public wires, six stages of 32 exchanges in each of the
		// four 64 x 64 blocks.
		const DEGREE: usize = B128::ORDER_EXPONENT;
		const EXCHANGES: usize = 6 * (BLOCK / 2) * ELEM_WIRES * ELEM_WIRES;

		let mut rng = StdRng::seed_from_u64(1);
		let values = (0..DEGREE)
			.map(|_| random_elem(&mut rng))
			.collect::<Vec<_>>();
		// The reference answer, so the circuit is checked against the field rather than itself.
		let mut expected = values.clone();
		<B128 as ExtensionField<B1>>::square_transpose(&mut expected);

		let shared = Rc::new(Shared::new());
		let builder = shared.builder();
		let mut fill = Vec::new();
		let mut elems = values
			.iter()
			.map(|&value| {
				let wires: ElemWires = array::from_fn(|_| builder.add_inout());
				fill.push((wires, value));
				SymbolicElem::wires(&shared, wires)
			})
			.collect::<Vec<_>>();

		SymbolicElem::square_transpose::<B1>(&mut elems);

		// Each output is pinned to a public claim, so a wrong transpose fails population rather
		// than a Rust comparison.
		for (i, (elem, &want)) in elems.iter().zip(&expected).enumerate() {
			let got = elem.to_wires(builder);
			let claimed: ElemWires = array::from_fn(|_| builder.add_inout());
			builder.assert_eq_v(format!("transposed[{i}]"), got, claimed);
			fill.push((claimed, want));
		}

		let circuit = Rc::try_unwrap(shared)
			.unwrap_or_else(|_| panic!("no SymbolicElem or SymbolicWord should still be alive"))
			.into_builder()
			.build();
		let stat = CircuitStat::collect(&circuit);
		let mut w = circuit.new_witness_filler();
		for (wires, value) in fill {
			for (wire, word) in wires.iter().zip(elem_words(value)) {
				w[*wire] = Word(word);
			}
		}
		circuit
			.populate_wire_witness(&mut w)
			.expect("the transpose must reproduce the native one");

		assert_eq!(stat.n_and_constraints, EXCHANGES);
		assert_eq!(stat.n_bmul_constraints, 0, "a bit transpose needs no field multiplication");
	}
}
