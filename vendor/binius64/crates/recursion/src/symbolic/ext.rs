// Yugen local addition (VENDOR.md change 19).

//! In-circuit arithmetic of the 256-bit challenge field `GhashSq256b = GHASH[Y] / (Y^2 + X*Y + X)`
//! on four 64-bit wires `[a0_lo, a0_hi, a1_lo, a1_hi]` (the element `a0 + a1*Y`, each coordinate
//! the `(lo, hi)` pair the frontend's `bmul` gate takes; the same four words, in the same order,
//! as `binius_field::arch::challenge_to_words`).
//!
//! These are the gates [`SymbolicElem`](super::SymbolicElem) needs when the challenge field is
//! the 256-bit one (parameters task A-6). They are written and tested here on their own, against
//! the field, before the element type is moved to four wires.
//!
//! Cost of one product: **4 BMUL rows** and no AND row. With `t0 = a0*b0`, `t2 = a1*b1`,
//! `t1 = (a0 + a1)*(b0 + b1)` (Karatsuba) and `u = X*t2`:
//!
//! ```text
//! (a0 + a1 Y)(b0 + b1 Y) = (t0 + u) + (t1 + t0 + t2 + u) Y
//! ```
//!
//! `u` is the fourth BMUL (a product by the constant `X`); the additions are XORs, which the
//! constraint system absorbs into operands. An inverse is pinned by the two assertions of
//! `constrain_inverse` in `elem.rs`, in the extension: 12 BMUL rows and 8 ZERO rows.

use binius_frontend::{CircuitBuilder, Wire};

/// The four wires of an element.
pub type ExtWires = [Wire; 4];

/// `a + b`.
pub fn ext_add(builder: &CircuitBuilder, a: ExtWires, b: ExtWires) -> ExtWires {
	std::array::from_fn(|i| builder.bxor(a[i], b[i]))
}

/// `a * b` in `GhashSq256b`: 4 BMUL rows.
pub fn ext_mul(builder: &CircuitBuilder, a: ExtWires, b: ExtWires) -> ExtWires {
	let t0 = builder.bmul(a[0], a[1], b[0], b[1]);
	let t2 = builder.bmul(a[2], a[3], b[2], b[3]);
	let (sa_lo, sa_hi) = (builder.bxor(a[0], a[2]), builder.bxor(a[1], a[3]));
	let (sb_lo, sb_hi) = (builder.bxor(b[0], b[2]), builder.bxor(b[1], b[3]));
	let t1 = builder.bmul(sa_lo, sa_hi, sb_lo, sb_hi);
	// u = X * t2, X the GHASH element with coordinates (2, 0).
	let (x_lo, x_hi) = (builder.add_constant_64(2), builder.add_constant_64(0));
	let u = builder.bmul(t2.0, t2.1, x_lo, x_hi);
	let c0 = (builder.bxor(t0.0, u.0), builder.bxor(t0.1, u.1));
	let c1 = (
		builder.bxor(builder.bxor(t1.0, t0.0), builder.bxor(t2.0, u.0)),
		builder.bxor(builder.bxor(t1.1, t0.1), builder.bxor(t2.1, u.1)),
	);
	[c0.0, c0.1, c1.0, c1.1]
}

/// `a * a`: 3 BMUL rows (Yugen local addition, VENDOR.md change 42).
/// `(a0 + a1 Y)^2 = a0^2 + a1^2 Y^2 = (a0^2 + X a1^2) + (X a1^2) Y`, since `Y^2 = X Y + X`.
pub fn ext_square(builder: &CircuitBuilder, a: ExtWires) -> ExtWires {
	let t0 = builder.bmul(a[0], a[1], a[0], a[1]);
	let t2 = builder.bmul(a[2], a[3], a[2], a[3]);
	let (x_lo, x_hi) = (builder.add_constant_64(2), builder.add_constant_64(0));
	let u = builder.bmul(t2.0, t2.1, x_lo, x_hi);
	[builder.bxor(t0.0, u.0), builder.bxor(t0.1, u.1), u.0, u.1]
}

/// `a * c` for `c = (c_lo, c_hi)` in the 128-bit subfield: 2 BMUL rows (Yugen local addition,
/// VENDOR.md change 42). `(a0 + a1 Y) c = a0 c + (a1 c) Y`.
pub fn ext_mul_sub(builder: &CircuitBuilder, a: ExtWires, c: [Wire; 2]) -> ExtWires {
	let t0 = builder.bmul(a[0], a[1], c[0], c[1]);
	let t1 = builder.bmul(a[2], a[3], c[0], c[1]);
	[t0.0, t0.1, t1.0, t1.1]
}

/// Pins a hinted inverse to its input (`inv = x^-1`, or `0` at `x = 0`): the two assertions of
/// `constrain_inverse` (`x*p == x` and `inv*p == inv` for `p = x*inv`), over the extension.
pub fn ext_constrain_inverse(builder: &CircuitBuilder, x: ExtWires, inv: ExtWires) {
	let p = ext_mul(builder, x, inv);
	builder.assert_eq_v("x_times_p", ext_mul(builder, x, p), x);
	builder.assert_eq_v("inv_times_p", ext_mul(builder, inv, p), inv);
}

#[cfg(test)]
mod tests {
	use binius_core::word::Word;
	use binius_field::{Field, GhashSq256b, Random, arithmetic_traits::InvertOrZero};
	use binius_frontend::{CircuitBuilder, CircuitStat};
	use rand::{SeedableRng, rngs::StdRng};

	use super::*;

	fn words(e: GhashSq256b) -> [u64; 4] {
		bytemuck::cast(e)
	}

	fn inout(builder: &CircuitBuilder) -> ExtWires {
		std::array::from_fn(|_| builder.add_inout())
	}

	#[test]
	fn the_product_gate_is_the_field_product() {
		// Invariant: for claimed c, the circuit `ext_mul(a, b) == c` is satisfied exactly when
		// c = a*b in the field. Four BMUL rows, no AND row.
		let builder = CircuitBuilder::new();
		let (a, b, c) = (inout(&builder), inout(&builder), inout(&builder));
		builder.assert_eq_v("product", ext_mul(&builder, a, b), c);
		let circuit = builder.build();
		let stat = CircuitStat::collect(&circuit);
		assert_eq!(stat.n_bmul_constraints, 4);
		assert_eq!(stat.n_and_constraints, 0);

		let run = |x: GhashSq256b, y: GhashSq256b, z: GhashSq256b| {
			let mut w = circuit.new_witness_filler();
			for (wires, value) in [(a, x), (b, y), (c, z)] {
				for (wire, word) in wires.iter().zip(words(value)) {
					w[*wire] = Word(word);
				}
			}
			circuit.populate_wire_witness(&mut w)
		};
		let mut rng = StdRng::seed_from_u64(7);
		let y = <GhashSq256b as binius_field::ExtensionField<binius_field::Ghash128b>>::basis(1);
		let mut cases = vec![
			(GhashSq256b::ZERO, GhashSq256b::ONE),
			(GhashSq256b::ONE, GhashSq256b::ONE),
			(y, y),
			(y, GhashSq256b::ONE + y),
		];
		for _ in 0..200 {
			cases.push((GhashSq256b::random(&mut rng), GhashSq256b::random(&mut rng)));
		}
		for (x, z) in cases {
			run(x, z, x * z).expect("the true product is admitted");
			// Mutations: any other claimed product is refused, in each coordinate.
			run(x, z, x * z + GhashSq256b::ONE).expect_err("a product off by one");
			run(x, z, x * z + y).expect_err("a product off by Y");
		}
	}

	#[test]
	fn the_square_and_the_subfield_product_are_those_of_the_field() {
		// Invariant: `ext_square(a) == c` holds exactly when c = a^2 (3 BMUL rows), and
		// `ext_mul_sub(a, s) == c` exactly when c = a*s for s in the 128-bit subfield (2 rows).
		let builder = CircuitBuilder::new();
		let (a, c) = (inout(&builder), inout(&builder));
		builder.assert_eq_v("square", ext_square(&builder, a), c);
		let square = builder.build();
		assert_eq!(CircuitStat::collect(&square).n_bmul_constraints, 3);
		let builder = CircuitBuilder::new();
		let (a2, s, c2) = (inout(&builder), [builder.add_inout(), builder.add_inout()], inout(&builder));
		builder.assert_eq_v("product", ext_mul_sub(&builder, a2, s), c2);
		let product = builder.build();
		assert_eq!(CircuitStat::collect(&product).n_bmul_constraints, 2);

		let y = <GhashSq256b as binius_field::ExtensionField<binius_field::Ghash128b>>::basis(1);
		let mut rng = StdRng::seed_from_u64(9);
		let mut cases = vec![GhashSq256b::ZERO, GhashSq256b::ONE, y, GhashSq256b::ONE + y];
		for _ in 0..200 {
			cases.push(GhashSq256b::random(&mut rng));
		}
		for x in cases {
			let run = |z: GhashSq256b| {
				let mut w = square.new_witness_filler();
				for (wires, value) in [(a, x), (c, z)] {
					for (wire, word) in wires.iter().zip(words(value)) {
						w[*wire] = Word(word);
					}
				}
				square.populate_wire_witness(&mut w)
			};
			run(x * x).expect("the true square is admitted");
			run(x * x + GhashSq256b::ONE).expect_err("a square off by one");
			run(x * x + y).expect_err("a square off by Y");

			let sub = binius_field::Ghash128b::random(&mut rng);
			let sub_ext = GhashSq256b::from(sub);
			let sub_words = words(sub_ext);
			assert_eq!((sub_words[2], sub_words[3]), (0, 0), "a subfield element is its low half");
			let run = |z: GhashSq256b| {
				let mut w = product.new_witness_filler();
				for (wires, value) in [(a2, x), (c2, z)] {
					for (wire, word) in wires.iter().zip(words(value)) {
						w[*wire] = Word(word);
					}
				}
				w[s[0]] = Word(sub_words[0]);
				w[s[1]] = Word(sub_words[1]);
				product.populate_wire_witness(&mut w)
			};
			run(x * sub_ext).expect("the true product is admitted");
			run(x * sub_ext + GhashSq256b::ONE).expect_err("a product off by one");
			run(x * sub_ext + y).expect_err("a product off by Y");
		}
	}

	#[test]
	fn the_inverse_constraints_admit_exactly_the_inverse() {
		let builder = CircuitBuilder::new();
		let (x, inv) = (inout(&builder), inout(&builder));
		ext_constrain_inverse(&builder, x, inv);
		let circuit = builder.build();
		let stat = CircuitStat::collect(&circuit);
		assert_eq!(stat.n_bmul_constraints, 12);
		let run = |a: GhashSq256b, b: GhashSq256b| {
			let mut w = circuit.new_witness_filler();
			for (wires, value) in [(x, a), (inv, b)] {
				for (wire, word) in wires.iter().zip(words(value)) {
					w[*wire] = Word(word);
				}
			}
			circuit.populate_wire_witness(&mut w)
		};
		let mut rng = StdRng::seed_from_u64(8);
		for _ in 0..50 {
			let a = GhashSq256b::random(&mut rng);
			run(a, a.invert_or_zero()).expect("the true inverse is admitted");
			run(a, a).expect_err("a value is not its own inverse");
			run(a, a.invert_or_zero() + GhashSq256b::ONE).expect_err("another value is refused");
		}
		run(GhashSq256b::ZERO, GhashSq256b::ZERO).expect("zero inverts to zero");
		run(GhashSq256b::ZERO, GhashSq256b::ONE).expect_err("zero has no nonzero inverse");
	}
}
