//! Arithmetic modulo q = 12289 on 64-bit words without integer-multiply constraints.
//!
//! A word holds two 32-bit lanes. Each lane is an exact non-negative integer below 2^32; the
//! circuit only ever adds lanes, shifts them left within the lane, takes fixed bit ranges, and
//! complements them against an all-ones mask. Every one of those is an identity over the
//! integers as long as no lane overflows, and the builder proves that at circuit-build time by
//! carrying an upper bound (`max`) for every word: an operation whose result bound would reach
//! 2^32 panics the build. So there is no modular wrap anywhere and no field to wrap.
//!
//! What a lane means modulo q is carried as two public numbers: `lane = scale * x + off (mod q)`
//! for the abstract residue `x` the gadget is computing. `scale` and `off` are known at build
//! time (they depend only on the circuit, never on the witness), so "lazy" reduction costs
//! nothing in soundness: the final check compares exact integers against exact constants.
//!
//! Cost model (Binius64): an addition is one AND row; shifts, XOR and XOR with a constant are
//! linear and fold into the rows that read them; an AND with a constant mask is one AND row.

use binius_frontend::{CircuitBuilder, Wire};

pub const Q: u64 = 12289;

/// `x` repeated in both 32-bit lanes.
pub const fn lanes(x: u64) -> u64 {
	x | (x << 32)
}

/// Smallest all-ones mask covering `max`.
pub const fn mask_of(max: u64) -> u64 {
	if max == 0 { 0 } else { u64::MAX >> max.leading_zeros() }
}

pub fn inv_mod_q(x: u64) -> u64 {
	pow_mod_q(x % Q, Q - 2)
}

pub fn pow_mod_q(mut b: u64, mut e: u64) -> u64 {
	let mut r = 1;
	b %= Q;
	while e > 0 {
		if e & 1 == 1 {
			r = r * b % Q;
		}
		b = b * b % Q;
		e >>= 1;
	}
	r
}

/// A word of two lazily reduced residues. See the module documentation.
#[derive(Clone, Copy, Debug)]
pub struct Lz {
	pub w: Wire,
	/// Upper bound of either lane, as an integer.
	pub max: u64,
	/// `lane = scale * x + off[lane] (mod q)`.
	pub scale: u64,
	pub off: [u64; 2],
}

/// One signed power of two of a constant multiplier.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Term {
	pub neg: bool,
	pub sh: u32,
}

/// Value of a term list modulo q.
pub fn terms_mod_q(terms: &[Term]) -> u64 {
	let mut a = 0i64;
	for t in terms {
		let p = pow_mod_q(2, t.sh as u64) as i64;
		a += if t.neg { -p } else { p };
	}
	a.rem_euclid(Q as i64) as u64
}

fn check(max: u64) -> u64 {
	assert!(max < 1 << 32, "lane bound {max} does not fit 32 bits");
	max
}

impl Lz {
	/// A word whose lanes are known to be at most `max` and equal to `x + off` exactly.
	pub fn input(w: Wire, max: u64, off: u64) -> Self {
		Lz { w, max: check(max), scale: 1, off: [off % Q; 2] }
	}

	pub fn add(self, b: &CircuitBuilder, rhs: Lz) -> Lz {
		assert_eq!(self.scale, rhs.scale, "adding residues of different scale");
		Lz {
			w: b.iadd_32(self.w, rhs.w),
			max: check(self.max + rhs.max),
			scale: self.scale,
			off: [(self.off[0] + rhs.off[0]) % Q, (self.off[1] + rhs.off[1]) % Q],
		}
	}

	/// `mask - lane` in each lane, where `mask` is all ones over the lane's bound: one XOR with
	/// a constant. The result stands for `-x`.
	pub fn comp(self, b: &CircuitBuilder) -> Lz {
		let m = mask_of(self.max);
		Lz {
			w: b.bxor(self.w, b.add_constant_64(lanes(m))),
			max: m,
			scale: (Q - self.scale) % Q,
			off: [(m + Q - self.off[0]) % Q, (m + Q - self.off[1]) % Q],
		}
	}

	/// Flips the sign bookkeeping: the same lanes read as `scale * (-x) + off`.
	fn negated_view(self) -> Lz {
		Lz { scale: (Q - self.scale) % Q, ..self }
	}

	/// `self - rhs` as residues: `self + (mask - rhs)`.
	pub fn sub(self, b: &CircuitBuilder, rhs: Lz) -> Lz {
		assert_eq!(self.scale, rhs.scale, "subtracting residues of different scale");
		// comp(rhs) stands for -x_rhs at scale -s; read it as (x_self - x_rhs) at scale s.
		let c = rhs.comp(b).negated_view();
		Lz {
			w: b.iadd_32(self.w, c.w),
			max: check(self.max + c.max),
			scale: self.scale,
			off: [(self.off[0] + c.off[0]) % Q, (self.off[1] + c.off[1]) % Q],
		}
	}

	pub fn shl(self, b: &CircuitBuilder, j: u32) -> Lz {
		let f = pow_mod_q(2, j as u64);
		Lz {
			w: b.sll32(self.w, j),
			max: check(self.max << j),
			scale: self.scale * f % Q,
			off: [self.off[0] * f % Q, self.off[1] * f % Q],
		}
	}

	/// Multiplication by the constant `sum(+-2^sh)`: one addition per term after the first.
	pub fn mul_terms(self, b: &CircuitBuilder, terms: &[Term]) -> Lz {
		assert!(!terms.is_empty());
		let need_comp = terms.iter().any(|t| t.neg);
		let m = mask_of(self.max);
		let comp = if need_comp { Some(b.bxor(self.w, b.add_constant_64(lanes(m)))) } else { None };
		let alpha = terms_mod_q(terms);
		let mut acc: Option<Wire> = None;
		let mut max = 0u64;
		let mut neg_const = 0u64; // sum over negative terms of mask * 2^sh, modulo q
		for t in terms {
			let (src, bound) = if t.neg { (comp.unwrap(), m) } else { (self.w, self.max) };
			assert!(bound.leading_zeros() >= 32 + t.sh, "term overflows its lane");
			let term = b.sll32(src, t.sh);
			max = check(max + (bound << t.sh));
			if t.neg {
				neg_const = (neg_const + (m % Q) * pow_mod_q(2, t.sh as u64)) % Q;
			}
			acc = Some(match acc {
				None => term,
				Some(a) => b.iadd_32(a, term),
			});
		}
		Lz {
			w: acc.unwrap(),
			max,
			scale: self.scale * alpha % Q,
			off: [(self.off[0] * alpha + neg_const) % Q, (self.off[1] * alpha + neg_const) % Q],
		}
	}

	/// Bound of [`Lz::mul_terms`] without building anything; `None` if a lane would overflow.
	pub fn mul_terms_bound(max: u64, terms: &[Term]) -> Option<u64> {
		let m = mask_of(max);
		let mut total = 0u64;
		for t in terms {
			let bound = if t.neg { m } else { max };
			if bound.leading_zeros() < 32 + t.sh {
				return None;
			}
			total += bound << t.sh;
			if total >= 1 << 32 {
				return None;
			}
		}
		Some(total)
	}

	/// One reduction step: with `lane = lo + 2^12 hi`, the result is `3 lo + (mask - hi)`.
	/// Since `3 * 2^12 = -1 (mod q)`, this is `3 * lane + mask (mod q)`. Two additions.
	/// `extra_mask_bits` widens the mask (any all-ones mask covering `hi` is valid).
	pub fn reduce_with(self, b: &CircuitBuilder, extra_mask_bits: [u32; 2]) -> Lz {
		let hi = b.srl32(self.w, 12);
		let lo = b.bxor(self.w, b.sll32(hi, 12));
		let three_lo = b.iadd_32(lo, b.sll32(lo, 1));
		let m0 = mask_of(self.max >> 12);
		let ms = [0, 1].map(|l| (m0 << extra_mask_bits[l]) | mask_of((1u64 << extra_mask_bits[l]) - 1));
		let mconst = ms[0] | (ms[1] << 32);
		let nhi = b.bxor(hi, b.add_constant_64(mconst));
		let lo_max = self.max.min(4095);
		Lz {
			w: b.iadd_32(three_lo, nhi),
			max: check(3 * lo_max + ms[0].max(ms[1])),
			scale: self.scale * 3 % Q,
			off: [(self.off[0] * 3 + ms[0]) % Q, (self.off[1] * 3 + ms[1]) % Q],
		}
	}

	pub fn reduce(self, b: &CircuitBuilder) -> Lz {
		self.reduce_with(b, [0, 0])
	}

	/// Bound of [`Lz::reduce`] for an input bound.
	pub fn reduce_bound(max: u64) -> u64 {
		3 * max.min(4095) + mask_of(max >> 12)
	}

	/// Adds a constant below q to each lane so that the offset becomes zero. One addition.
	pub fn clear_off(self, b: &CircuitBuilder) -> Lz {
		let c = [0, 1].map(|l| (Q - self.off[l]) % Q);
		Lz {
			w: b.iadd_32(self.w, b.add_constant_64(c[0] | (c[1] << 32))),
			max: check(self.max + c[0].max(c[1])),
			scale: self.scale,
			off: [0, 0],
		}
	}

	/// Lane-wise product of two words with zero offset: one AND and one addition per bit of
	/// the multiplier's bound. `self.max * rhs.max` must fit a lane.
	pub fn mul_var(self, b: &CircuitBuilder, rhs: Lz) -> Lz {
		assert_eq!(self.off, [0, 0]);
		assert_eq!(rhs.off, [0, 0]);
		let max = check(self.max.checked_mul(rhs.max).expect("product bound"));
		let bits = 64 - rhs.max.leading_zeros();
		let mut acc: Option<Wire> = None;
		for i in 0..bits {
			// All ones in a lane whose multiplier bit i is set.
			let mask = b.sra32(b.sll32(rhs.w, 31 - i), 31);
			let term = b.band(b.sll32(self.w, i), mask);
			acc = Some(match acc {
				None => term,
				Some(a) => b.iadd_32(a, term),
			});
		}
		Lz { w: acc.unwrap(), max, scale: self.scale * rhs.scale % Q, off: [0, 0] }
	}
}

/// Exact lane-wise square of a word whose lanes are below `2^bits` (plain integers, no residue
/// bookkeeping). `bits <= 16`.
pub fn square_lanes(b: &CircuitBuilder, w: Wire, bits: u32) -> Wire {
	assert!(bits <= 16);
	let mut acc: Option<Wire> = None;
	for i in 0..bits {
		let mask = b.sra32(b.sll32(w, 31 - i), 31);
		let term = b.band(b.sll32(w, i), mask);
		acc = Some(match acc {
			None => term,
			Some(a) => b.iadd_32(a, term),
		});
	}
	acc.unwrap()
}
