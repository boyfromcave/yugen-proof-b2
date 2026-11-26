//! The negacyclic transform of `Z_q[x]/(x^512 + 1)` as a tree of factorisations, natively and
//! in circuit.
//!
//! `x^(2 len) - r = (x^len - zeta)(x^len + zeta)` with `zeta^2 = r`, from `x^512 - (-1)` down to
//! 512 linear factors. A butterfly `(u, v) -> (u + zeta v, u - zeta v)` on coefficients `j` and
//! `j + len` of a block reduces the block modulo the two factors, so after nine layers position
//! `p` holds `f(root_p)`, and `f -> (f(root_p))_p` is a ring isomorphism onto `Z_q^512`.
//!
//! In circuit a word holds coefficients `2i` and `2i + 1`. For `len >= 2` both lanes of a word
//! are in the same half of a block and share `zeta`, so one sequence of word operations does two
//! butterflies. The last layer (`len = 1`) pairs the two lanes of one word.

use binius_frontend::{CircuitBuilder, Wire};

use crate::lazy::{Lz, Q, Term, inv_mod_q, lanes, mask_of, pow_mod_q, terms_mod_q};

pub const N: usize = 512;

/// Smallest `psi` with `psi^512 = -1 (mod q)`: a primitive 1024th root of unity.
pub fn psi() -> u64 {
	(2..Q).find(|&g| pow_mod_q(g, 512) == Q - 1).unwrap()
}

/// Exponents `E` (with `r = psi^E`) of the blocks of each layer; layer `l` has `2^l` blocks of
/// `len = 256 >> l`, and its twiddle is `psi^(E/2)`.
pub fn block_exponents() -> Vec<Vec<u64>> {
	let mut layers = vec![vec![512u64]];
	for _ in 1..9 {
		let prev = layers.last().unwrap();
		let mut next = Vec::with_capacity(prev.len() * 2);
		for &e in prev {
			next.push(e / 2);
			next.push((e / 2 + 512) % 1024);
		}
		layers.push(next);
	}
	layers
}

/// Twiddles per layer and block.
pub fn zetas() -> Vec<Vec<u64>> {
	let p = psi();
	block_exponents().into_iter().map(|l| l.into_iter().map(|e| pow_mod_q(p, e / 2)).collect()).collect()
}

/// The root each output position evaluates at.
pub fn roots() -> [u64; N] {
	let z = zetas();
	let mut r = [0u64; N];
	for (blk, &zeta) in z[8].iter().enumerate() {
		r[2 * blk] = zeta;
		r[2 * blk + 1] = Q - zeta;
	}
	r
}

/// The transform on canonical residues, by the butterfly tree.
pub fn ntt_ref(a: &[u64; N]) -> [u64; N] {
	let mut a = *a;
	let z = zetas();
	for (l, layer) in z.iter().enumerate() {
		let len = 256 >> l;
		for (blk, &zeta) in layer.iter().enumerate() {
			let start = blk * 2 * len;
			for j in start..start + len {
				let (u, t) = (a[j], zeta * a[j + len] % Q);
				a[j] = (u + t) % Q;
				a[j + len] = (u + Q - t) % Q;
			}
		}
	}
	a
}

/// Non-adjacent form of a non-zero integer, as signed powers of two.
fn naf(v: i64) -> Vec<Term> {
	let neg_all = v < 0;
	let mut x = v.unsigned_abs();
	let mut out = Vec::new();
	let mut sh = 0;
	while x != 0 {
		if x & 1 == 1 {
			let d = 2 - (x & 3) as i64; // 1 or -1
			out.push(Term { neg: (d < 0) != neg_all, sh });
			x = (x as i64 - d) as u64;
		}
		x >>= 1;
		sh += 1;
	}
	out
}

fn binary(v: u64) -> Vec<Term> {
	(0..64).filter(|i| v >> i & 1 == 1).map(|sh| Term { neg: false, sh }).collect()
}

/// How one twiddle multiplication is done: `t = reduce(reduce(v) * alpha) << j`, with
/// `9 * 2^j * alpha = zeta (mod q)`.
#[derive(Clone, Debug)]
pub struct Mult {
	pub terms: Vec<Term>,
	pub j: u32,
}

/// Search limits of the plan. Fixed constants of the circuit.
pub const J_MAX: u32 = 2;
pub const K_MAX: i64 = 24;

/// Cheapest multiplier form for `zeta` when the reduced multiplicand is at most `v1_max`.
/// Deterministic: fewest terms, then smallest output mask, then smallest `j`, then first found.
pub fn plan_mult(zeta: u64, v1_max: u64) -> (Mult, u64) {
	let mut best: Option<(usize, u64, Mult)> = None;
	for j in 0..=J_MAX {
		let target = zeta * inv_mod_q(9 * (1 << j)) % Q;
		for k in 0..=K_MAX {
			for val in [target as i64 + k * Q as i64, target as i64 - (k + 1) * Q as i64] {
				let mut forms = vec![naf(val)];
				if val > 0 {
					forms.push(binary(val as u64));
				}
				for terms in forms {
					if terms.is_empty() || terms.iter().all(|t| t.neg) {
						continue;
					}
					let Some(m_max) = Lz::mul_terms_bound(v1_max, &terms) else { continue };
					debug_assert_eq!(terms_mod_q(&terms), target);
					let t_mask = mask_of(Lz::reduce_bound(m_max) << j);
					let key = (terms.len(), t_mask);
					if best.as_ref().is_none_or(|(n, g, _)| key < (*n, *g)) {
						best = Some((terms.len(), t_mask, Mult { terms, j }));
					}
				}
			}
		}
	}
	let (_, growth, m) = best.expect("a binary form of the canonical multiplier always fits");
	(m, growth)
}

/// The whole schedule: a multiplier form per layer and block. `in_max` bounds every input lane
/// of every transform that uses the plan.
pub struct Plan {
	pub mults: Vec<Vec<Mult>>,
	/// Bound of every lane entering each layer, and after the last.
	pub bounds: Vec<u64>,
}

pub fn plan(in_max: u64) -> Plan {
	let z = zetas();
	let mut bound = in_max;
	let mut bounds = vec![bound];
	let mut mults = Vec::new();
	for layer in &z {
		let v1_max = Lz::reduce_bound(bound);
		let mut growth = 0;
		let mut row = Vec::new();
		for &zeta in layer {
			let (m, g) = plan_mult(zeta, v1_max);
			growth = growth.max(g);
			row.push(m);
		}
		bound += growth;
		assert!(bound < 1 << 32);
		bounds.push(bound);
		mults.push(row);
	}
	Plan { mults, bounds }
}

/// `zeta * v` at the scale of `u`: pre-reduce, multiply by the planned constant, reduce, shift.
pub fn twiddle(b: &CircuitBuilder, v: Lz, m: &Mult, zeta: u64) -> Lz {
	let t = v.reduce(b).mul_terms(b, &m.terms).reduce(b).shl(b, m.j);
	// The planned constant times 9 * 2^j is zeta: `t` stands for `zeta * x_v` at the scale of v.
	assert_eq!(t.scale, v.scale * zeta % Q, "plan does not multiply by the twiddle");
	Lz { scale: v.scale, ..t }
}

/// The transform of 256 words (coefficients `2i`, `2i + 1`). Output word `i` holds positions
/// `2i` and `2i + 1` of [`ntt_ref`], each as `lane = x + off (mod q)` with scale 1.
pub fn ntt_circuit(b: &CircuitBuilder, input: &[Lz], plan: &Plan) -> Vec<Lz> {
	assert_eq!(input.len(), N / 2);
	let z = zetas();
	let mut a = input.to_vec();
	for l in 0..8 {
		let half = 128 >> l; // word distance
		for blk in 0..1 << l {
			let start = blk * 2 * half;
			for i in start..start + half {
				let (u, v) = (a[i], a[i + half]);
				let t = twiddle(b, v, &plan.mults[l][blk], z[l][blk]);
				a[i] = u.add(b, t);
				a[i + half] = u.sub(b, t);
			}
		}
	}
	// Last layer: the butterfly is between the two lanes of one word.
	for (i, w) in a.iter_mut().enumerate() {
		let hi = b.shr(w.w, 32);
		let vv = Lz { w: b.bxor(hi, b.shl(hi, 32)), off: [w.off[1]; 2], ..*w };
		let lo = b.shl(w.w, 32);
		let uu = Lz { w: b.bxor(lo, b.shr(lo, 32)), off: [w.off[0]; 2], ..*w };
		let t = twiddle(b, vv, &plan.mults[8][i], z[8][i]);
		// Lane 0 gets u + t, lane 1 gets u + (mask - t): one addition.
		let m = mask_of(t.max);
		let mixed = b.bxor(t.w, b.add_constant_64(m << 32));
		assert!(uu.max + m < 1 << 32);
		*w = Lz {
			w: b.iadd_32(uu.w, mixed),
			max: uu.max + m,
			scale: uu.scale,
			off: [(uu.off[0] + t.off[0]) % Q, (uu.off[1] + m + Q - t.off[1]) % Q],
		};
	}
	a
}

/// Packs 512 lane values into 256 words natively.
pub fn pack(vals: &[u64; N]) -> Vec<u64> {
	(0..N / 2).map(|i| vals[2 * i] | (vals[2 * i + 1] << 32)).collect()
}

pub fn lane_const(b: &CircuitBuilder, x: u64) -> Wire {
	b.add_constant_64(lanes(x))
}
