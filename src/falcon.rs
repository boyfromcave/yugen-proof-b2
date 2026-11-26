//! Falcon-512 verification (yugen-spec section 11.4, F1 to F5), written from the specification
//! and `yugen-falcon/docs/circuit-notes.md` for 64-bit word constraints, with no integer
//! multiplication constraint.
//!
//! Witness words (two coefficients per word, coefficient `2i` in the low 32-bit lane):
//! `h[t]` (14 bits); `a[t] = s2[t] + 2048` (12 bits); `b[t] = s1[t] + 6144` (14 bits); the
//! 40-byte nonce as five lanes.
//!
//! F4 is checked in transform form: with `d = c - s1`, `s2 h = d` in `Z_q[x]/(x^512 + 1)` holds
//! exactly when `NTT(h)[p] NTT(s2)[p] = NTT(d)[p] (mod q)` at the 512 roots (`ntt.rs`). As
//! SPEC-68 allows, `c` enters as the accepted draw itself (below 61445), not reduced, and the
//! bound on the quotient `k` does not appear: every lane is an exact integer and the check is a
//! congruence.

use binius_frontend::Wire;

use crate::{
	cx::{Cx, Group},
	lazy::{Lz, Q, Term, lanes, square_lanes},
	native::{HTP_SAMPLES, N},
	ntt,
	sponge::{self, RATE_LANES, SHAKE_PAD, State, Stream},
};

pub struct FalconWires {
	/// 256 words of `h`.
	pub h: Vec<Wire>,
	/// 256 words of `s2 + 2048`.
	pub s2: Vec<Wire>,
	/// 256 words of `s1 + 6144`.
	pub s1: Vec<Wire>,
	pub nonce: [Wire; 5],
	/// The 128 seven-byte groups of `enc(h)` after the header, each in byte order (low byte
	/// first), for the caller to hash.
	pub enc_groups: Vec<Wire>,
}

const M8: u64 = 0x00ff_00ff_00ff_00ff;
const M16: u64 = 0x0000_ffff_0000_ffff;
const LOW32: u64 = 0xffff_ffff;

/// Number of rejected draws that still leaves 512 accepted.
const MAX_REJECTED: u64 = (HTP_SAMPLES - N) as u64;

/// The seven bytes that hold four 14-bit coefficients, most significant bit first, as a
/// little-endian integer (so that it can be laid into Keccak lanes).
pub fn enc_group(cx: &Cx, x: Wire, y: Wire) -> Wire {
	let b = &cx.b;
	// Big-endian value h0 << 42 | h1 << 28 | h2 << 14 | h3 from x = (h0, h1), y = (h2, h3).
	let g = b.bxor_multi(&[
		b.shl(x, 42),
		b.shl(b.shr(x, 32), 28),
		b.shr(b.shl(y, 32), 18),
		b.shr(y, 32),
	]);
	// Byte reversal of the 64-bit word, then drop the (zero) low byte.
	let t1 = b.bxor(b.shl(b.band(g, cx.c(M8)), 8), b.band(b.shr(g, 8), cx.c(M8)));
	let t2 = b.bxor(b.shl(b.band(t1, cx.c(M16)), 16), b.band(b.shr(t1, 16), cx.c(M16)));
	let t3 = b.bxor(b.shl(t2, 32), b.shr(t2, 32));
	b.shr(t3, 8)
}

/// F2: the first 512 accepted draws of `SHAKE256(nonce || m)`, in order, as 256 words of two
/// 16-bit values. No data-dependent control flow: the accepted draws are moved down by the
/// number of rejected draws before them through eight fixed layers.
fn hash_to_point(cx: &Cx, nonce: &[Wire; 5], m: &[Wire; 8]) -> Vec<Wire> {
	let b = &cx.b;
	let mut s = Stream::new();
	s.words(b, nonce).words(b, m);
	let mut state: State = sponge::absorb(b, None, &s.finish(b, SHAKE_PAD));
	let mut t_words = Vec::with_capacity(HTP_SAMPLES / 2);
	for blk in 0..10 {
		if blk > 0 {
			binius_circuits::keccak::permutation::keccak_f1600(b, &mut state);
		}
		for &lane in &state[..RATE_LANES] {
			// Draws are big-endian byte pairs: swap the bytes of each 16-bit field.
			let sw = b.bxor(b.shl(b.band(lane, cx.c(M8)), 8), b.band(b.shr(lane, 8), cx.c(M8)));
			for half in [sw, b.shr(sw, 32)] {
				let lo = b.band(half, cx.c(0xffff));
				let hi = b.band(half, cx.c(0xffff_0000));
				t_words.push(b.bxor(lo, b.shl(hi, 16)));
			}
		}
	}
	assert_eq!(t_words.len(), HTP_SAMPLES / 2);
	compact_accepted(cx, &t_words)
}

/// From 340 words of two 16-bit draws each: asserts that at most 168 draws are 61445 or more,
/// and returns the first 512 draws below 61445, in order, as 256 words.
pub fn compact_accepted(cx: &Cx, t_words: &[Wire]) -> Vec<Wire> {
	let b = &cx.b;
	assert_eq!(t_words.len(), HTP_SAMPLES / 2);

	// Rejected flags and the count of rejected draws before each draw.
	let mut count = cx.c(0);
	let mut elems = Vec::with_capacity(t_words.len());
	for &t in t_words {
		// Bit 16 of a lane is set exactly when its draw is at least 61445.
		let s = b.iadd_32(t, cx.c(lanes(65536 - 61445)));
		let rej = b.srl32(b.sll32(s, 15), 31); // (rej_even, rej_odd), one bit each
		let both = b.bxor(count, b.shl(count, 32));
		let r = b.iadd_32(both, b.shl(rej, 32)); // (count, count + rej_even)
		count = b.iadd_32(b.shr(r, 32), b.shr(rej, 32));
		// Element: draw in bits 0..16, shift count from bit 16; a rejected draw becomes zero.
		let keep = b.bnot(b.sra32(b.sll32(s, 15), 31));
		elems.push(b.band(b.bxor(t, b.sll32(r, 16)), keep));
	}
	// At least 512 accepted: at most 168 rejected. `count` is at most 680.
	let sum = b.iadd_32(count, cx.c(255 - MAX_REJECTED));
	cx.assert_zero(Group::HtpCount, b.shr(sum, 8));

	// Layer k moves an element down by 2^k positions if bit k of its count is set. Processing
	// the low bit first keeps accepted elements in distinct positions (docs/statement-layout.md).
	let zero = cx.c(0);
	for k in 0..8u32 {
		let moving: Vec<Wire> =
			elems.iter().map(|&w| b.band(w, b.sra32(b.sll32(w, 31 - (16 + k)), 31))).collect();
		let at = |i: usize| moving.get(i).copied().unwrap_or(zero);
		elems = (0..elems.len())
			.map(|p| {
				let stay = b.bxor(elems[p], moving[p]);
				let arriving = if k == 0 {
					b.bxor(b.shr(at(p), 32), b.shl(at(p + 1), 32))
				} else {
					at(p + (1 << (k - 1)))
				};
				b.bxor(stay, arriving)
			})
			.collect();
	}
	elems[..N / 2].iter().map(|&w| b.band(w, cx.c(lanes(0xffff)))).collect()
}

/// Sum of the two lanes of a word as one integer.
fn fold(cx: &Cx, w: Wire) -> Wire {
	let b = &cx.b;
	b.iadd_32(b.band(w, cx.c(LOW32)), b.shr(w, 32))
}

/// Sum of all lanes of the words, where a lane of any word is below `2^lane_bits`.
fn sum_lanes(cx: &Cx, words: &[Wire], lane_bits: u32) -> Wire {
	let b = &cx.b;
	let chunk = 1usize << (31 - lane_bits);
	let mut total: Option<Wire> = None;
	for ch in words.chunks(chunk) {
		let part = ch[1..].iter().fold(ch[0], |acc, &w| b.iadd_32(acc, w));
		let f = fold(cx, part);
		total = Some(match total {
			None => f,
			Some(t) => b.iadd(t, f).0,
		});
	}
	total.unwrap()
}

/// Adds C8 and C9 for a fresh witness `(h, nonce, s2, s1)` against the public digest `m`.
pub fn falcon(cx: &Cx, m: &[Wire; 8]) -> FalconWires {
	let b = &cx.b;
	let h: Vec<Wire> = (0..N / 2).map(|_| b.add_witness()).collect();
	let s2: Vec<Wire> = (0..N / 2).map(|_| b.add_witness()).collect();
	let s1: Vec<Wire> = (0..N / 2).map(|_| b.add_witness()).collect();
	let nonce: [Wire; 5] = std::array::from_fn(|_| b.add_witness());

	let above14 = cx.c(lanes(LOW32 & !0x3fff));
	let above12 = cx.c(lanes(LOW32 & !0xfff));
	for i in 0..N / 2 {
		// F1 / C8: 14 bits, and h + 4095 does not reach 2^14.
		cx.assert_zero(Group::HWidth, b.band(h[i], above14));
		let hs = b.iadd_32(h[i], cx.c(lanes((1 << 14) - Q)));
		cx.assert_zero(Group::HMax, b.band(hs, cx.c(lanes(1 << 14))));
		// F3: a = s2 + 2048 has 12 bits and is not zero (a + 4095 reaches 2^12).
		cx.assert_zero(Group::S2Width, b.band(s2[i], above12));
		let ss = b.iadd_32(s2[i], cx.c(lanes(4095)));
		cx.assert_zero(Group::S2Min, b.band(b.bnot(ss), cx.c(lanes(1 << 12))));
		// b = s1 + 6144 has 14 bits, so s1 is in [-6144, 10239]; F5 then forces |s1| <= 5833.
		cx.assert_zero(Group::S1Width, b.band(s1[i], above14));
	}

	let enc_groups: Vec<Wire> = (0..N / 4).map(|g| enc_group(cx, h[2 * g], h[2 * g + 1])).collect();

	// F2 and d = c - s1.
	let c = hash_to_point(cx, &nonce, m);
	let plan = ntt::plan(65535 + 16383);
	let lz_h: Vec<Lz> = h.iter().map(|&w| Lz::input(w, 16383, 0)).collect();
	let lz_s2: Vec<Lz> = s2.iter().map(|&w| Lz::input(w, 4095, 2048)).collect();
	let lz_d: Vec<Lz> = (0..N / 2)
		.map(|i| Lz::input(c[i], 65535, 0).sub(b, Lz::input(s1[i], 16383, 6144)))
		.collect();

	// F4 at the 512 roots.
	let hh = ntt::ntt_circuit(b, &lz_h, &plan);
	let ss = ntt::ntt_circuit(b, &lz_s2, &plan);
	let dd = ntt::ntt_circuit(b, &lz_d, &plan);
	for i in 0..N / 2 {
		let x = hh[i].reduce(b).clear_off(b);
		let y = ss[i].reduce(b).clear_off(b);
		let p = x.mul_var(b, y); // scale 9
		let d9 = dd[i].mul_terms(b, &[Term { neg: false, sh: 0 }, Term { neg: false, sh: 3 }]); // scale 9
		let e = p.sub(b, d9); // stands for 9 (h s2 - d), which must be 0 modulo q
		// Two reduction steps give an integer below 2q that is congruent to a known constant;
		// the mask widths are chosen so that exactly one integer in range has that residue.
		// If a lane's residue is ambiguous, a constant is added to that lane first (one more
		// addition, needed for few words). Gates of a rejected choice are unused and removed.
		let unique = |f: &Lz, l: usize| f.off[l] + Q > f.max;
		let f0 = e.reduce(b).reduce(b);
		let f = if unique(&f0, 0) && unique(&f0, 1) {
			f0
		} else {
			(1..64u64)
				.find_map(|n| {
					let c = [0, 1].map(|l| if unique(&f0, l) { 0 } else { 100 * n });
					let shifted = Lz {
						w: b.iadd_32(e.w, cx.c(c[0] | (c[1] << 32))),
						max: e.max + 100 * n,
						scale: e.scale,
						off: [(e.off[0] + c[0]) % Q, (e.off[1] + c[1]) % Q],
					};
					assert!(shifted.max < 1 << 32);
					let f = shifted.reduce(b).reduce(b);
					(unique(&f, 0) && unique(&f, 1)).then_some(f)
				})
				.expect("a constant that makes the residue unique")
		};
		let expect = f.off[0] | (f.off[1] << 32);
		cx.assert_eq(Group::Product, f.w, cx.c(expect));
	}

	// F5: sum (a - 2048)^2 + sum (b - 6144)^2 <= bound, as
	// sum a^2 + sum b^2 + const <= bound + 4096 sum a + 12288 sum b over the integers.
	let sq_a: Vec<Wire> = s2.iter().map(|&w| square_lanes(b, w, 12)).collect();
	let sq_b: Vec<Wire> = s1.iter().map(|&w| square_lanes(b, w, 14)).collect();
	let sum_sq = b.iadd(sum_lanes(cx, &sq_a, 24), sum_lanes(cx, &sq_b, 28)).0;
	let sum_a = sum_lanes(cx, &s2, 12);
	let sum_b = sum_lanes(cx, &s1, 14);
	let lhs = b.iadd(sum_sq, cx.c(512 * (1 << 22) + 512 * 6144 * 6144)).0;
	let twelve_k = b.iadd(b.shl(sum_b, 12), b.shl(sum_b, 13)).0;
	let rhs = b.iadd(b.iadd(cx.c(cx.norm_bound), b.shl(sum_a, 12)).0, twelve_k).0;
	// rhs < lhs must be false.
	cx.assert_zero(Group::Norm, b.shr(b.icmp_ult(rhs, lhs), 63));

	FalconWires { h, s2, s1, nonce, enc_groups }
}

/// C8 and C9 alone, with `m` public: the circuit the Falcon tests run.
pub struct FalconOnly {
	pub circuit: binius_frontend::Circuit,
	pub m: [Wire; 8],
	pub wires: FalconWires,
}

pub fn build_falcon_only(cfg: crate::cx::Config) -> FalconOnly {
	let cx = Cx::new(cfg);
	let m: [Wire; 8] = std::array::from_fn(|_| cx.b.add_inout());
	let wires = falcon(&cx, &m);
	// The key encoding is hashed by the caller in the statement; here it is kept alive.
	for &g in &wires.enc_groups {
		cx.b.force_commit(g);
	}
	FalconOnly { circuit: cx.b.build(), m, wires }
}
