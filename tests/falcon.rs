//! The Falcon gadgets against second definitions: the coverage vectors, every twiddle
//! multiplier on every residue, the key packing on every coefficient value, the compaction of
//! accepted draws on adversarial patterns, and the lane arithmetic at its bounds.

mod common;

use binius_core::word::Word;
use binius_frontend::Wire;
use yugen_proof_b2::{
	cx::{Config, Cx, Group},
	falcon::{build_falcon_only, compact_accepted, enc_group},
	lazy::{Lz, Q, mask_of, square_lanes},
	native::{self as nat, N},
	ntt,
	witness::{FalconRaw, fill_falcon},
};

fn rng(seed: u64) -> impl FnMut() -> u64 {
	let mut x = seed;
	move || {
		x ^= x << 13;
		x ^= x >> 7;
		x ^= x << 17;
		x
	}
}

fn hexv(v: &serde_json::Value) -> Vec<u8> {
	hex::decode(v.as_str().unwrap()).unwrap()
}

#[test]
fn falcon_coverage_vectors() {
	let fo = build_falcon_only(Config::default());
	let vectors = common::load("falcon_coverage");
	let mut n = 0;
	for v in vectors.iter().filter(|v| v["kind"] == "coverage") {
		let pk: [u8; 897] = hexv(&v["pk"]).try_into().unwrap();
		let (header, h) = nat::dec_h(&pk);
		assert_eq!(header, 0x09);
		let nonce: [u8; 40] = hexv(&v["nonce"]).try_into().unwrap();
		let m: [u8; 64] = hexv(&v["sig_digest"]).try_into().unwrap();
		let le16 = |f: &str| -> Vec<i16> { hexv(&v[f]).chunks(2).map(|c| i16::from_le_bytes([c[0], c[1]])).collect() };
		let s2: [i16; N] = le16("s2_le16").try_into().unwrap();
		// The native definitions agree with the vector's c, s1 and norm.
		let draws = nat::htp_draws(&nonce, &m);
		let c = nat::htp_accepted(&draws).unwrap();
		let c_vec = le16("hash_to_point_le16");
		assert!(c.iter().zip(&c_vec).all(|(&a, &b)| a as u64 % Q == b as u16 as u64));
		let s1 = nat::s1_of(&c, &s2, &h);
		assert_eq!(s1.to_vec(), le16("s1_le16"));
		let norm: u64 = s1.iter().chain(s2.iter()).map(|&x| (x as i64 * x as i64) as u64).sum();
		assert_eq!(norm.to_string(), v["norm"].as_str().unwrap());
		assert_eq!(nat::falcon_check(&h, &m, &nonce, &s2), Ok(()));
		// The circuit accepts it, and refuses it with one coefficient of s2 moved by one.
		let raw = FalconRaw::natural(&h, &nonce, &s2, &m);
		fill_falcon(&fo, &m, &raw).unwrap_or_else(|e| panic!("coverage vector {n}: {e:?}"));
		let mut bad = raw.clone();
		bad.s2[n % 256] += 1;
		assert!(fill_falcon(&fo, &m, &bad).is_err());
		let mut m2 = m;
		m2[n] ^= 1;
		assert!(fill_falcon(&fo, &m2, &raw).is_err());
		n += 1;
	}
	assert_eq!(n, 16);
}

/// Every twiddle multiplier of the plan, on every residue in both lanes, against
/// `zeta * x mod q` with `zeta` recomputed here from the roots of x^512 + 1.
#[test]
fn every_twiddle_multiplier_on_every_residue() {
	// Second definition of the twiddles: the node whose two children evaluate at root sets
	// S and -S has zeta with zeta^(size) = product structure; recompute from the roots of the
	// leaves below each block instead of from the exponent table.
	let roots = ntt::roots();
	let zetas = ntt::zetas();
	for (l, layer) in zetas.iter().enumerate() {
		let len = 256 >> l;
		for (blk, &zeta) in layer.iter().enumerate() {
			// Every root r under the left child satisfies r^len = zeta, under the right -zeta.
			let start = blk * 2 * len;
			for p in start..start + len {
				assert_eq!(yugen_proof_b2::lazy::pow_mod_q(roots[p], len as u64), zeta);
				assert_eq!(yugen_proof_b2::lazy::pow_mod_q(roots[p + len], len as u64), Q - zeta);
			}
		}
	}
	let plan = ntt::plan(65535 + 16383);
	// Each multiplier with the input bound of its own layer.
	let flat: Vec<(u64, &ntt::Mult, u64)> = (0..9)
		.flat_map(|l| zetas[l].iter().copied().zip(plan.mults[l].iter()).map(move |(z, m)| (z, m, l)))
		.map(|(z, m, l)| (z, m, plan.bounds[l]))
		.collect();
	assert_eq!(flat.len(), 511);
	let cx = Cx::new(Config::default());
	let b = &cx.b;
	let input = b.add_inout();
	let in_max = plan.bounds[0];
	let outs: Vec<Lz> = flat
		.iter()
		.map(|(zeta, m, bound)| {
			let t = ntt::twiddle(b, Lz::input(input, *bound, 0), m, *zeta);
			b.force_commit(t.w);
			t
		})
		.collect();
	let circuit = cx.b.build();
	// Lane 0 walks 0..q, lane 1 walks the same residues plus a multiple of q up to the bound.
	let top = (in_max / Q - 1) * Q;
	for x in 0..Q {
		let y = Q - 1 - x;
		let mut f = circuit.new_witness_filler();
		f[input] = Word::from_u64(x | ((y + top) << 32));
		circuit.populate_wire_witness(&mut f).unwrap();
		for ((zeta, _, _), o) in flat.iter().zip(&outs) {
			let w = f[o.w].as_u64();
			let (v0, v1) = (w & 0xffff_ffff, w >> 32);
			assert!(v0 <= o.max && v1 <= o.max);
			assert_eq!(v0 % Q, (zeta * x + o.off[0]) % Q);
			assert_eq!(v1 % Q, (zeta * y + o.off[1]) % Q);
		}
	}
}

/// `enc(h)` groups: every 14-bit value in each of the four positions of a group.
#[test]
fn key_packing_on_every_coefficient_value() {
	let cx = Cx::new(Config::default());
	let (x, y) = (cx.b.add_inout(), cx.b.add_inout());
	let g = enc_group(&cx, x, y);
	cx.b.force_commit(g);
	let circuit = cx.b.build();
	let mut r = rng(7);
	for pos in 0..4 {
		for val in 0..1u64 << 14 {
			let mut h = [0u16; N];
			for k in 0..4 {
				h[k] = if k == pos { val as u16 } else { (r() & 0x3fff) as u16 };
			}
			let mut f = circuit.new_witness_filler();
			f[x] = Word::from_u64(h[0] as u64 | (h[1] as u64) << 32);
			f[y] = Word::from_u64(h[2] as u64 | (h[3] as u64) << 32);
			circuit.populate_wire_witness(&mut f).unwrap();
			let enc = nat::enc_h(&h);
			let mut want = [0u8; 8];
			want[..7].copy_from_slice(&enc[1..8]);
			assert_eq!(f[g].as_u64(), u64::from_le_bytes(want));
			assert_eq!(nat::dec_h(&enc).1[..4], h[..4]);
		}
	}
}

struct Compactor {
	circuit: binius_frontend::Circuit,
	input: Vec<Wire>,
	output: Vec<Wire>,
}

fn compactor(skip: Option<Group>) -> Compactor {
	let cx = Cx::new(Config { skip, ..Config::default() });
	let input: Vec<Wire> = (0..340).map(|_| cx.b.add_inout()).collect();
	let output = compact_accepted(&cx, &input);
	for &w in &output {
		cx.b.force_commit(w);
	}
	Compactor { circuit: cx.b.build(), input, output }
}

/// Runs the compaction; `Ok` holds the 512 output values.
fn compact(c: &Compactor, draws: &[u16; 680]) -> Result<Vec<u16>, String> {
	let mut f = c.circuit.new_witness_filler();
	for (p, w) in c.input.iter().enumerate() {
		f[*w] = Word::from_u64(draws[2 * p] as u64 | (draws[2 * p + 1] as u64) << 32);
	}
	c.circuit.populate_wire_witness(&mut f).map_err(|e| e.to_string())?;
	Ok(c.output.iter().flat_map(|&w| [f[w].as_u64() as u16, (f[w].as_u64() >> 32) as u16]).collect())
}

#[test]
fn accepted_draws_are_compacted_in_order() {
	let c = compactor(None);
	let mutant = compactor(Some(Group::HtpCount));
	let mut r = rng(11);
	let (acc, rej) = (|r: &mut dyn FnMut() -> u64| (r() % 61445) as u16, |r: &mut dyn FnMut() -> u64| (61445 + r() % 4091) as u16);
	// Patterns: which of the 680 positions are rejected.
	let mut patterns: Vec<Vec<bool>> = Vec::new();
	for n_rej in [0usize, 1, 2, 127, 128, 129, 167, 168] {
		patterns.push((0..680).map(|i| i < n_rej).collect()); // all at the start
		patterns.push((0..680).map(|i| i >= 680 - n_rej).collect()); // all at the end
		patterns.push((0..680).map(|i| i % 2 == 1 && i / 2 < n_rej).collect()); // alternating
		patterns.push((0..680).map(|i| i >= 511 - n_rej.min(511) && i < 511).collect()); // just before the last output
		for _ in 0..6 {
			let mut p = vec![false; 680];
			let mut left = n_rej;
			while left > 0 {
				let i = (r() % 680) as usize;
				if !p[i] {
					p[i] = true;
					left -= 1;
				}
			}
			patterns.push(p);
		}
	}
	for burst in [1usize, 3, 64, 100, 168] {
		for at in [0usize, 1, 255, 256, 300, 400, 511] {
			patterns.push((0..680).map(|i| i >= at && i < at + burst).collect());
		}
	}
	let mut n = 0;
	for p in &patterns {
		let mut draws = [0u16; 680];
		for i in 0..680 {
			draws[i] = if p[i] { rej(&mut r) } else { acc(&mut r) };
		}
		// Boundary draw values in some accepted and rejected positions.
		for (i, v) in [(0usize, 0u16), (5, 61444), (9, 61445), (13, 65535), (17, 12289)] {
			if p[i] == (v >= 61445) {
				draws[i] = v;
			}
		}
		let want = nat::htp_accepted(&draws).expect("at most 168 rejected");
		assert_eq!(compact(&c, &draws).unwrap(), want.to_vec(), "pattern {n}");
		n += 1;
	}
	println!("compaction patterns checked: {n}");
	// 169 rejected draws: refused, wherever they are; the mutant without the count accepts.
	for at in [0usize, 200, 511] {
		let mut draws = [0u16; 680];
		for i in 0..680 {
			draws[i] = if i >= at && i < at + 169 { rej(&mut r) } else { acc(&mut r) };
		}
		assert!(nat::htp_accepted(&draws).is_none());
		assert!(compact(&c, &draws).is_err());
		assert!(compact(&mutant, &draws).is_ok());
	}
	// All rejected, and 300 rejected (more than the 8-bit count holds): refused.
	assert!(compact(&c, &[65535; 680]).is_err());
	let mut draws = [0u16; 680];
	for (i, d) in draws.iter_mut().enumerate() {
		*d = if i < 300 { 61445 } else { 1 };
	}
	assert!(compact(&c, &draws).is_err());
}

/// Reduction, variable product and squares are integer identities: checked at the bounds and
/// on random lanes.
#[test]
fn lane_arithmetic_at_its_bounds() {
	let mut r = rng(3);
	for in_max in [0u64, 1, 4095, 4096, 12288, 65535, 81918, (1 << 20) + 17, (1 << 32) - 1] {
		let cx = Cx::new(Config::default());
		let b = &cx.b;
		let (x, y) = (b.add_inout(), b.add_inout());
		let red = Lz::input(x, in_max, 5).reduce(b);
		b.force_commit(red.w);
		let small = in_max.clamp(1, 40000);
		let prod = Lz::input(x, small, 0).mul_var(b, Lz::input(y, small, 0));
		b.force_commit(prod.w);
		let sq = square_lanes(b, x, 14);
		b.force_commit(sq);
		let circuit = cx.b.build();
		let mut cases = vec![(0, 0), (in_max, in_max), (in_max, 0), (0, in_max)];
		for _ in 0..200 {
			cases.push((r() % (in_max + 1), r() % (in_max + 1)));
		}
		for (a0, a1) in cases {
			let mut f = circuit.new_witness_filler();
			f[x] = Word::from_u64(a0 | a1 << 32);
			let (b0, b1) = (r() % (small + 1), r() % (small + 1));
			f[y] = Word::from_u64(b0 | b1 << 32);
			circuit.populate_wire_witness(&mut f).unwrap();
			let w = f[red.w].as_u64();
			for (lane, a) in [(0, a0), (1, a1)] {
				let v = (w >> (32 * lane)) & 0xffff_ffff;
				assert_eq!(v, 3 * (a & 4095) + (mask_of(in_max >> 12) - (a >> 12)));
				assert!(v <= red.max);
				// lane = x + 5 before, 3 x + off after.
				assert_eq!(v % Q, (3 * ((a + Q * 400000 - 5) % Q) + red.off[lane]) % Q);
			}
			if a0 <= small && a1 <= small && in_max > 0 {
				let w = f[prod.w].as_u64();
				assert_eq!((w & 0xffff_ffff, w >> 32), (a0 * b0, a1 * b1));
			}
			if a0 < 1 << 14 && a1 < 1 << 14 {
				let w = f[sq].as_u64();
				assert_eq!((w & 0xffff_ffff, w >> 32), (a0 * a0, a1 * a1));
			}
		}
	}
}
