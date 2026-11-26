//! Task F-2 for system B: the size of the mode-0 wallet circuit at specification 0.4's lengths,
//! for the two note-tree shapes T1 (4-ary, depth 20, two Keccak-f a node) and T1b (binary, depth
//! 40, one Keccak-f a node). A COUNT, not the circuit: `docs/parameters.md` section 12.6.
//!
//! Method. Everything of the statement outside Falcon and `H_sig` (the hash chain of a spend, the
//! membership path, the outputs, the public digests and their equalities) is built here three
//! times with the gadgets the real circuit uses (`sponge::Stream`, `sponge::absorb`, conditional
//! equalities): once at 0.3.4's lengths and layouts, as `src/statement.rs` has them, and once
//! for each 0.4 shape. The figure for the whole circuit at 0.4 is
//! `statement::build (measured) + part(0.4 shape) - part(0.3.4)`. The parts that do not change
//! (Falcon F1 to F5, hash-to-point, `H_sig`, `H_auth`'s input `sig`, the balance) are in the
//! measured circuit only; `sig` and the public message enter the parts as witness words.
//!
//!   f2count            prints the three parts, the measured circuit and the two 0.4 totals
//!
//! Layouts are those of yugen-spec 0.4 (branch `v0.4`), section 3.1 and the CHANGELOG's table
//! for the circuit teams: 48-byte `anchor_root`, `cm`, `nkc`, `rho`, leaf and node digests;
//! 32-byte `nf`, `auth`, `nk`, `rcm`; `H_cm` 176 bytes in, `PRF_nf` 132, `H_leaf` 52; T1 node
//! `59 67 00 21 l 0^11 c0 c1 0^24 c2 c3` (232 bytes), T1b node `59 67 00 2c l 0^11 a b` (112).
//! Position selectors are derived from the digits of `pos` (the form SPEC-147 allows).

use binius_frontend::{CircuitBuilder, CircuitStat, Wire};
use yugen_proof_b2::{
	native::id,
	sponge::{self, SHA3_PAD, SHAKE_PAD, Stream},
	statement,
};

#[derive(Clone, Copy, PartialEq, Debug)]
enum Shape {
	/// Specification 0.3.4, as built: 32-byte digests, SHA3-256 nodes of four children.
	V034,
	T1,
	T1b,
}

fn framed(b: &CircuitBuilder, id: u8, n: usize, body: impl FnOnce(&mut Stream)) -> Vec<Wire> {
	let mut s = Stream::new();
	s.bytes(&[0x59, 0x67, 0x00, id]);
	body(&mut s);
	sponge::absorb(b, None, &s.finish(b, SHAKE_PAD))[..n].to_vec()
}

fn witness(b: &CircuitBuilder, n: usize) -> Vec<Wire> {
	(0..n).map(|_| b.add_witness()).collect()
}

fn eq_cond(b: &CircuitBuilder, x: &[Wire], y: &[Wire], cond: Wire) {
	assert_eq!(x.len(), y.len());
	for (x, y) in x.iter().zip(y) {
		b.assert_eq_cond("eq", *x, *y, cond);
	}
}

/// The part of the statement that depends on digest lengths and the tree shape. Returns the
/// statistics and the number of Keccak-f permutations in it.
fn part(shape: Shape) -> (CircuitStat, usize) {
	let builder = CircuitBuilder::new();
	let perms = fill(&builder, shape);
	(CircuitStat::collect(&builder.build()), perms)
}

fn fill(b: &CircuitBuilder, shape: Shape) -> usize {
	// Lanes of a 48-byte digest (32-byte in 0.3.4).
	let d = if shape == Shape::V034 { 4 } else { 6 };
	let mut perms = 0;
	let h_cm = |v: Wire, auth: &[Wire], nkc: &[Wire], rho: &[Wire], rcm: &[Wire]| {
		framed(b, id::CM, d, |s| {
			s.bytes(&0u32.to_le_bytes());
			s.piece(b, v, 8).words(b, auth).words(b, nkc).words(b, rho).words(b, rcm);
		})
	};
	let anchor: Vec<Wire> = (0..d).map(|_| b.add_inout()).collect();
	let nf: [Vec<Wire>; 2] = std::array::from_fn(|_| (0..4).map(|_| b.add_inout()).collect());
	let cm: [Vec<Wire>; 2] = std::array::from_fn(|_| (0..d).map(|_| b.add_inout()).collect());
	let one = b.add_constant_64(1);
	for _ in 0..2 {
		let dummy = b.add_witness();
		let (dx, v, nk, rho, rcm, pos) = (witness(b, 4), b.add_witness(), witness(b, 4), witness(b, d), witness(b, 4), b.add_witness());
		let (rkh, sig) = (witness(b, 4), witness(b, 4));
		let is_dummy = b.shl(dummy, 63);
		let is_real = b.shl(b.bxor(dummy, one), 63);
		let nf_dummy = framed(b, id::NF_DUMMY, 4, |s| {
			s.words(b, &dx);
		});
		let nkc = framed(b, id::NKC, d, |s| {
			s.words(b, &nk);
		});
		let auth = framed(b, id::AUTH, 4, |s| {
			s.words(b, &rkh).words(b, &sig);
		});
		let cmin = h_cm(v, &auth, &nkc, &rho, &rcm);
		let nf_real = framed(b, id::NF, 4, |s| {
			s.words(b, &nk).words(b, &rho).words(b, &cmin);
		});
		perms += 1 + 1 + 1 + 2 + 1;
		eq_cond(b, &nf[0], &nf_dummy, is_dummy);
		eq_cond(b, &nf[0], &nf_real, is_real);
		let mut cur = framed(b, id::LEAF, d, |s| {
			s.words(b, &cmin);
		});
		perms += 1;
		match shape {
			Shape::V034 | Shape::T1 => {
				for l in 1..=20u32 {
					let children: [Vec<Wire>; 4] = std::array::from_fn(|_| witness(b, d));
					let lo = b.shl(pos, 63 - 2 * (l - 1));
					let hi = b.shl(pos, 62 - 2 * (l - 1));
					for (slot, child) in children.iter().enumerate() {
						let m_lo = if slot & 1 == 1 { lo } else { b.bnot(lo) };
						let m_hi = if slot & 2 == 2 { hi } else { b.bnot(hi) };
						eq_cond(b, child, &cur, b.band(m_lo, m_hi));
					}
					let mut s = Stream::new();
					if shape == Shape::V034 {
						for child in &children {
							s.words(b, child);
						}
						s.bytes(&[0x59, 0x67, 0x00, id::NODE, l as u8]);
						cur = sponge::absorb(b, None, &s.finish(b, SHA3_PAD))[..d].to_vec();
						perms += 1;
					} else {
						s.bytes(&[0x59, 0x67, 0x00, id::NODE, l as u8]).bytes(&[0; 11]);
						s.words(b, &children[0]).words(b, &children[1]).bytes(&[0; 24]);
						s.words(b, &children[2]).words(b, &children[3]);
						assert_eq!(s.len(), 232);
						cur = sponge::absorb(b, None, &s.finish(b, SHAKE_PAD))[..d].to_vec();
						perms += 2;
					}
				}
			}
			Shape::T1b => {
				for l in 1..=40u32 {
					let sibling = witness(b, d);
					// Bit l-1 of pos, spread over the word: set, the node below is the right
					// child. One AND row a lane swaps the pair: t = (cur ^ sibling) & mask,
					// left = cur ^ t, right = sibling ^ t. No selector is a witness.
					let mask = b.sar(b.shl(pos, 64 - l), 63);
					let (mut a, mut c) = (Vec::new(), Vec::new());
					for k in 0..d {
						let t = b.band(b.bxor(cur[k], sibling[k]), mask);
						a.push(b.bxor(cur[k], t));
						c.push(b.bxor(sibling[k], t));
					}
					let mut s = Stream::new();
					s.bytes(&[0x59, 0x67, 0x00, 0x2c, l as u8]).bytes(&[0; 11]);
					s.words(b, &a).words(b, &c);
					assert_eq!(s.len(), 112);
					cur = sponge::absorb(b, None, &s.finish(b, SHAKE_PAD))[..d].to_vec();
					perms += 1;
				}
			}
		}
		eq_cond(b, &cur, &anchor, is_real);
	}
	for j in 0..2u8 {
		let (w, oauth, onkc, orcm) = (b.add_witness(), witness(b, 4), witness(b, d), witness(b, 4));
		let rho = framed(b, id::RHO, d, |s| {
			s.words(b, &nf[0]).bytes(&[j + 1]);
		});
		let c = h_cm(w, &oauth, &onkc, &rho, &orcm);
		perms += 3;
		for (x, y) in c.iter().zip(&cm[j as usize]) {
			b.assert_eq("cm", *x, *y);
		}
	}
	perms
}

fn main() {
	let pad = |n: usize| n.next_power_of_two();
	let whole = CircuitStat::collect(&statement::build(None).circuit);
	let committed = |s: &CircuitStat| s.n_witness + s.n_internal;
	println!(
		"F2 measured mode-0 circuit (0.3.4): AND {} ZERO {} committed words {} (witness {} + internal {}), inout {}",
		whole.n_and_constraints, whole.n_zero_constraints, committed(&whole), whole.n_witness, whole.n_internal, whole.n_inout
	);
	let (base, base_perms) = part(Shape::V034);
	println!(
		"F2 part at 0.3.4: AND {} ZERO {} committed {} (witness {} + internal {}), inout {}, {} Keccak-f",
		base.n_and_constraints, base.n_zero_constraints, committed(&base), base.n_witness, base.n_internal, base.n_inout, base_perms
	);
	for shape in [Shape::T1, Shape::T1b] {
		let (s, perms) = part(shape);
		println!(
			"F2 part at 0.4 {shape:?}: AND {} ZERO {} committed {} (witness {} + internal {}), inout {}, {} Keccak-f",
			s.n_and_constraints, s.n_zero_constraints, committed(&s), s.n_witness, s.n_internal, s.n_inout, perms
		);
		let and = whole.n_and_constraints + s.n_and_constraints - base.n_and_constraints;
		let zero = whole.n_zero_constraints + s.n_zero_constraints - base.n_zero_constraints;
		let words = committed(&whole) + committed(&s) - committed(&base);
		let inout = whole.n_inout + s.n_inout - base.n_inout;
		let line = |name: &str, n: usize| {
			let p = pad(n);
			format!(
				"{name} {n}: 2^{} ({} to spare, {:.1}% used; over 2^17 by {})",
				p.trailing_zeros(), p - n, 100.0 * n as f64 / p as f64, n as i64 - (1 << 17)
			)
		};
		println!(
			"F2 WHOLE mode-0 circuit at 0.4 {shape:?}: {}; {}; ZERO {zero}; inout {inout}; Keccak-f {}",
			line("AND", and), line("committed words", words), 78 + perms - base_perms
		);
	}
}
