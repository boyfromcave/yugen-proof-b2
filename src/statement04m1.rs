//! The mode-1 (recovery-key) wallet statement of yugen-spec 0.4 (0.4.9, section 11: C1 to C8 as
//! in mode 0, C10 and C11 in place of C9), tree shape T1 or T1b, as one Binius64 circuit (D-1).
//! Written from the specification text. Against `statement1.rs` (0.3.2): the binding set is 48
//! bytes (six words: `nkc`, `rho`, `cm`, leaf, node, `anchor_root`, `reg_root`); the range leaf
//! is `H_reg-leaf(lo || hi)[0..48]`; the registry node is the framed call
//! `SHAKE256(59 67 00 74 || l || 0^11 || left || right)[0..48]` (one Keccak-f, section 3.1); `H_rk`
//! and `H_exit-tag` stay 32 bytes (the tag over `nkc(48) || rk(32)`). C0 and the mode are verifier
//! prechecks; the circuit asserts `auth_mode = 1`.
//!
//! Every assertion belongs to a group of [`G`]; a build with a [`Mask`] leaves the masked groups
//! out (the mutation pass, D-5, and the per-component refusal of the negative vectors).

use binius_frontend::{Circuit, CircuitBuilder, Wire};

use crate::{
	cx::{Config, Cx},
	falcon::enc_group,
	lazy::{Q, lanes},
	native::{N, TREE_DEPTH, id},
	native1::{REG_DEPTH, id as id1},
	native04::{NODE_B, TREE_DEPTH_B},
	sponge::{self, SHAKE_PAD, State, Stream},
	statement04::{OutputWires, PublicWires, SpendWires, W4, W6, framed_n, h_cm},
	statement1::{be_limbs, lt_limbs},
};

/// The constraint groups of the mode-1 circuit, with the constraint label each belongs to.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum G {
	Mode,
	DummyBit,
	PosRange,
	RPosRange,
	DummyValue,
	NfDummy,
	NfReal,
	PathChild,
	Root,
	OutputCm,
	BalanceLow,
	BalanceCarry,
	HWidth,
	HMax,
	RecoveryKey,
	RegLow,
	RegHigh,
	RegRoot,
}

impl G {
	pub const ALL: &'static [G] = &[
		G::Mode,
		G::DummyBit,
		G::PosRange,
		G::RPosRange,
		G::DummyValue,
		G::NfDummy,
		G::NfReal,
		G::PathChild,
		G::Root,
		G::OutputCm,
		G::BalanceLow,
		G::BalanceCarry,
		G::HWidth,
		G::HMax,
		G::RecoveryKey,
		G::RegLow,
		G::RegHigh,
		G::RegRoot,
	];

	/// The constraint family (label without the spend index) of section 11.3; `Mode` is P8.
	pub fn family(self) -> &'static str {
		match self {
			G::Mode => "P8",
			G::DummyBit => "C1",
			G::PosRange | G::RPosRange => "C2",
			G::DummyValue | G::NfDummy => "C3",
			G::NfReal => "C4",
			G::PathChild | G::Root => "C5",
			G::OutputCm => "C6",
			G::BalanceLow | G::BalanceCarry => "C7",
			G::HWidth | G::HMax => "C8",
			G::RecoveryKey => "C10",
			G::RegLow | G::RegHigh | G::RegRoot => "C11",
		}
	}
}

/// The groups a build leaves out.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Mask(pub u32);

impl Mask {
	pub fn of(groups: &[G]) -> Self {
		Mask(groups.iter().fold(0, |m, &g| m | 1 << g as u8))
	}

	/// Every group of a constraint family (`"C11"`, ...).
	pub fn family(f: &str) -> Self {
		Mask::of(&G::ALL.iter().copied().filter(|g| g.family() == f).collect::<Vec<_>>())
	}

	fn on(self, g: G) -> bool {
		self.0 & (1 << g as u8) == 0
	}
}

pub struct Reg {
	pub rk: W4,
	pub lo: W4,
	pub hi: W4,
	pub rpos: Wire,
	/// The sibling at each level 1..=40, six words.
	pub rpath: Vec<W6>,
}

pub struct Statement {
	pub circuit: Circuit,
	pub public: PublicWires,
	/// 256 words of `h`, two coefficients per word.
	pub h: Vec<Wire>,
	pub spends: [SpendWires; 2],
	pub reg: [Reg; 2],
	pub outputs: [OutputWires; 2],
	pub t1b: bool,
}

struct A<'a> {
	b: &'a CircuitBuilder,
	mask: Mask,
}

impl A<'_> {
	fn zero(&self, g: G, w: Wire) {
		if self.mask.on(g) {
			self.b.assert_zero(format!("{g:?}"), w);
		}
	}
	fn eq(&self, g: G, x: Wire, y: Wire) {
		if self.mask.on(g) {
			self.b.assert_eq(format!("{g:?}"), x, y);
		}
	}
	fn eq_cond(&self, g: G, x: Wire, y: Wire, cond: Wire) {
		if self.mask.on(g) {
			self.b.assert_eq_cond(format!("{g:?}"), x, y, cond);
		}
	}
}

fn wn<const K: usize>(b: &CircuitBuilder) -> [Wire; K] {
	std::array::from_fn(|_| b.add_witness())
}

fn ion<const K: usize>(b: &CircuitBuilder) -> [Wire; K] {
	std::array::from_fn(|_| b.add_inout())
}

pub fn build(t1b: bool) -> Statement {
	build_with(t1b, Mask::default())
}

pub fn build_with(t1b: bool, mask: Mask) -> Statement {
	let cx = Cx::new(Config::default());
	let b = &cx.b;
	let a = A { b, mask };
	// Public inputs in the order of section 11.1: the same 44 words as in mode 0.
	let public = PublicWires {
		anchor_root: ion(b),
		nf: [ion(b), ion(b)],
		cm: [ion(b), ion(b)],
		fee: b.add_inout(),
		vb_in: b.add_inout(),
		vb_out: b.add_inout(),
		m: std::array::from_fn(|_| b.add_inout()),
		auth_mode: b.add_inout(),
		reg_root: ion(b),
	};
	let one = cx.c(1);
	let zero = cx.c(0);
	// `m` is not read in mode 1 (section 11.5); the transcript binds it as a public word.
	a.eq(G::Mode, public.auth_mode, one);

	// C8: 14 bits, and h + 4095 does not reach 2^14.
	let h: Vec<Wire> = (0..N / 2).map(|_| b.add_witness()).collect();
	let above14 = cx.c(lanes(0xffff_ffff & !0x3fff));
	for &w in &h {
		a.zero(G::HWidth, b.band(w, above14));
		let hs = b.iadd_32(w, cx.c(lanes((1 << 14) - Q)));
		a.zero(G::HMax, b.band(hs, cx.c(lanes(1 << 14))));
	}
	let mut key_stream = Stream::new();
	key_stream.bytes(&[0x59, 0x67, 0x00, id::SIG, 0x01, 0x09]);
	for g in 0..N / 4 {
		key_stream.piece(b, enc_group(&cx, h[2 * g], h[2 * g + 1]), 7);
	}

	let mut spends = Vec::new();
	let mut regs = Vec::new();
	let mut sig_prefix_state: Option<State> = None;
	for i in 0..2 {
		let sp = SpendWires {
			dummy: b.add_witness(),
			dx: wn(b),
			v: b.add_witness(),
			nk: wn(b),
			rho: wn(b),
			rcm: wn(b),
			pos: b.add_witness(),
			children: if t1b {
				(0..TREE_DEPTH_B).map(|_| std::array::from_fn(|k| if k < 2 { wn(b) } else { [zero; 6] })).collect()
			} else {
				(0..TREE_DEPTH).map(|_| std::array::from_fn(|_| wn(b))).collect()
			},
			salt: wn(b),
			rkh: wn(b),
		};
		let reg = Reg { rk: wn(b), lo: wn(b), hi: wn(b), rpos: b.add_witness(), rpath: (0..REG_DEPTH).map(|_| wn(b)).collect() };

		// C1, C2.
		a.zero(G::DummyBit, b.shr(sp.dummy, 1));
		a.zero(G::PosRange, b.shr(sp.pos, 40));
		a.zero(G::RPosRange, b.shr(reg.rpos, 40));
		let is_dummy = b.shl(sp.dummy, 63);
		let is_real = b.shl(b.bxor(sp.dummy, one), 63);

		// C3.
		a.eq_cond(G::DummyValue, sp.v, zero, is_dummy);
		let nf_dummy: W4 = framed_n(b, id::NF_DUMMY, |s| {
			s.words(b, &sp.dx);
		});

		// C4.
		let nkc: W6 = framed_n(b, id::NKC, |s| {
			s.words(b, &sp.nk);
		});
		let mut ks = key_stream.clone();
		ks.words(b, &sp.salt);
		let lanes_sig = ks.finish(b, SHAKE_PAD);
		let n_prefix = 6 * sponge::RATE_LANES;
		assert_eq!(lanes_sig.len(), 7 * sponge::RATE_LANES);
		let prefix = *sig_prefix_state.get_or_insert_with(|| sponge::absorb(b, None, &lanes_sig[..n_prefix]));
		let sig = sponge::digest(&sponge::absorb(b, Some(prefix), &lanes_sig[n_prefix..]));
		let auth: W4 = framed_n(b, id::AUTH, |s| {
			s.words(b, &sp.rkh).words(b, &sig);
		});
		let cmin = h_cm(&cx, sp.v, &auth, &nkc, &sp.rho, &sp.rcm);
		let nf_real: W4 = framed_n(b, id::NF, |s| {
			s.words(b, &sp.nk).words(b, &sp.rho).words(b, &cmin);
		});
		for k in 0..4 {
			a.eq_cond(G::NfDummy, public.nf[i][k], nf_dummy[k], is_dummy);
			a.eq_cond(G::NfReal, public.nf[i][k], nf_real[k], is_real);
		}

		// C5 under T1 or T1b, as in `statement04`.
		let mut cur: W6 = framed_n(b, id::LEAF, |s| {
			s.words(b, &cmin);
		});
		if t1b {
			for l in 1..=TREE_DEPTH_B {
				let ch = &sp.children[l - 1];
				let bit = b.shl(sp.pos, 64 - l as u32);
				for (slot, sel) in [b.bnot(bit), bit].into_iter().enumerate() {
					for k in 0..6 {
						a.eq_cond(G::PathChild, ch[slot][k], cur[k], sel);
					}
				}
				cur = framed_n(b, NODE_B, |s| {
					s.bytes(&[l as u8]).bytes(&[0u8; 11]);
					s.words(b, &ch[0]).words(b, &ch[1]);
				});
			}
		} else {
			for l in 1..=TREE_DEPTH {
				let ch = &sp.children[l - 1];
				let lo = b.shl(sp.pos, 63 - 2 * (l as u32 - 1));
				let hi = b.shl(sp.pos, 62 - 2 * (l as u32 - 1));
				for (slot, child) in ch.iter().enumerate() {
					let m_lo = if slot & 1 == 1 { lo } else { b.bnot(lo) };
					let m_hi = if slot & 2 == 2 { hi } else { b.bnot(hi) };
					let sel = b.band(m_lo, m_hi);
					for k in 0..6 {
						a.eq_cond(G::PathChild, child[k], cur[k], sel);
					}
				}
				cur = framed_n(b, id::NODE, |s| {
					s.bytes(&[l as u8]).bytes(&[0u8; 11]);
					s.words(b, &ch[0]).words(b, &ch[1]).bytes(&[0u8; 24]).words(b, &ch[2]).words(b, &ch[3]);
				});
			}
		}
		for k in 0..6 {
			a.eq_cond(G::Root, cur[k], public.anchor_root[k], is_real);
		}

		// C10.
		let rkh_of_rk: W4 = framed_n(b, id1::RK, |s| {
			s.words(b, &reg.rk);
		});
		for k in 0..4 {
			a.eq_cond(G::RecoveryKey, sp.rkh[k], rkh_of_rk[k], is_real);
		}

		// C11: lo < t < hi big-endian (SPEC-112), t = H_exit-tag(nkc(48) || rk(32)).
		let tag: W4 = framed_n(b, id1::EXIT_TAG, |s| {
			s.words(b, &nkc).words(b, &reg.rk);
		});
		let (lo_be, tag_be, hi_be) = (be_limbs(b, &reg.lo), be_limbs(b, &tag), be_limbs(b, &reg.hi));
		a.eq_cond(G::RegLow, lt_limbs(b, &lo_be, &tag_be), one, is_real);
		a.eq_cond(G::RegHigh, lt_limbs(b, &tag_be, &hi_be), one, is_real);
		// The 48-byte range leaf and the framed registry node; bit l - 1 of rpos puts the node
		// below on the right (one AND row per word for the swap).
		let mut rcur: W6 = framed_n(b, id1::REG_LEAF, |s| {
			s.words(b, &reg.lo).words(b, &reg.hi);
		});
		for l in 1..=REG_DEPTH {
			let sib = &reg.rpath[l - 1];
			let right = b.sar(b.shl(reg.rpos, 63 - (l as u32 - 1)), 63);
			let swap: W6 = std::array::from_fn(|k| b.band(right, b.bxor(rcur[k], sib[k])));
			let first: W6 = std::array::from_fn(|k| b.bxor(rcur[k], swap[k]));
			let second: W6 = std::array::from_fn(|k| b.bxor(sib[k], swap[k]));
			rcur = framed_n(b, id1::REG_NODE, |s| {
				s.bytes(&[l as u8]).bytes(&[0u8; 11]);
				s.words(b, &first).words(b, &second);
			});
		}
		for k in 0..6 {
			a.eq_cond(G::RegRoot, rcur[k], public.reg_root[k], is_real);
		}
		spends.push(sp);
		regs.push(reg);
	}

	// C6.
	let mut outputs = Vec::new();
	for j in 0..2 {
		let o = OutputWires { w: b.add_witness(), auth: wn(b), nkc: wn(b), rcm: wn(b) };
		let rho: W6 = framed_n(b, id::RHO, |s| {
			s.words(b, &public.nf[0]).bytes(&[j as u8 + 1]);
		});
		let cm = h_cm(&cx, o.w, &o.auth, &o.nkc, &rho, &o.rcm);
		for k in 0..6 {
			a.eq(G::OutputCm, cm[k], public.cm[j][k]);
		}
		outputs.push(o);
	}

	// C7, as in mode 0.
	let carry = |c: Wire| b.shr(c, 63);
	let (l1, lc1) = b.iadd(spends[0].v, spends[1].v);
	let (l2, lc2) = b.iadd(l1, public.vb_in);
	let (r1, rc1) = b.iadd(outputs[0].w, outputs[1].w);
	let (r2, rc2) = b.iadd(r1, public.fee);
	let (r3, rc3) = b.iadd(r2, public.vb_out);
	a.eq(G::BalanceLow, l2, r3);
	let (lc1, lc2, rc1, rc2, rc3) = (carry(lc1), carry(lc2), carry(rc1), carry(rc2), carry(rc3));
	let l_count = b.bxor(b.bxor(lc1, lc2), b.shl(b.band(lc1, lc2), 1));
	let r_maj = b.bxor(b.band(rc1, rc2), b.band(rc3, b.bxor(rc1, rc2)));
	let r_count = b.bxor(b.bxor(b.bxor(rc1, rc2), rc3), b.shl(r_maj, 1));
	a.eq(G::BalanceCarry, l_count, r_count);

	let spends: [SpendWires; 2] = spends.try_into().ok().unwrap();
	let reg: [Reg; 2] = regs.try_into().ok().unwrap();
	let outputs: [OutputWires; 2] = outputs.try_into().ok().unwrap();
	Statement { circuit: cx.b.build(), public, h, spends, reg, outputs, t1b }
}
