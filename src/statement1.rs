//! The mode-1 (recovery-key) wallet statement of yugen-spec section 11 as its own Binius64
//! circuit: C1 to C8 as in mode 0, C10 and C11 in place of C9. Written from the specification
//! text (0.3.2). C0 and the choice of mode are verifier prechecks (`Public::precheck`).
//!
//! Against the mode-0 circuit (`statement.rs`): the same 36 public words in the same order,
//! `auth_mode` must be 1, `reg_root` is read and `m` is not (section 11.5); the witness has no
//! nonce and no signature, and per spend it adds `rk`, `lo`, `hi`, `rpos` and the 40 siblings
//! `rpath`. The key `h` stays: `sig_i = H_sig(0x01 || enc(h) || salt_i)` is part of the opening.

use binius_frontend::{Circuit, CircuitBuilder, Wire};

use crate::{
	cx::{Config, Cx, Group},
	falcon::enc_group,
	lazy::{Q, lanes},
	native::{N, TREE_DEPTH, id},
	native1::{REG_DEPTH, id as id1},
	sponge::{self, SHA3_PAD, SHAKE_PAD, State, Stream, framed},
	statement::{OutputWires, PublicWires, SpendWires, W4},
};

/// The constraint groups that exist in mode 1 only. The groups shared with mode 0 are
/// `cx::Group` (all but the signature's: `S2Width`, `S2Min`, `S1Width`, `HtpCount`, `Product`,
/// `Norm`); `Group::Mode` is `auth_mode = 1` here.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Group1 {
	/// C2: `rpos_i < 2^40`, real or dummy.
	RPosRange,
	/// C10: `dummy_i = 0` implies `rkh_i = H_rk(rk_i)`.
	RecoveryKey,
	/// C11: `dummy_i = 0` implies `lo_i < t_i` as 256-bit big-endian integers.
	RegLow,
	/// C11: `dummy_i = 0` implies `t_i < hi_i`.
	RegHigh,
	/// C11: `dummy_i = 0` implies `RegRoot(H_reg-leaf(lo_i || hi_i), rpos_i, rpath_i) = reg_root`.
	RegRoot,
}

impl Group1 {
	pub const ALL: &'static [Group1] =
		&[Group1::RPosRange, Group1::RecoveryKey, Group1::RegLow, Group1::RegHigh, Group1::RegRoot];
}

/// The groups of `cx::Group` that the mode-1 circuit has.
pub const SHARED_GROUPS: &[Group] = &[
	Group::Mode,
	Group::DummyBit,
	Group::PosRange,
	Group::DummyValue,
	Group::NfDummy,
	Group::NfReal,
	Group::PathChild,
	Group::Root,
	Group::OutputCm,
	Group::BalanceLow,
	Group::BalanceCarry,
	Group::HWidth,
	Group::HMax,
];

/// The group a mutant build leaves out.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Skip {
	Shared(Group),
	Mode1(Group1),
}

pub struct Spend1Wires {
	/// The values that also exist in mode 0.
	pub base: SpendWires,
	pub rk: W4,
	pub lo: W4,
	pub hi: W4,
	pub rpos: Wire,
	/// The sibling at each level 1..=40.
	pub rpath: Vec<W4>,
}

pub struct Statement1 {
	pub circuit: Circuit,
	pub public: PublicWires,
	/// 256 words of `h`, two coefficients per word.
	pub h: Vec<Wire>,
	pub spends: [Spend1Wires; 2],
	pub outputs: [OutputWires; 2],
}

fn w4(cx: &Cx) -> W4 {
	std::array::from_fn(|_| cx.b.add_witness())
}

fn io4(cx: &Cx) -> W4 {
	std::array::from_fn(|_| cx.b.add_inout())
}

fn h_cm(cx: &Cx, v: Wire, auth: &W4, nkc: &W4, rho: &W4, rcm: &W4) -> W4 {
	let b = &cx.b;
	framed(b, id::CM, |s| {
		s.bytes(&0u32.to_le_bytes()); // ASSET_YEC
		s.piece(b, v, 8).words(b, auth).words(b, nkc).words(b, rho).words(b, rcm);
	})
}

/// The bytes of a word in reverse order: the word that holds bytes 0..8 of a byte string,
/// read as a big-endian integer.
fn byte_swap(b: &CircuitBuilder, w: Wire) -> Wire {
	const M8: u64 = 0x00ff_00ff_00ff_00ff;
	const M16: u64 = 0x0000_ffff_0000_ffff;
	let (m8, m16) = (b.add_constant_64(M8), b.add_constant_64(M16));
	let t1 = b.bxor(b.shl(b.band(w, m8), 8), b.band(b.shr(w, 8), m8));
	let t2 = b.bxor(b.shl(b.band(t1, m16), 16), b.band(b.shr(t1, 16), m16));
	b.bxor(b.shl(t2, 32), b.shr(t2, 32))
}

/// The four limbs of a 32-byte value as a 256-bit big-endian integer, most significant first.
pub fn be_limbs(b: &CircuitBuilder, x: &W4) -> W4 {
	x.map(|w| byte_swap(b, w))
}

/// `x < y` for limbs given most significant first; the verdict is bit 0 of the result and the
/// other bits are zero.
pub fn lt_limbs(b: &CircuitBuilder, x: &W4, y: &W4) -> Wire {
	// From the least significant limb up: lt = lt_k, or eq_k and the verdict below. The two
	// are exclusive, so the OR is an XOR.
	let mut lt = b.add_constant_64(0);
	for k in (0..4).rev() {
		lt = b.bxor(b.icmp_ult(x[k], y[k]), b.band(b.icmp_eq(x[k], y[k]), lt));
	}
	b.shr(lt, 63)
}

/// Builds the statement.
pub fn build(skip: Option<Skip>) -> Statement1 {
	let (shared, own) = match skip {
		None => (None, None),
		Some(Skip::Shared(g)) => (Some(g), None),
		Some(Skip::Mode1(g)) => (None, Some(g)),
	};
	let cx = Cx::new(Config { skip: shared, ..Config::default() });
	let b = &cx.b;
	let on = |g: Group1| own != Some(g);

	// Public inputs, in the order of section 11.1: the same 36 words as in mode 0.
	let public = PublicWires {
		anchor_root: io4(&cx),
		nf: [io4(&cx), io4(&cx)],
		cm: [io4(&cx), io4(&cx)],
		fee: b.add_inout(),
		vb_in: b.add_inout(),
		vb_out: b.add_inout(),
		m: std::array::from_fn(|_| b.add_inout()),
		auth_mode: b.add_inout(),
		reg_root: io4(&cx),
	};
	let one = cx.c(1);
	let zero = cx.c(0);
	// This is the circuit of mode 1. `m` is not read in mode 1 (section 11.5); it is a public
	// word, so the transcript binds it.
	cx.assert_eq(Group::Mode, public.auth_mode, one);

	// C8: 14 bits, and h + 4095 does not reach 2^14. There is no signature in mode 1.
	let h: Vec<Wire> = (0..N / 2).map(|_| b.add_witness()).collect();
	let above14 = cx.c(lanes(0xffff_ffff & !0x3fff));
	for &w in &h {
		cx.assert_zero(Group::HWidth, b.band(w, above14));
		let hs = b.iadd_32(w, cx.c(lanes((1 << 14) - Q)));
		cx.assert_zero(Group::HMax, b.band(hs, cx.c(lanes(1 << 14))));
	}

	// H_sig(0x01 || enc(h) || salt): the first six blocks do not depend on the spend.
	let mut key_stream = Stream::new();
	key_stream.bytes(&[0x59, 0x67, 0x00, id::SIG, 0x01, 0x09]);
	for g in 0..N / 4 {
		key_stream.piece(b, enc_group(&cx, h[2 * g], h[2 * g + 1]), 7);
	}
	let mut spends = Vec::new();
	let mut sig_prefix_state: Option<State> = None;
	for i in 0..2 {
		let sp = SpendWires {
			dummy: b.add_witness(),
			dx: w4(&cx),
			v: b.add_witness(),
			nk: w4(&cx),
			rho: w4(&cx),
			rcm: w4(&cx),
			pos: b.add_witness(),
			children: (0..TREE_DEPTH).map(|_| std::array::from_fn(|_| w4(&cx))).collect(),
			salt: w4(&cx),
			rkh: w4(&cx),
		};
		let rk = w4(&cx);
		let lo = w4(&cx);
		let hi = w4(&cx);
		let rpos = b.add_witness();
		let rpath: Vec<W4> = (0..REG_DEPTH).map(|_| w4(&cx)).collect();

		// C1, C2.
		cx.assert_zero(Group::DummyBit, b.shr(sp.dummy, 1));
		cx.assert_zero(Group::PosRange, b.shr(sp.pos, 40));
		if on(Group1::RPosRange) {
			b.assert_zero("RPosRange", b.shr(rpos, 40));
		}
		let is_dummy = b.shl(sp.dummy, 63);
		let is_real = b.shl(b.bxor(sp.dummy, one), 63);

		// C3: value and nullifier of a dummy spend.
		cx.assert_eq_cond(Group::DummyValue, sp.v, zero, is_dummy);
		let nf_dummy = framed(b, id::NF_DUMMY, |s| {
			s.words(b, &sp.dx);
		});

		// C4: opening and nullifier of a real spend.
		let nkc = framed(b, id::NKC, |s| {
			s.words(b, &sp.nk);
		});
		let mut ks = key_stream.clone();
		ks.words(b, &sp.salt);
		let lanes_sig = ks.finish(b, SHAKE_PAD);
		let n_prefix = 6 * sponge::RATE_LANES;
		assert_eq!(lanes_sig.len(), 7 * sponge::RATE_LANES);
		let prefix = *sig_prefix_state.get_or_insert_with(|| sponge::absorb(b, None, &lanes_sig[..n_prefix]));
		let sig = sponge::digest(&sponge::absorb(b, Some(prefix), &lanes_sig[n_prefix..]));
		let auth = framed(b, id::AUTH, |s| {
			s.words(b, &sp.rkh).words(b, &sig);
		});
		let cmin = h_cm(&cx, sp.v, &auth, &nkc, &sp.rho, &sp.rcm);
		let nf_real = framed(b, id::NF, |s| {
			s.words(b, &sp.nk).words(b, &sp.rho).words(b, &cmin);
		});
		for k in 0..4 {
			cx.assert_eq_cond(Group::NfDummy, public.nf[i][k], nf_dummy[k], is_dummy);
			cx.assert_eq_cond(Group::NfReal, public.nf[i][k], nf_real[k], is_real);
		}

		// C5: membership.
		let mut cur = framed(b, id::LEAF, |s| {
			s.words(b, &cmin);
		});
		for l in 1..=TREE_DEPTH {
			let ch = &sp.children[l - 1];
			// Digit g_l of pos selects the slot: both digit bits are moved to bit 63.
			let lo_bit = b.shl(sp.pos, 63 - 2 * (l as u32 - 1));
			let hi_bit = b.shl(sp.pos, 62 - 2 * (l as u32 - 1));
			for (slot, child) in ch.iter().enumerate() {
				let m_lo = if slot & 1 == 1 { lo_bit } else { b.bnot(lo_bit) };
				let m_hi = if slot & 2 == 2 { hi_bit } else { b.bnot(hi_bit) };
				let sel = b.band(m_lo, m_hi);
				for k in 0..4 {
					cx.assert_eq_cond(Group::PathChild, child[k], cur[k], sel);
				}
			}
			let mut s = Stream::new();
			for child in ch {
				s.words(b, child);
			}
			s.bytes(&[0x59, 0x67, 0x00, id::NODE, l as u8]);
			cur = sponge::digest(&sponge::absorb(b, None, &s.finish(b, SHA3_PAD)));
		}
		for k in 0..4 {
			cx.assert_eq_cond(Group::Root, cur[k], public.anchor_root[k], is_real);
		}

		// C10: the recovery key.
		let rkh_of_rk = framed(b, id1::RK, |s| {
			s.words(b, &rk);
		});
		if on(Group1::RecoveryKey) {
			for k in 0..4 {
				b.assert_eq_cond("RecoveryKey", sp.rkh[k], rkh_of_rk[k], is_real);
			}
		}

		// C11: lo < t < hi as 256-bit big-endian integers, t = H_exit-tag(nkc || rk).
		let tag = framed(b, id1::EXIT_TAG, |s| {
			s.words(b, &nkc).words(b, &rk);
		});
		let (lo_be, tag_be, hi_be) = (be_limbs(b, &lo), be_limbs(b, &tag), be_limbs(b, &hi));
		if on(Group1::RegLow) {
			b.assert_eq_cond("RegLow", lt_limbs(b, &lo_be, &tag_be), one, is_real);
		}
		if on(Group1::RegHigh) {
			b.assert_eq_cond("RegHigh", lt_limbs(b, &tag_be, &hi_be), one, is_real);
		}

		// C11: the range leaf is in the registry tree. Bit l - 1 of rpos puts the node below on
		// the right; both orders are one AND row per word, with no data-dependent control flow.
		let mut rcur = framed(b, id1::REG_LEAF, |s| {
			s.words(b, &lo).words(b, &hi);
		});
		for l in 1..=REG_DEPTH {
			let sib = &rpath[l - 1];
			let right = b.sar(b.shl(rpos, 63 - (l as u32 - 1)), 63);
			let mut s = Stream::new();
			let swap: W4 = std::array::from_fn(|k| b.band(right, b.bxor(rcur[k], sib[k])));
			let first: W4 = std::array::from_fn(|k| b.bxor(rcur[k], swap[k]));
			let second: W4 = std::array::from_fn(|k| b.bxor(sib[k], swap[k]));
			s.words(b, &first).words(b, &second);
			s.bytes(&[0x59, 0x67, 0x00, id1::REG_NODE, l as u8]);
			rcur = sponge::digest(&sponge::absorb(b, None, &s.finish(b, SHA3_PAD)));
		}
		if on(Group1::RegRoot) {
			for k in 0..4 {
				b.assert_eq_cond("RegRoot", rcur[k], public.reg_root[k], is_real);
			}
		}
		spends.push(Spend1Wires { base: sp, rk, lo, hi, rpos, rpath });
	}

	// C6: outputs.
	let mut outputs = Vec::new();
	for j in 0..2 {
		let o = OutputWires { w: b.add_witness(), auth: w4(&cx), nkc: w4(&cx), rcm: w4(&cx) };
		let rho = framed(b, id::RHO, |s| {
			s.words(b, &public.nf[0]).bytes(&[j as u8 + 1]);
		});
		let cm = h_cm(&cx, o.w, &o.auth, &o.nkc, &rho, &o.rcm);
		for k in 0..4 {
			cx.assert_eq(Group::OutputCm, cm[k], public.cm[j][k]);
		}
		outputs.push(o);
	}

	// C7, exactly as in mode 0: low 64 bits and the count of carries out of bit 63.
	let carry = |c: Wire| b.shr(c, 63);
	let (l1, lc1) = b.iadd(spends[0].base.v, spends[1].base.v);
	let (l2, lc2) = b.iadd(l1, public.vb_in);
	let (r1, rc1) = b.iadd(outputs[0].w, outputs[1].w);
	let (r2, rc2) = b.iadd(r1, public.fee);
	let (r3, rc3) = b.iadd(r2, public.vb_out);
	cx.assert_eq(Group::BalanceLow, l2, r3);
	let (lc1, lc2, rc1, rc2, rc3) = (carry(lc1), carry(lc2), carry(rc1), carry(rc2), carry(rc3));
	let l_count = b.bxor(b.bxor(lc1, lc2), b.shl(b.band(lc1, lc2), 1));
	let r_maj = b.bxor(b.band(rc1, rc2), b.band(rc3, b.bxor(rc1, rc2)));
	let r_count = b.bxor(b.bxor(b.bxor(rc1, rc2), rc3), b.shl(r_maj, 1));
	cx.assert_eq(Group::BalanceCarry, l_count, r_count);

	let spends: [Spend1Wires; 2] = spends.try_into().ok().unwrap();
	let outputs: [OutputWires; 2] = outputs.try_into().ok().unwrap();
	Statement1 { circuit: cx.b.build(), public, h, spends, outputs }
}
