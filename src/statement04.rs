//! The mode-0 wallet statement of yugen-spec 0.4.5, section 11 (C1 to C9 for `auth_mode = 0`),
//! tree shape T1, as one Binius64 circuit. Against `statement.rs` (0.3.2): every value of the
//! binding set (`nkc`, `cm`, `rho`, leaf, node, `anchor_root`, `reg_root`) is 48 bytes, six
//! words, compared in all six (SPEC-133, SPEC-146); the T1 node is the framed SHAKE256 call over
//! `l || 0^11 || c0 || c1 || 0^24 || c2 || c3` (232 input bytes, two Keccak-f a level,
//! SPEC-134); the position selectors are derived from the digits of `pos` (SPEC-147's derived
//! form, `pos` range-checked by C2). SPEC-135, SPEC-139 and SPEC-140 change P7's and P4's values
//! and the verifier's prechecks, never a constraint. C0 and the mode are verifier prechecks.

use binius_frontend::{Circuit, Wire};

use crate::{
	cx::{Config, Cx, Group},
	falcon::{FalconWires, falcon},
	native::{TREE_DEPTH, id},
	sponge::{self, SHAKE_PAD, State, Stream},
};

pub type W4 = [Wire; 4];
pub type W6 = [Wire; 6];

pub struct SpendWires {
	pub dummy: Wire,
	pub dx: W4,
	pub v: Wire,
	pub nk: W4,
	pub rho: W6,
	pub rcm: W4,
	pub pos: Wire,
	pub children: Vec<[W6; 4]>,
	pub salt: W4,
	pub rkh: W4,
}

pub struct OutputWires {
	pub w: Wire,
	pub auth: W4,
	pub nkc: W6,
	pub rcm: W4,
}

/// Public words: P1 6, P2 4 + 4, P3 6 + 6, P4 to P6 3, P7 8, P8 1, P9 6.
pub const N_PUBLIC: usize = 44;

pub struct PublicWires {
	pub anchor_root: W6,
	pub nf: [W4; 2],
	pub cm: [W6; 2],
	pub fee: Wire,
	pub vb_in: Wire,
	pub vb_out: Wire,
	pub m: [Wire; 8],
	pub auth_mode: Wire,
	pub reg_root: W6,
}

pub struct Statement {
	pub circuit: Circuit,
	pub public: PublicWires,
	pub falcon: FalconWires,
	pub spends: [SpendWires; 2],
	pub outputs: [OutputWires; 2],
	/// The note-tree shape (`TREE_HASH`, SPEC-134): false T1, true T1b. Under T1b a spend's
	/// `children` has 40 levels of which slots 0 and 1 are witness words (2 and 3 constant zero).
	pub t1b: bool,
}

fn wn<const K: usize>(cx: &Cx) -> [Wire; K] {
	std::array::from_fn(|_| cx.b.add_witness())
}

fn ion<const K: usize>(cx: &Cx) -> [Wire; K] {
	std::array::from_fn(|_| cx.b.add_inout())
}

fn digest_n<const K: usize>(st: &State) -> [Wire; K] {
	std::array::from_fn(|i| st[i])
}

/// `SHAKE256(Yg 00 id body)[0..8K]`, `K` 4 or 6 (one squeeze: 48 < 136).
pub fn framed_n<const K: usize>(b: &binius_frontend::CircuitBuilder, idb: u8, body: impl FnOnce(&mut Stream)) -> [Wire; K] {
	let mut s = Stream::new();
	s.bytes(&[0x59, 0x67, 0x00, idb]);
	body(&mut s);
	digest_n(&sponge::absorb(b, None, &s.finish(b, SHAKE_PAD)))
}

pub fn h_cm(cx: &Cx, v: Wire, auth: &W4, nkc: &W6, rho: &W6, rcm: &W4) -> W6 {
	let b = &cx.b;
	framed_n(b, id::CM, |s| {
		s.bytes(&0u32.to_le_bytes()); // ASSET_YEC
		s.piece(b, v, 8).words(b, auth).words(b, nkc).words(b, rho).words(b, rcm);
	})
}

pub fn build(skip: Option<Group>) -> Statement {
	build_with(Config { skip, ..Config::default() })
}

pub fn build_with(cfg: Config) -> Statement {
	build_tree(cfg, false)
}

/// The mode-0 statement under T1 (`t1b` false) or T1b (true; task F-2, SPEC-134).
pub fn build_tree(cfg: Config, t1b: bool) -> Statement {
	let cx = Cx::new(cfg);
	let b = &cx.b;
	let public = PublicWires {
		anchor_root: ion(&cx),
		nf: [ion(&cx), ion(&cx)],
		cm: [ion(&cx), ion(&cx)],
		fee: b.add_inout(),
		vb_in: b.add_inout(),
		vb_out: b.add_inout(),
		m: std::array::from_fn(|_| b.add_inout()),
		auth_mode: b.add_inout(),
		reg_root: ion(&cx),
	};
	cx.assert_zero(Group::Mode, public.auth_mode);

	// C8, C9.
	let fal = falcon(&cx, &public.m);

	let mut key_stream = Stream::new();
	key_stream.bytes(&[0x59, 0x67, 0x00, id::SIG, 0x01, 0x09]);
	for &g in &fal.enc_groups {
		key_stream.piece(b, g, 7);
	}
	let one = cx.c(1);
	let zero = cx.c(0);
	let mut spends = Vec::new();
	let mut sig_prefix_state: Option<State> = None;
	for i in 0..2 {
		let sp = SpendWires {
			dummy: b.add_witness(),
			dx: wn(&cx),
			v: b.add_witness(),
			nk: wn(&cx),
			rho: wn(&cx),
			rcm: wn(&cx),
			pos: b.add_witness(),
			children: if t1b {
				(0..crate::native04::TREE_DEPTH_B).map(|_| std::array::from_fn(|k| if k < 2 { wn(&cx) } else { [zero; 6] })).collect()
			} else {
				(0..TREE_DEPTH).map(|_| std::array::from_fn(|_| wn(&cx))).collect()
			},
			salt: wn(&cx),
			rkh: wn(&cx),
		};
		// C1, C2.
		cx.assert_zero(Group::DummyBit, b.shr(sp.dummy, 1));
		cx.assert_zero(Group::PosRange, b.shr(sp.pos, 40));
		let is_dummy = b.shl(sp.dummy, 63);
		let is_real = b.shl(b.bxor(sp.dummy, one), 63);

		// C3.
		cx.assert_eq_cond(Group::DummyValue, sp.v, zero, is_dummy);
		let nf_dummy: W4 = framed_n(b, id::NF_DUMMY, |s| {
			s.words(b, &sp.dx);
		});

		// C4.
		let nkc: W6 = framed_n(b, id::NKC, |s| {
			s.words(b, &sp.nk);
		});
		let mut ks = key_stream.clone();
		ks.words(b, &sp.salt);
		let lanes = ks.finish(b, SHAKE_PAD);
		let n_prefix = 6 * sponge::RATE_LANES;
		assert_eq!(lanes.len(), 7 * sponge::RATE_LANES);
		let prefix = *sig_prefix_state.get_or_insert_with(|| sponge::absorb(b, None, &lanes[..n_prefix]));
		let sig = sponge::digest(&sponge::absorb(b, Some(prefix), &lanes[n_prefix..]));
		let auth: W4 = framed_n(b, id::AUTH, |s| {
			s.words(b, &sp.rkh).words(b, &sig);
		});
		let cmin = h_cm(&cx, sp.v, &auth, &nkc, &sp.rho, &sp.rcm);
		let nf_real: W4 = framed_n(b, id::NF, |s| {
			s.words(b, &sp.nk).words(b, &sp.rho).words(b, &cmin);
		});
		for k in 0..4 {
			cx.assert_eq_cond(Group::NfDummy, public.nf[i][k], nf_dummy[k], is_dummy);
			cx.assert_eq_cond(Group::NfReal, public.nf[i][k], nf_real[k], is_real);
		}

		// C5 under T1 or T1b.
		let mut cur: W6 = framed_n(b, id::LEAF, |s| {
			s.words(b, &cmin);
		});
		if t1b {
			for l in 1..=crate::native04::TREE_DEPTH_B {
				let ch = &sp.children[l - 1];
				// Bit l - 1 of pos as the MSB-boolean selector (derived form, SPEC-147).
				let bit = b.shl(sp.pos, 64 - l as u32);
				for (slot, sel) in [b.bnot(bit), bit].into_iter().enumerate() {
					for k in 0..6 {
						cx.assert_eq_cond(Group::PathChild, ch[slot][k], cur[k], sel);
					}
				}
				cur = framed_n(b, crate::native04::NODE_B, |s| {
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
						cx.assert_eq_cond(Group::PathChild, child[k], cur[k], sel);
					}
				}
				cur = framed_n(b, id::NODE, |s| {
					s.bytes(&[l as u8]).bytes(&[0u8; 11]);
					s.words(b, &ch[0]).words(b, &ch[1]).bytes(&[0u8; 24]).words(b, &ch[2]).words(b, &ch[3]);
				});
			}
		}
		for k in 0..6 {
			cx.assert_eq_cond(Group::Root, cur[k], public.anchor_root[k], is_real);
		}
		spends.push(sp);
	}

	// C6.
	let mut outputs = Vec::new();
	for j in 0..2 {
		let o = OutputWires { w: b.add_witness(), auth: wn(&cx), nkc: wn(&cx), rcm: wn(&cx) };
		let rho: W6 = framed_n(b, id::RHO, |s| {
			s.words(b, &public.nf[0]).bytes(&[j as u8 + 1]);
		});
		let cm = h_cm(&cx, o.w, &o.auth, &o.nkc, &rho, &o.rcm);
		for k in 0..6 {
			cx.assert_eq(Group::OutputCm, cm[k], public.cm[j][k]);
		}
		outputs.push(o);
	}

	// C7, as in statement.rs.
	let carry = |c: Wire| b.shr(c, 63);
	let (l1, lc1) = b.iadd(spends[0].v, spends[1].v);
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

	let spends: [SpendWires; 2] = spends.try_into().ok().unwrap();
	let outputs: [OutputWires; 2] = outputs.try_into().ok().unwrap();
	Statement { circuit: cx.b.build(), public, falcon: fal, spends, outputs, t1b }
}
