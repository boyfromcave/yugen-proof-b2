//! The mode-0 wallet statement of yugen-spec section 11 (C1 to C11 for `auth_mode = 0`) as one
//! Binius64 circuit. C0 and the choice of mode are verifier prechecks (`Public::precheck`).

use binius_frontend::{Circuit, Wire};

use crate::{
	cx::{Config, Cx, Group},
	falcon::{FalconWires, falcon},
	native::{TREE_DEPTH, id},
	sponge::{self, SHA3_PAD, SHAKE_PAD, State, Stream, framed},
};

pub type W4 = [Wire; 4];

pub struct SpendWires {
	pub dummy: Wire,
	pub dx: W4,
	pub v: Wire,
	pub nk: W4,
	pub rho: W4,
	pub rcm: W4,
	pub pos: Wire,
	/// The four children of the node at each level 1..=20. The slot selected by `pos` is
	/// constrained to the node below; the other three are the path.
	pub children: Vec<[W4; 4]>,
	pub salt: W4,
	pub rkh: W4,
}

pub struct OutputWires {
	pub w: Wire,
	pub auth: W4,
	pub nkc: W4,
	pub rcm: W4,
}

/// Number of public (inout) words and their order.
pub const N_PUBLIC: usize = 36;

pub struct PublicWires {
	pub anchor_root: W4,
	pub nf: [W4; 2],
	pub cm: [W4; 2],
	pub fee: Wire,
	pub vb_in: Wire,
	pub vb_out: Wire,
	pub m: [Wire; 8],
	pub auth_mode: Wire,
	pub reg_root: W4,
}

pub struct Statement {
	pub circuit: Circuit,
	pub public: PublicWires,
	pub falcon: FalconWires,
	pub spends: [SpendWires; 2],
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

/// Builds the statement.
pub fn build(skip: Option<Group>) -> Statement {
	build_with(Config { skip, ..Config::default() })
}

/// Builds the statement or a variant of it (mutation tests only).
pub fn build_with(cfg: Config) -> Statement {
	let cx = Cx::new(cfg);
	let b = &cx.b;

	// Public inputs, in the order of section 11.1.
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
	// This is the circuit of mode 0. `reg_root` is not read in mode 0 (section 11.5); it is a
	// public word, so the transcript binds it.
	cx.assert_zero(Group::Mode, public.auth_mode);

	// C8, C9.
	let fal = falcon(&cx, &public.m);

	// H_sig(0x01 || enc(h) || salt): the first six blocks do not depend on the spend.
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
		// C1, C2.
		cx.assert_zero(Group::DummyBit, b.shr(sp.dummy, 1));
		cx.assert_zero(Group::PosRange, b.shr(sp.pos, 40));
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
		let lanes = ks.finish(b, SHAKE_PAD);
		let n_prefix = 6 * sponge::RATE_LANES;
		assert_eq!(lanes.len(), 7 * sponge::RATE_LANES);
		let prefix = *sig_prefix_state.get_or_insert_with(|| sponge::absorb(b, None, &lanes[..n_prefix]));
		let sig = sponge::digest(&sponge::absorb(b, Some(prefix), &lanes[n_prefix..]));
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
			let lo = b.shl(sp.pos, 63 - 2 * (l as u32 - 1));
			let hi = b.shl(sp.pos, 62 - 2 * (l as u32 - 1));
			for (slot, child) in ch.iter().enumerate() {
				let m_lo = if slot & 1 == 1 { lo } else { b.bnot(lo) };
				let m_hi = if slot & 2 == 2 { hi } else { b.bnot(hi) };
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
		spends.push(sp);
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

	// C7: v_1 + v_2 + vb_in = w_1 + w_2 + fee + vb_out over the integers. Each side is a sum of
	// 64-bit words; the low 64 bits and the number of carries out of bit 63 (0 to 3, two bits)
	// are compared, which together are the 66-bit sums.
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
	Statement { circuit: cx.b.build(), public, falcon: fal, spends, outputs }
}
