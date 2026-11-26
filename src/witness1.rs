//! Witness of the mode-1 statement: decoding from the specification's vector format, the
//! witness words, filling the circuit, and a native evaluation of the mode-1 constraints in the
//! order of section 11.6 (the second definition the circuit is tested against).
//!
//! The mode-1 witness has no nonce and no `s2` (section 11.2): the decoder does not read
//! `sig_nonce` or `sig_s2_le16`, so a vector whose signature has no encoding is still a mode-1
//! witness. `rpos` is a 64-bit word like `pos`; its range is a constraint.

use binius_core::{constraint_system::ValueVec, word::Word};
use binius_frontend::Wire;
use serde_json::Value;

use crate::{
	native::{self as nat, H32, N, Q, TREE_DEPTH, id},
	native1::{self as nat1, REG_DEPTH},
	statement::W4,
	statement1::Statement1,
	witness::{NoEncoding, Output, Public, RawOutput, RawSpend, Refused, Spend, dec_u64, hex_n},
};

#[derive(Clone, Debug)]
pub struct Spend1 {
	pub base: Spend,
	pub rk: H32,
	pub lo: H32,
	pub hi: H32,
	pub rpos: u64,
	pub rpath: [H32; REG_DEPTH],
}

#[derive(Clone, Debug)]
pub struct Witness1 {
	pub h: [u16; N],
	pub spends: [Spend1; 2],
	pub outputs: [Output; 2],
}

impl Witness1 {
	pub fn from_json(w: &Value) -> Result<Self, NoEncoding> {
		let pk: [u8; 897] = hex_n(&w["pk"], "pk")?;
		let (header, h) = nat::dec_h(&pk);
		if header != 0x09 {
			return Err(NoEncoding("pk: header is not 0x09".into()));
		}
		let spend = |s: &Value, n: &str| -> Result<Spend1, NoEncoding> {
			let path_bytes: [u8; 60 * 32] = hex_n(&s["path"], "path")?;
			let mut path = [[[0u8; 32]; 3]; TREE_DEPTH];
			for l in 0..TREE_DEPTH {
				for k in 0..3 {
					path[l][k].copy_from_slice(&path_bytes[32 * (3 * l + k)..][..32]);
				}
			}
			let rpath_bytes: [u8; REG_DEPTH * 32] = hex_n(&s["reg_path"], "reg_path")?;
			let mut rpath = [[0u8; 32]; REG_DEPTH];
			for l in 0..REG_DEPTH {
				rpath[l].copy_from_slice(&rpath_bytes[32 * l..][..32]);
			}
			Ok(Spend1 {
				base: Spend {
					dummy: dec_u64(&s["is_dummy"], &format!("{n}.is_dummy"))?,
					dx: hex_n(&s["dx"], "dx")?,
					v: dec_u64(&s["v"], &format!("{n}.v"))?,
					nk: hex_n(&s["nk_d"], "nk_d")?,
					rho: hex_n(&s["rho"], "rho")?,
					rcm: hex_n(&s["rcm"], "rcm")?,
					pos: dec_u64(&s["pos"], &format!("{n}.pos"))?,
					path,
					salt: hex_n(&s["salt"], "salt")?,
					rkh: hex_n(&s["rkh"], "rkh")?,
				},
				rk: hex_n(&s["rk"], "rk")?,
				lo: hex_n(&s["reg_lo"], "reg_lo")?,
				hi: hex_n(&s["reg_hi"], "reg_hi")?,
				rpos: dec_u64(&s["reg_pos"], &format!("{n}.reg_pos"))?,
				rpath,
			})
		};
		let output = |o: &Value, n: &str| -> Result<Output, NoEncoding> {
			Ok(Output {
				w: dec_u64(&o["v"], &format!("{n}.v"))?,
				auth: hex_n(&o["auth"], "auth")?,
				nkc: hex_n(&o["nkc"], "nkc")?,
				rcm: hex_n(&o["rcm"], "rcm")?,
			})
		};
		Ok(Witness1 {
			h,
			spends: [spend(&w["spend_1"], "spend_1")?, spend(&w["spend_2"], "spend_2")?],
			outputs: [output(&w["output_1"], "output_1")?, output(&w["output_2"], "output_2")?],
		})
	}
}

/// What the witness of one spend defines (C4, C5, C10, C11), natively.
#[derive(Clone, Debug)]
pub struct Derived {
	pub nkc: H32,
	pub cmin: H32,
	pub nf_real: H32,
	pub nf_dummy: H32,
	pub root: H32,
	pub rkh_of_rk: H32,
	pub tag: H32,
	pub reg_root: H32,
}

impl Witness1 {
	pub fn derive(&self, i: usize) -> Derived {
		let s = &self.spends[i];
		let b = &s.base;
		let nkc = nat::framed(id::NKC, &b.nk);
		let sig = nat::sig_d(&self.h, &b.salt);
		let auth = nat::framed(id::AUTH, &[b.rkh, sig].concat());
		let cmin = nat::cm(b.v, &auth, &nkc, &b.rho, &b.rcm);
		let (_, root) = nat::tree_children(&nat::framed(id::LEAF, &cmin), b.pos, &b.path);
		Derived {
			nkc,
			cmin,
			nf_real: nat::framed(id::NF, &[b.nk, b.rho, cmin].concat()),
			nf_dummy: nat::framed(id::NF_DUMMY, &b.dx),
			root,
			rkh_of_rk: nat1::rkh(&s.rk),
			tag: nat1::exit_tag(&nkc, &s.rk),
			reg_root: nat1::reg_root(&nat1::reg_leaf(&s.lo, &s.hi), s.rpos, &s.rpath),
		}
	}

	/// Output commitment `j` (0 or 1) under `nf_1`.
	pub fn output_cm(&self, nf_1: &H32, j: usize) -> H32 {
		let o = &self.outputs[j];
		let mut body = nf_1.to_vec();
		body.push(j as u8 + 1);
		nat::cm(o.w, &o.auth, &o.nkc, &nat::framed(id::RHO, &body), &o.rcm)
	}

	/// The public inputs this witness opens: nullifiers, commitments, and the two roots as the
	/// first real spend gives them (the other fields are copied). Tests use it to build
	/// instances that no vector has.
	pub fn public_for(&self, like: &Public) -> Public {
		let d = [self.derive(0), self.derive(1)];
		let real = (0..2).find(|&i| self.spends[i].base.dummy == 0);
		let nf = [0, 1].map(|i| if self.spends[i].base.dummy == 0 { d[i].nf_real } else { d[i].nf_dummy });
		Public {
			anchor_root: real.map_or(like.anchor_root, |i| d[i].root),
			nf,
			cm: [self.output_cm(&nf[0], 0), self.output_cm(&nf[0], 1)],
			reg_root: real.map_or(like.reg_root, |i| d[i].reg_root),
			..like.clone()
		}
	}

	/// The mode-1 statement evaluated natively in the order of section 11.6 (after the
	/// prechecks): `Err` carries the label of the first violated constraint.
	pub fn check(&self, p: &Public) -> Result<(), String> {
		let bad = |l: &str| Err(l.to_string());
		if self.spends.iter().any(|s| s.base.dummy > 1) || p.auth_mode != 1 {
			return bad("C1");
		}
		if self.spends.iter().any(|s| s.base.pos >> 40 != 0 || s.rpos >> 40 != 0) {
			return bad("C2");
		}
		let d = [self.derive(0), self.derive(1)];
		for i in 0..2 {
			let b = &self.spends[i].base;
			if b.dummy == 1 {
				if b.v != 0 || p.nf[i] != d[i].nf_dummy {
					return Err(format!("C3.{}", i + 1));
				}
			} else {
				if p.nf[i] != d[i].nf_real {
					return Err(format!("C4.{}", i + 1));
				}
				if d[i].root != p.anchor_root {
					return Err(format!("C5.{}", i + 1));
				}
			}
		}
		for j in 0..2 {
			if self.output_cm(&p.nf[0], j) != p.cm[j] {
				return Err(format!("C6.{}", j + 1));
			}
		}
		let left = self.spends[0].base.v as u128 + self.spends[1].base.v as u128 + p.vb_in as u128;
		let right = self.outputs[0].w as u128 + self.outputs[1].w as u128 + p.fee as u128 + p.vb_out as u128;
		if left != right {
			return bad("C7");
		}
		if self.h.iter().any(|&x| x as u64 >= Q) {
			return bad("C8");
		}
		for i in 0..2 {
			let s = &self.spends[i];
			if s.base.dummy == 1 {
				continue;
			}
			if s.base.rkh != d[i].rkh_of_rk {
				return Err(format!("C10.{}", i + 1));
			}
			if !(nat1::lt_be(&s.lo, &d[i].tag) && nat1::lt_be(&d[i].tag, &s.hi)) || d[i].reg_root != p.reg_root {
				return Err(format!("C11.{}", i + 1));
			}
		}
		Ok(())
	}
}

/// The witness words exactly as the circuit takes them. Tests change single words here.
#[derive(Clone, Debug)]
pub struct Raw1 {
	pub h: Vec<u64>,
	pub spends: [RawSpend1; 2],
	pub outputs: [RawOutput; 2],
}

#[derive(Clone, Debug)]
pub struct RawSpend1 {
	pub base: RawSpend,
	pub rk: [u64; 4],
	pub lo: [u64; 4],
	pub hi: [u64; 4],
	pub rpos: u64,
	pub rpath: Vec<[u64; 4]>,
}

fn w4(x: &H32) -> [u64; 4] {
	nat::words(x).try_into().unwrap()
}

impl Witness1 {
	/// The natural witness words, with the tree nodes from the path.
	pub fn raw(&self) -> Raw1 {
		let spends = [0, 1].map(|i| {
			let s = &self.spends[i];
			let b = &s.base;
			let d = self.derive(i);
			let (children, _) = nat::tree_children(&nat::framed(id::LEAF, &d.cmin), b.pos, &b.path);
			RawSpend1 {
				base: RawSpend {
					dummy: b.dummy,
					dx: w4(&b.dx),
					v: b.v,
					nk: w4(&b.nk),
					rho: w4(&b.rho),
					rcm: w4(&b.rcm),
					pos: b.pos,
					children: children.iter().map(|ch| [0, 1, 2, 3].map(|k| w4(&ch[k]))).collect(),
					salt: w4(&b.salt),
					rkh: w4(&b.rkh),
				},
				rk: w4(&s.rk),
				lo: w4(&s.lo),
				hi: w4(&s.hi),
				rpos: s.rpos,
				rpath: s.rpath.iter().map(w4).collect(),
			}
		});
		let outputs = [0, 1].map(|j| {
			let o = &self.outputs[j];
			RawOutput { w: o.w, auth: w4(&o.auth), nkc: w4(&o.nkc), rcm: w4(&o.rcm) }
		});
		Raw1 {
			h: (0..N / 2).map(|i| self.h[2 * i] as u64 | ((self.h[2 * i + 1] as u64) << 32)).collect(),
			spends,
			outputs,
		}
	}
}

/// Fills the circuit and checks it: the evaluation's assertions, then every constraint of the
/// compiled system against the value vector.
pub fn fill1(st: &Statement1, public: &Public, raw: &Raw1) -> Result<ValueVec, Refused> {
	let (values, verdict) = fill1_unchecked(st, public, raw);
	verdict.map(|()| values)
}

/// As [`fill1`], but also returns the value vector of a refused witness, so that a test can
/// hand it to the real prover.
pub fn fill1_unchecked(st: &Statement1, public: &Public, raw: &Raw1) -> (ValueVec, Result<(), Refused>) {
	let mut f = st.circuit.new_witness_filler();
	let mut set = |w: Wire, v: u64| f[w] = Word::from_u64(v);
	let set4 = |w: &W4, v: &[u64; 4], set: &mut dyn FnMut(Wire, u64)| {
		for k in 0..4 {
			set(w[k], v[k]);
		}
	};
	let pw = &st.public;
	let pub_wires: Vec<Wire> = [
		&pw.anchor_root[..],
		&pw.nf[0],
		&pw.nf[1],
		&pw.cm[0],
		&pw.cm[1],
		&[pw.fee, pw.vb_in, pw.vb_out],
		&pw.m,
		&[pw.auth_mode],
		&pw.reg_root,
	]
	.concat();
	for (w, v) in pub_wires.iter().zip(public.words()) {
		set(*w, v);
	}
	for i in 0..N / 2 {
		set(st.h[i], raw.h[i]);
	}
	for i in 0..2 {
		let (sw1, s1) = (&st.spends[i], &raw.spends[i]);
		let (sw, s) = (&sw1.base, &s1.base);
		set(sw.dummy, s.dummy);
		set(sw.v, s.v);
		set(sw.pos, s.pos);
		set4(&sw.dx, &s.dx, &mut set);
		set4(&sw.nk, &s.nk, &mut set);
		set4(&sw.rho, &s.rho, &mut set);
		set4(&sw.rcm, &s.rcm, &mut set);
		set4(&sw.salt, &s.salt, &mut set);
		set4(&sw.rkh, &s.rkh, &mut set);
		for l in 0..TREE_DEPTH {
			for k in 0..4 {
				set4(&sw.children[l][k], &s.children[l][k], &mut set);
			}
		}
		set4(&sw1.rk, &s1.rk, &mut set);
		set4(&sw1.lo, &s1.lo, &mut set);
		set4(&sw1.hi, &s1.hi, &mut set);
		set(sw1.rpos, s1.rpos);
		for l in 0..REG_DEPTH {
			set4(&sw1.rpath[l], &s1.rpath[l], &mut set);
		}
		let (ow, o) = (&st.outputs[i], &raw.outputs[i]);
		set(ow.w, o.w);
		set4(&ow.auth, &o.auth, &mut set);
		set4(&ow.nkc, &o.nkc, &mut set);
		set4(&ow.rcm, &o.rcm, &mut set);
	}
	let populated = st.circuit.populate_wire_witness(&mut f);
	let values = f.into_value_vec();
	let verdict = match populated {
		Err(e) => Err(Refused(vec![format!("{e}")])),
		Ok(()) => st
			.circuit
			.constraint_system()
			.verify(&values)
			.map_err(|e| Refused(vec![format!("constraint replay: {e}")])),
	};
	(values, verdict)
}
