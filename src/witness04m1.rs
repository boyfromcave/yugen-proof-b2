//! The witness of the 0.4 mode-1 statement (`statement04m1.rs`): the mode-0 values of
//! `witness04` (the Falcon signature fields are decoded and ignored: not witness in mode 1) and
//! per spend `rk`, `lo`, `hi`, `rpos` and the 40 registry siblings of 48 bytes. A native
//! evaluation in the order of section 11.6 reports the first violated label; it can leave
//! constraint families out, as the circuit's [`Mask`] does.

use binius_core::{constraint_system::ValueVec, word::Word};
use binius_frontend::Wire;
use serde_json::Value;

use crate::{
	native::{self as nat, id},
	native04::{self as n4, H32, H48, m1},
	native1::REG_DEPTH,
	statement04m1::Statement,
	witness::{NoEncoding, Refused, dec_u64, hex_n},
	witness04::{Public, Raw, Witness},
};

#[derive(Clone, Debug)]
pub struct RegSpend {
	pub rk: H32,
	pub lo: H32,
	pub hi: H32,
	pub rpos: u64,
	pub rpath: Vec<H48>,
}

#[derive(Clone, Debug)]
pub struct Witness1 {
	pub base: Witness,
	pub reg: [RegSpend; 2],
}

/// The words of the registry part as the circuit takes them.
#[derive(Clone, Debug)]
pub struct RawReg {
	pub rk: [u64; 4],
	pub lo: [u64; 4],
	pub hi: [u64; 4],
	pub rpos: u64,
	pub rpath: Vec<[u64; 6]>,
}

#[derive(Clone, Debug)]
pub struct Raw1 {
	pub base: Raw,
	pub reg: [RawReg; 2],
}

fn ws<const K: usize>(x: &[u8]) -> [u64; K] {
	nat::words(x).try_into().unwrap()
}

impl Witness1 {
	pub fn from_json(w: &Value) -> Result<Self, NoEncoding> {
		let base = Witness::from_json(w)?;
		let reg = |s: &Value, n: &str| -> Result<RegSpend, NoEncoding> {
			let bytes: [u8; REG_DEPTH * 48] = hex_n(&s["reg_path"], "reg_path")?;
			Ok(RegSpend {
				rk: hex_n(&s["rk"], "rk")?,
				lo: hex_n(&s["reg_lo"], "reg_lo")?,
				hi: hex_n(&s["reg_hi"], "reg_hi")?,
				rpos: dec_u64(&s["reg_pos"], &format!("{n}.reg_pos"))?,
				rpath: bytes.chunks(48).map(|c| c.try_into().expect("48 bytes")).collect(),
			})
		};
		Ok(Witness1 { base, reg: [reg(&w["spend_1"], "spend_1")?, reg(&w["spend_2"], "spend_2")?] })
	}

	pub fn raw_tree(&self, public: &Public, t1b: bool) -> Raw1 {
		Raw1 {
			base: self.base.raw_tree(public, t1b),
			reg: [0, 1].map(|i| {
				let r = &self.reg[i];
				RawReg { rk: ws(&r.rk), lo: ws(&r.lo), hi: ws(&r.hi), rpos: r.rpos, rpath: r.rpath.iter().map(|x| ws(x)).collect() }
			}),
		}
	}

	pub fn raw(&self, public: &Public) -> Raw1 {
		self.raw_tree(public, self.base.spends.iter().any(|s| s.path_b.is_some()))
	}

	/// The first violated constraint in the order of section 11.6 (P8 aside), with the
	/// families in `skip` (`"C11"`, ...) left out.
	pub fn check_skipping(&self, p: &Public, skip: &[&str]) -> Result<(), String> {
		let on = |f: &str| !skip.contains(&f);
		let w = &self.base;
		if on("C1") && w.spends.iter().any(|s| s.dummy > 1) {
			return Err("C1".into());
		}
		if on("C2") && (w.spends.iter().any(|s| s.pos >> 40 != 0) || self.reg.iter().any(|r| r.rpos >> 40 != 0)) {
			return Err("C2".into());
		}
		let mut nkcs = [[0u8; 48]; 2];
		for i in 0..2 {
			let s = &w.spends[i];
			let nkc = n4::framed48(id::NKC, &s.nk);
			nkcs[i] = nkc;
			// A dummy bit outside {0, 1} (C1 skipped) reads as the circuit reads it: bit 0.
			if s.dummy & 1 == 1 {
				if on("C3") && (s.v != 0 || p.nf[i] != n4::framed32(id::NF_DUMMY, &s.dx)) {
					return Err(format!("C3.{}", i + 1));
				}
				continue;
			}
			let sig = nat::sig_d(&w.h, &s.salt);
			let auth = n4::framed32(id::AUTH, &[s.rkh, sig].concat());
			let cmin = n4::cm(s.v, &auth, &nkc, &s.rho, &s.rcm);
			if on("C4") && p.nf[i] != n4::framed32(id::NF, &[&s.nk[..], &s.rho, &cmin].concat()) {
				return Err(format!("C4.{}", i + 1));
			}
			let leaf = n4::framed48(id::LEAF, &cmin);
			let root = match &s.path_b {
				Some(pb) => n4::tree_children_b(&leaf, s.pos & ((1 << 40) - 1), pb).1,
				None => n4::tree_children(&leaf, s.pos & ((1 << 40) - 1), &s.path).1,
			};
			if on("C5") && root != p.anchor_root {
				return Err(format!("C5.{}", i + 1));
			}
		}
		for j in 0..2 {
			let o = &w.outputs[j];
			let rho = n4::framed48(id::RHO, &[&p.nf[0][..], &[j as u8 + 1]].concat());
			if on("C6") && n4::cm(o.w, &o.auth, &o.nkc, &rho, &o.rcm) != p.cm[j] {
				return Err(format!("C6.{}", j + 1));
			}
		}
		let left = w.spends[0].v as u128 + w.spends[1].v as u128 + p.vb_in as u128;
		let right = w.outputs[0].w as u128 + w.outputs[1].w as u128 + p.fee as u128 + p.vb_out as u128;
		if on("C7") && left != right {
			return Err("C7".into());
		}
		if on("C8") && w.h.iter().any(|&x| x as u64 >= 12289) {
			return Err("C8".into());
		}
		for i in 0..2 {
			if w.spends[i].dummy & 1 == 1 {
				continue;
			}
			let r = &self.reg[i];
			if on("C10") && w.spends[i].rkh != m1::rkh(&r.rk) {
				return Err(format!("C10.{}", i + 1));
			}
			let t = m1::exit_tag(&nkcs[i], &r.rk);
			let root = m1::reg_root(&m1::reg_leaf(&r.lo, &r.hi), r.rpos & ((1 << 40) - 1), &r.rpath);
			if on("C11") && !(r.lo < t && t < r.hi && root == p.reg_root) {
				return Err(format!("C11.{}", i + 1));
			}
		}
		Ok(())
	}

	pub fn check(&self, p: &Public) -> Result<(), String> {
		self.check_skipping(p, &[])
	}
}

pub fn fill(st: &Statement, public: &Public, raw: &Raw1) -> Result<ValueVec, Refused> {
	let (values, verdict) = fill_unchecked(st, public, raw);
	verdict.map(|()| values)
}

pub fn fill_unchecked(st: &Statement, public: &Public, raw: &Raw1) -> (ValueVec, Result<(), Refused>) {
	let mut f = st.circuit.new_witness_filler();
	let mut set = |w: Wire, v: u64| f[w] = Word::from_u64(v);
	fn setn(w: &[Wire], v: &[u64], set: &mut dyn FnMut(Wire, u64)) {
		assert_eq!(w.len(), v.len());
		for k in 0..w.len() {
			set(w[k], v[k]);
		}
	}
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
	setn(&pub_wires, &public.words(), &mut set);
	let r = &raw.base;
	for i in 0..st.h.len() {
		set(st.h[i], r.h[i]);
	}
	for i in 0..2 {
		let (sw, s) = (&st.spends[i], &r.spends[i]);
		set(sw.dummy, s.dummy);
		set(sw.v, s.v);
		set(sw.pos, s.pos);
		setn(&sw.dx, &s.dx, &mut set);
		setn(&sw.nk, &s.nk, &mut set);
		setn(&sw.rho, &s.rho, &mut set);
		setn(&sw.rcm, &s.rcm, &mut set);
		setn(&sw.salt, &s.salt, &mut set);
		setn(&sw.rkh, &s.rkh, &mut set);
		assert_eq!(sw.children.len(), s.children.len(), "the witness's tree shape is the circuit's");
		for l in 0..sw.children.len() {
			for k in 0..if st.t1b { 2 } else { 4 } {
				setn(&sw.children[l][k], &s.children[l][k], &mut set);
			}
		}
		let (rw, rr) = (&st.reg[i], &raw.reg[i]);
		setn(&rw.rk, &rr.rk, &mut set);
		setn(&rw.lo, &rr.lo, &mut set);
		setn(&rw.hi, &rr.hi, &mut set);
		set(rw.rpos, rr.rpos);
		for l in 0..REG_DEPTH {
			setn(&rw.rpath[l], &rr.rpath[l], &mut set);
		}
		let (ow, o) = (&st.outputs[i], &r.outputs[i]);
		set(ow.w, o.w);
		setn(&ow.auth, &o.auth, &mut set);
		setn(&ow.nkc, &o.nkc, &mut set);
		setn(&ow.rcm, &o.rcm, &mut set);
	}
	let populated = st.circuit.populate_wire_witness(&mut f);
	let values = f.into_value_vec();
	let verdict = match populated {
		Err(e) => Err(Refused(vec![format!("{e}")])),
		Ok(()) => st.circuit.constraint_system().verify(&values).map_err(|e| Refused(vec![format!("constraint replay: {e}")])),
	};
	(values, verdict)
}
