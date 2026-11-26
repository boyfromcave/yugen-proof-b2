//! Public inputs and witness of the mode-0 statement: decoding from the specification's vector
//! format, the derived witness words, and filling a circuit.
//!
//! The decoder is the "minimal representation" of SPEC-66: `v`, `w` are 64 unsigned bits, `pos`
//! and `dummy` are 64-bit words (their ranges are constraints), `h[t]` is 14 bits (the width of
//! `enc(h)`), `s2[t]` is 12 bits two's complement. A value with no encoding is refused here.

use binius_core::{constraint_system::ValueVec, word::Word};
use binius_frontend::Wire;
use serde_json::Value;

use crate::{
	native::{self as nat, H32, N, TREE_DEPTH, id},
	statement::{N_PUBLIC, Statement, W4},
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Public {
	pub anchor_root: H32,
	pub nf: [H32; 2],
	pub cm: [H32; 2],
	pub fee: u64,
	pub vb_in: u64,
	pub vb_out: u64,
	pub m: [u8; 64],
	pub auth_mode: u64,
	pub reg_root: H32,
}

#[derive(Clone, Debug)]
pub struct Spend {
	pub dummy: u64,
	pub dx: H32,
	pub v: u64,
	pub nk: H32,
	pub rho: H32,
	pub rcm: H32,
	pub pos: u64,
	pub path: [[H32; 3]; TREE_DEPTH],
	pub salt: H32,
	pub rkh: H32,
}

#[derive(Clone, Debug)]
pub struct Output {
	pub w: u64,
	pub auth: H32,
	pub nkc: H32,
	pub rcm: H32,
}

#[derive(Clone, Debug)]
pub struct Witness {
	pub h: [u16; N],
	pub nonce: [u8; 40],
	pub s2: [i16; N],
	pub spends: [Spend; 2],
	pub outputs: [Output; 2],
}

/// Why a vector has no encoding as this circuit's public inputs or witness.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NoEncoding(pub String);

pub(crate) fn hex_n<const K: usize>(v: &Value, what: &str) -> Result<[u8; K], NoEncoding> {
	let s = v.as_str().ok_or_else(|| NoEncoding(format!("{what}: not a string")))?;
	let bytes = hex::decode(s).map_err(|_| NoEncoding(format!("{what}: not hex")))?;
	bytes.try_into().map_err(|_| NoEncoding(format!("{what}: wrong length")))
}

pub(crate) fn dec_u64(v: &Value, what: &str) -> Result<u64, NoEncoding> {
	match v {
		Value::String(s) => s.parse::<u64>().map_err(|_| NoEncoding(format!("{what}: {s} is not below 2^64"))),
		Value::Number(n) => n.as_u64().ok_or_else(|| NoEncoding(format!("{what}: not below 2^64"))),
		_ => Err(NoEncoding(format!("{what}: not an integer"))),
	}
}

impl Public {
	pub fn from_json(p: &Value) -> Result<Self, NoEncoding> {
		Ok(Public {
			anchor_root: hex_n(&p["anchor_root"], "anchor_root")?,
			nf: [hex_n(&p["nf_1"], "nf_1")?, hex_n(&p["nf_2"], "nf_2")?],
			cm: [hex_n(&p["cm_1"], "cm_1")?, hex_n(&p["cm_2"], "cm_2")?],
			fee: dec_u64(&p["fee"], "fee")?,
			vb_in: dec_u64(&p["vb_in"], "vb_in")?,
			vb_out: dec_u64(&p["vb_out"], "vb_out")?,
			m: hex_n(&p["sig_digest"], "sig_digest")?,
			auth_mode: dec_u64(&p["auth_mode"], "auth_mode")?,
			reg_root: hex_n(&p["reg_root"], "reg_root")?,
		})
	}

	/// The 36 public words in circuit order.
	pub fn words(&self) -> Vec<u64> {
		let mut w = Vec::with_capacity(N_PUBLIC);
		w.extend(nat::words(&self.anchor_root));
		w.extend(nat::words(&self.nf[0]));
		w.extend(nat::words(&self.nf[1]));
		w.extend(nat::words(&self.cm[0]));
		w.extend(nat::words(&self.cm[1]));
		w.extend([self.fee, self.vb_in, self.vb_out]);
		w.extend(nat::words(&self.m));
		w.push(self.auth_mode);
		w.extend(nat::words(&self.reg_root));
		w
	}

	/// The public-input prechecks of section 11.1.1 that every verifier of a leaf proof makes
	/// before verifying it. `Err` carries the label (`P8` or `C0`).
	pub fn precheck(&self, consensus_auth_mode: u64) -> Result<(), &'static str> {
		// PC-1: P8 is the consensus mode (so it is 0 or 1); this crate has the mode-0 circuit.
		if consensus_auth_mode > 1 || self.auth_mode != consensus_auth_mode {
			return Err("P8");
		}
		// PC-2 (C0).
		if self.nf[0] == self.nf[1] {
			return Err("C0");
		}
		Ok(())
	}
}

impl Witness {
	pub fn from_json(w: &Value) -> Result<Self, NoEncoding> {
		let pk: [u8; 897] = hex_n(&w["pk"], "pk")?;
		let (header, h) = nat::dec_h(&pk);
		if header != 0x09 {
			return Err(NoEncoding("pk: header is not 0x09".into()));
		}
		let s2_bytes: [u8; 1024] = hex_n(&w["sig_s2_le16"], "sig_s2_le16")?;
		let mut s2 = [0i16; N];
		for t in 0..N {
			let v = i16::from_le_bytes([s2_bytes[2 * t], s2_bytes[2 * t + 1]]);
			if !(-2048..=2047).contains(&v) {
				return Err(NoEncoding(format!("s2[{t}] = {v} has no 12-bit encoding")));
			}
			s2[t] = v;
		}
		let spend = |s: &Value, n: &str| -> Result<Spend, NoEncoding> {
			let path_bytes: [u8; 60 * 32] = hex_n(&s["path"], "path")?;
			let mut path = [[[0u8; 32]; 3]; TREE_DEPTH];
			for l in 0..TREE_DEPTH {
				for k in 0..3 {
					path[l][k].copy_from_slice(&path_bytes[32 * (3 * l + k)..][..32]);
				}
			}
			Ok(Spend {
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
		Ok(Witness {
			h,
			nonce: hex_n(&w["sig_nonce"], "sig_nonce")?,
			s2,
			spends: [spend(&w["spend_1"], "spend_1")?, spend(&w["spend_2"], "spend_2")?],
			outputs: [output(&w["output_1"], "output_1")?, output(&w["output_2"], "output_2")?],
		})
	}
}

/// The witness words exactly as the circuit takes them. Tests change single words here.
#[derive(Clone, Debug)]
pub struct Raw {
	pub h: Vec<u64>,
	pub s2: Vec<u64>,
	pub s1: Vec<u64>,
	pub nonce: [u64; 5],
	pub spends: [RawSpend; 2],
	pub outputs: [RawOutput; 2],
}

#[derive(Clone, Debug)]
pub struct RawSpend {
	pub dummy: u64,
	pub dx: [u64; 4],
	pub v: u64,
	pub nk: [u64; 4],
	pub rho: [u64; 4],
	pub rcm: [u64; 4],
	pub pos: u64,
	pub children: Vec<[[u64; 4]; 4]>,
	pub salt: [u64; 4],
	pub rkh: [u64; 4],
}

#[derive(Clone, Debug)]
pub struct RawOutput {
	pub w: u64,
	pub auth: [u64; 4],
	pub nkc: [u64; 4],
	pub rcm: [u64; 4],
}

fn w4(x: &H32) -> [u64; 4] {
	nat::words(x).try_into().unwrap()
}

impl Witness {
	/// The natural witness words: `s1` from F4 and the tree nodes from the path.
	pub fn raw(&self, public: &Public) -> Raw {
		let pack = |f: &dyn Fn(usize) -> u64| -> Vec<u64> {
			(0..N / 2).map(|i| f(2 * i) | (f(2 * i + 1) << 32)).collect()
		};
		// s1 exists whenever hash-to-point succeeds; otherwise the witness cannot satisfy F2 and
		// any value will do.
		let s1 = nat::htp_accepted(&nat::htp_draws(&self.nonce, &public.m))
			.map(|c| nat::s1_of(&c, &self.s2, &self.h))
			.unwrap_or([0; N]);
		let spends = [0, 1].map(|i| {
			let s = &self.spends[i];
			let nkc = nat::framed(id::NKC, &s.nk);
			let sig = nat::sig_d(&self.h, &s.salt);
			let auth = nat::framed(id::AUTH, &[s.rkh, sig].concat());
			let cmin = nat::cm(s.v, &auth, &nkc, &s.rho, &s.rcm);
			let leaf = nat::framed(id::LEAF, &cmin);
			let (children, _) = nat::tree_children(&leaf, s.pos, &s.path);
			RawSpend {
				dummy: s.dummy,
				dx: w4(&s.dx),
				v: s.v,
				nk: w4(&s.nk),
				rho: w4(&s.rho),
				rcm: w4(&s.rcm),
				pos: s.pos,
				children: children.iter().map(|ch| [0, 1, 2, 3].map(|k| w4(&ch[k]))).collect(),
				salt: w4(&s.salt),
				rkh: w4(&s.rkh),
			}
		});
		let outputs = [0, 1].map(|j| {
			let o = &self.outputs[j];
			RawOutput { w: o.w, auth: w4(&o.auth), nkc: w4(&o.nkc), rcm: w4(&o.rcm) }
		});
		Raw {
			h: pack(&|t| self.h[t] as u64),
			s2: pack(&|t| (self.s2[t] as i64 + 2048) as u64),
			s1: pack(&|t| (s1[t] as i64 + 6144) as u64),
			nonce: nat::words(&self.nonce).try_into().unwrap(),
			spends,
			outputs,
		}
	}
}

/// A witness the statement does not accept, with the names of the failed assertions (when the
/// circuit's own evaluation found them) or the failed constraint (from the constraint replay).
#[derive(Clone, Debug)]
pub struct Refused(pub Vec<String>);

/// Fills the circuit and checks it: the evaluation's assertions, then every constraint of the
/// compiled system against the value vector.
pub fn fill(st: &Statement, public: &Public, raw: &Raw) -> Result<ValueVec, Refused> {
	let (values, verdict) = fill_unchecked(st, public, raw);
	verdict.map(|()| values)
}

/// As [`fill`], but also returns the value vector of a refused witness, so that a test can hand
/// it to the real prover.
pub fn fill_unchecked(st: &Statement, public: &Public, raw: &Raw) -> (ValueVec, Result<(), Refused>) {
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
		set(st.falcon.h[i], raw.h[i]);
		set(st.falcon.s2[i], raw.s2[i]);
		set(st.falcon.s1[i], raw.s1[i]);
	}
	for k in 0..5 {
		set(st.falcon.nonce[k], raw.nonce[k]);
	}
	for i in 0..2 {
		let (sw, s) = (&st.spends[i], &raw.spends[i]);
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

/// Witness words of the Falcon-only circuit (`falcon::build_falcon_only`).
#[derive(Clone, Debug)]
pub struct FalconRaw {
	pub h: Vec<u64>,
	pub s2: Vec<u64>,
	pub s1: Vec<u64>,
	pub nonce: [u64; 5],
}

impl FalconRaw {
	/// The natural words for `(h, nonce, s2)` under digest `m`, with `s1` from F4.
	pub fn natural(h: &[u16; N], nonce: &[u8; 40], s2: &[i16; N], m: &[u8; 64]) -> Self {
		let pack = |f: &dyn Fn(usize) -> u64| -> Vec<u64> {
			(0..N / 2).map(|i| f(2 * i) | (f(2 * i + 1) << 32)).collect()
		};
		let s1 = nat::htp_accepted(&nat::htp_draws(nonce, m)).map(|c| nat::s1_of(&c, s2, h)).unwrap_or([0; N]);
		FalconRaw {
			h: pack(&|t| h[t] as u64),
			s2: pack(&|t| (s2[t] as i64 + 2048) as u64),
			s1: pack(&|t| (s1[t] as i64 + 6144) as u64),
			nonce: nat::words(nonce).try_into().unwrap(),
		}
	}
}

pub fn fill_falcon(fo: &crate::falcon::FalconOnly, m: &[u8; 64], raw: &FalconRaw) -> Result<ValueVec, Refused> {
	let mut f = fo.circuit.new_witness_filler();
	for (w, v) in fo.m.iter().zip(nat::words(m)) {
		f[*w] = Word::from_u64(v);
	}
	for i in 0..N / 2 {
		f[fo.wires.h[i]] = Word::from_u64(raw.h[i]);
		f[fo.wires.s2[i]] = Word::from_u64(raw.s2[i]);
		f[fo.wires.s1[i]] = Word::from_u64(raw.s1[i]);
	}
	for k in 0..5 {
		f[fo.wires.nonce[k]] = Word::from_u64(raw.nonce[k]);
	}
	let populated = fo.circuit.populate_wire_witness(&mut f);
	let values = f.into_value_vec();
	populated.map_err(|e| Refused(vec![format!("{e}")]))?;
	fo.circuit
		.constraint_system()
		.verify(&values)
		.map_err(|e| Refused(vec![format!("constraint replay: {e}")]))?;
	Ok(values)
}
