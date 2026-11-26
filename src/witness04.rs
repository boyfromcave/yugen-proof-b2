//! Public inputs and witness of the 0.4 mode-0 statement (`statement04.rs`): decoding from the
//! 0.4.5 vector format, the derived witness words and filling the circuit. The minimal
//! representation is that of `witness.rs` (SPEC-66); 48-byte values are six little-endian words.

use binius_core::{constraint_system::ValueVec, word::Word};
use binius_frontend::Wire;
use serde_json::Value;

use crate::{
	native::{self as nat, N, TREE_DEPTH, id},
	native04::{self as n4, H32, H48},
	statement04::{N_PUBLIC, Statement},
	witness::{NoEncoding, Refused, dec_u64, hex_n},
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Public {
	pub anchor_root: H48,
	pub nf: [H32; 2],
	pub cm: [H48; 2],
	pub fee: u64,
	pub vb_in: u64,
	pub vb_out: u64,
	pub m: [u8; 64],
	pub auth_mode: u64,
	pub reg_root: H48,
}

#[derive(Clone, Debug)]
pub struct Spend {
	pub dummy: u64,
	pub dx: H32,
	pub v: u64,
	pub nk: H32,
	pub rho: H48,
	pub rcm: H32,
	pub pos: u64,
	pub path: [[H48; 3]; TREE_DEPTH],
	/// The T1b path (40 siblings) when the vector is under T1b (`path` is then zero).
	pub path_b: Option<Vec<H48>>,
	pub salt: H32,
	pub rkh: H32,
}

#[derive(Clone, Debug)]
pub struct Output {
	pub w: u64,
	pub auth: H32,
	pub nkc: H48,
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

	/// The 44 public words in circuit order.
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
		assert_eq!(w.len(), N_PUBLIC);
		w
	}

	/// PC-1 for scheme `0x01` (P8 is the consensus mode; this is the mode-0 circuit) and PC-2.
	pub fn precheck(&self, consensus_auth_mode: u64) -> Result<(), &'static str> {
		if consensus_auth_mode > 1 || self.auth_mode != consensus_auth_mode {
			return Err("P8");
		}
		if self.nf[0] == self.nf[1] {
			return Err("C0");
		}
		Ok(())
	}

	/// PC-1 with one consensus mode per scheme (section 11.1.1, SPEC-150): P8 must be
	/// `auth_mode[scheme] + 2 (scheme - 1)`; `modes[s - 1]` is `None` while scheme `s` is not
	/// enabled. Then PC-2.
	pub fn precheck_scheme(&self, modes: [Option<u64>; 2], scheme: u64) -> Result<(), &'static str> {
		let want = match (scheme, modes.get((scheme as usize).wrapping_sub(1)).copied().flatten()) {
			(1 | 2, Some(m)) if m <= 1 => m + 2 * (scheme - 1),
			_ => return Err("P8"),
		};
		if self.auth_mode != want {
			return Err("P8");
		}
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
			let mut path = [[[0u8; 48]; 3]; TREE_DEPTH];
			let mut path_b = None;
			if s["path"].as_str().map(str::len) == Some(2 * 40 * 48) {
				let bytes: [u8; 40 * 48] = hex_n(&s["path"], "path")?;
				path_b = Some(bytes.chunks(48).map(|c| c.try_into().expect("48 bytes")).collect());
			} else {
				let path_bytes: [u8; 60 * 48] = hex_n(&s["path"], "path")?;
				for l in 0..TREE_DEPTH {
					for k in 0..3 {
						path[l][k].copy_from_slice(&path_bytes[48 * (3 * l + k)..][..48]);
					}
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
				path_b,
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

	/// The natural witness words: `s1` from F4 and the tree nodes from the path.
	pub fn raw(&self, public: &Public) -> Raw {
		self.raw_tree(public, self.spends.iter().any(|s| s.path_b.is_some()))
	}

	/// [`Self::raw`] for the tree shape `t1b` (a dummy spend's path is then 40 zero siblings).
	pub fn raw_tree(&self, public: &Public, t1b: bool) -> Raw {
		let pack = |f: &dyn Fn(usize) -> u64| -> Vec<u64> { (0..N / 2).map(|i| f(2 * i) | (f(2 * i + 1) << 32)).collect() };
		let s1 = nat::htp_accepted(&nat::htp_draws(&self.nonce, &public.m))
			.map(|c| nat::s1_of(&c, &self.s2, &self.h))
			.unwrap_or([0; N]);
		let spends = [0, 1].map(|i| {
			let s = &self.spends[i];
			let nkc = n4::framed48(id::NKC, &s.nk);
			let sig = nat::sig_d(&self.h, &s.salt);
			let auth = n4::framed32(id::AUTH, &[s.rkh, sig].concat());
			let cmin = n4::cm(s.v, &auth, &nkc, &s.rho, &s.rcm);
			let leaf = n4::framed48(id::LEAF, &cmin);
			// The shape is the witness's: T1b when a spend carries a T1b path; a dummy spend's path
			// (its root is not compared) is then 40 zero siblings.
			let zeros = vec![[0u8; 48]; n4::TREE_DEPTH_B];
			let children: Vec<[[u64; 6]; 4]> = match s.path_b.as_ref().or(t1b.then_some(&zeros)) {
				Some(path_b) => n4::tree_children_b(&leaf, s.pos, path_b).0.iter().map(|ch| [ws(&ch[0]), ws(&ch[1]), [0; 6], [0; 6]]).collect(),
				None => n4::tree_children(&leaf, s.pos, &s.path).0.iter().map(|ch| [0, 1, 2, 3].map(|k| ws(&ch[k]))).collect(),
			};
			RawSpend {
				dummy: s.dummy,
				dx: ws(&s.dx),
				v: s.v,
				nk: ws(&s.nk),
				rho: ws(&s.rho),
				rcm: ws(&s.rcm),
				pos: s.pos,
				children,
				salt: ws(&s.salt),
				rkh: ws(&s.rkh),
			}
		});
		let outputs = [0, 1].map(|j| {
			let o = &self.outputs[j];
			RawOutput { w: o.w, auth: ws(&o.auth), nkc: ws(&o.nkc), rcm: ws(&o.rcm) }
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

fn ws<const K: usize>(x: &[u8]) -> [u64; K] {
	nat::words(x).try_into().unwrap()
}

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
	pub rho: [u64; 6],
	pub rcm: [u64; 4],
	pub pos: u64,
	pub children: Vec<[[u64; 6]; 4]>,
	pub salt: [u64; 4],
	pub rkh: [u64; 4],
}

#[derive(Clone, Debug)]
pub struct RawOutput {
	pub w: u64,
	pub auth: [u64; 4],
	pub nkc: [u64; 6],
	pub rcm: [u64; 4],
}

pub fn fill(st: &Statement, public: &Public, raw: &Raw) -> Result<ValueVec, Refused> {
	let (values, verdict) = fill_unchecked(st, public, raw);
	verdict.map(|()| values)
}

pub fn fill_unchecked(st: &Statement, public: &Public, raw: &Raw) -> (ValueVec, Result<(), Refused>) {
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
		let (ow, o) = (&st.outputs[i], &raw.outputs[i]);
		set(ow.w, o.w);
		setn(&ow.auth, &o.auth, &mut set);
		setn(&ow.nkc, &o.nkc, &mut set);
		setn(&ow.rcm, &o.rcm, &mut set);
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
