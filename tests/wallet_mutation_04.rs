//! D-5: the mutation pass of the 0.4 statement (as `wallet_mutation.rs` and
//! `wallet_mode1_mutation.rs` for 0.3.2). Mode 0 (`statement04`, T1): for every constraint group,
//! a witness that the statement refuses through that group alone and that the circuit built
//! without the group accepts, at witness level and with a real proof of the mutant (HtpCount is
//! shown at gadget level in tests/falcon.rs, as at 0.3.2). Mode 1 (`statement04m1`, T1): the same
//! for its eighteen groups, the faults also carrying their label in the native evaluation; then
//! every bit of `rpos` read by the 48-byte registry path.

use std::collections::HashMap;

use binius_core::word::Word;
use serde_json::Value;
use yugen_proof_b2::{
	cx::{Config, Group},
	native::{FALCON_BOUND, id},
	native04::{self as n4, m1},
	native1::REG_DEPTH,
	params::Row,
	prove::PlainLeaf,
	statement04::{self, Statement},
	statement04m1::{self as s1, G, Mask},
	witness04::{Public, Raw, Witness, fill, fill_unchecked},
	witness04m1::{self as w1, Raw1, Witness1},
};

const BIG_BOUND: u64 = 1 << 40;

fn vectors() -> Vec<Value> {
	let path = format!("{}/vectors/0.4.5/statement.json", env!("CARGO_MANIFEST_DIR"));
	let v: Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
	v["vectors"].as_array().unwrap().clone()
}

fn by_name(name: &str) -> Value {
	vectors().into_iter().find(|v| v["name"] == name).unwrap()
}

fn words(p: &Public) -> Vec<Word> {
	p.words().into_iter().map(Word::from_u64).collect()
}

fn proves(cs: &binius_core::constraint_system::ConstraintSystem, values: &binius_core::constraint_system::ValueVec, p: &Public, what: &str) {
	let leaf = PlainLeaf::setup("mutant04", cs, Row::build_rates().0);
	let proof = leaf.prove(values);
	leaf.verify_words(&words(p), &proof).unwrap_or_else(|e| panic!("{what}: mutant proof: {e:?}"));
}

// ---------------------------------------------------------------- mode 0

struct Case0 {
	public: Public,
	raw: Raw,
	bound: u64,
}

fn vector0(name: &str) -> (Public, Witness) {
	let v = by_name(name);
	(Public::from_json(&v["public"]).unwrap(), Witness::from_json(&v["witness"]).unwrap())
}

fn base0(name: &str) -> Case0 {
	let (public, w) = vector0(name);
	Case0 { raw: w.raw(&public), public, bound: FALCON_BOUND }
}

fn synthetic(s2_at_0: i16, bound: u64) -> Case0 {
	let (public, mut w) = vector0("valid-shape-3");
	assert!(w.spends.iter().all(|s| s.dummy == 1));
	w.h = [0; 512];
	w.s2 = std::array::from_fn(|i| ((i * 7) % 11) as i16 - 5);
	w.s2[0] = s2_at_0;
	Case0 { raw: w.raw(&public), public, bound }
}

fn key_fault(pick: impl Fn(u16) -> bool, low: impl Fn(u16) -> u16, high: u64) -> Case0 {
	let (public, w) = vector0("valid-shape-3");
	let t = (128..256).map(|i| 2 * i).find(|&t| pick(w.h[t])).unwrap();
	let truth = w.raw(&public);
	let mut changed = w.clone();
	changed.h[t] = low(w.h[t]);
	let mut raw = changed.raw(&public);
	raw.s1 = truth.s1;
	raw.h[t / 2] += high;
	Case0 { public, raw, bound: FALCON_BOUND }
}

fn lane0(word: u64) -> u64 {
	word & 0xffff_ffff
}

fn fault0(g: Group) -> Option<Case0> {
	let mut c;
	match g {
		Group::Mode => {
			c = base0("valid-shape-1");
			c.public.auth_mode = 1;
		}
		Group::DummyBit => {
			c = base0("valid-shape-1");
			c.raw.spends[1].dummy = 2;
		}
		Group::PosRange => {
			c = base0("valid-shape-1");
			c.raw.spends[0].pos |= 1 << 40;
		}
		Group::DummyValue => {
			let (mut public, mut w) = vector0("valid-shape-0");
			assert_eq!(w.spends[1].dummy, 1);
			w.spends[1].v = 1;
			public.fee += 1;
			c = Case0 { raw: w.raw(&public), public, bound: FALCON_BOUND };
		}
		Group::NfDummy => {
			c = base0("valid-shape-0");
			c.raw.spends[1].dx[0] ^= 1;
		}
		Group::NfReal => {
			c = base0("valid-shape-1");
			c.public.nf[1][0] ^= 1;
		}
		Group::PathChild => {
			c = base0("valid-shape-1");
			c.raw.spends[0].pos ^= 1 << 8;
		}
		Group::Root => {
			// Byte 47: the sixth word, which a 32-byte binding would not hold.
			c = base0("valid-shape-1");
			c.public.anchor_root[47] ^= 1;
		}
		Group::OutputCm => {
			c = base0("valid-shape-1");
			c.public.cm[1][47] ^= 1;
		}
		Group::BalanceLow => {
			c = base0("valid-shape-1");
			c.public.fee += 1;
		}
		Group::BalanceCarry => {
			c = base0("valid-shape-1");
			c.public.fee += 1 << 63;
			c.public.vb_out += 1 << 63;
		}
		Group::HWidth => c = key_fault(|h| h >= 8, |h| h - 8, 6 << 14),
		Group::HMax => c = key_fault(|h| h < 4095, |h| h + 12289, 0),
		Group::S2Width => {
			c = synthetic(1, BIG_BOUND);
			assert!(lane0(c.raw.s2[0]) >= 3);
			c.raw.s2[0] += 24576 - 2;
		}
		Group::S2Min => {
			c = synthetic(-2048, BIG_BOUND);
			assert_eq!(lane0(c.raw.s2[0]), 0);
		}
		Group::S1Width => {
			c = synthetic(1, BIG_BOUND);
			c.raw.s1[0] += 20479;
		}
		Group::HtpCount => return None,
		Group::Product => {
			c = base0("valid-shape-3");
			if lane0(c.raw.s1[0]) > 6144 { c.raw.s1[0] -= 1 } else { c.raw.s1[0] += 1 }
		}
		Group::Norm => c = synthetic(1, FALCON_BOUND),
	}
	Some(c)
}

#[test]
fn every_mode0_group_of_the_04_statement_is_live() {
	let mut reals: HashMap<u64, Statement> = HashMap::new();
	for bound in [FALCON_BOUND, BIG_BOUND] {
		reals.insert(bound, statement04::build_with(Config { skip: None, norm_bound: bound }));
	}
	let ok = synthetic(1, BIG_BOUND);
	fill(&reals[&BIG_BOUND], &ok.public, &ok.raw).expect("synthetic instance under the raised bound");
	let mut shown = Vec::new();
	for &g in Group::ALL {
		let Some(case) = fault0(g) else {
			assert_eq!(g, Group::HtpCount);
			continue;
		};
		let err = fill(&reals[&case.bound], &case.public, &case.raw).expect_err(&format!("{g:?}: statement accepts the faulty witness"));
		let msg = err.0.join("\n");
		assert!(msg.contains(&format!(".{g:?}:")), "{g:?}: refused for another reason: {msg}");
		for &other in Group::ALL {
			assert!(other == g || !msg.contains(&format!(".{other:?}:")), "{g:?}: {other:?} also fails: {msg}");
		}
		let mutant = statement04::build_with(Config { skip: Some(g), norm_bound: case.bound });
		let (values, verdict) = fill_unchecked(&mutant, &case.public, &case.raw);
		verdict.unwrap_or_else(|e| panic!("{g:?}: mutant refuses: {e:?}"));
		proves(mutant.circuit.constraint_system(), &values, &case.public, &format!("{g:?}"));
		shown.push(g);
	}
	println!("0.4 mode-0 groups live: {} of {}: {shown:?}", shown.len(), Group::ALL.len());
	assert_eq!(shown.len(), Group::ALL.len() - 1);
}

// ---------------------------------------------------------------- mode 1

const NOTE_DUMMY: &str = "recovery-valid-note-and-dummy";
const DUMMY_NOTE: &str = "recovery-valid-dummy-and-note";

struct Case1 {
	public: Public,
	raw: Raw1,
}

fn vector1(name: &str) -> (Public, Witness1) {
	let v = by_name(name);
	(Public::from_json(&v["public"]).unwrap(), Witness1::from_json(&v["witness"]).unwrap())
}

/// The public inputs a (changed) witness opens: nullifiers, roots of the real spends,
/// output commitments. The rest is the template's.
fn public_for(w: &Witness1, template: &Public) -> Public {
	let mut p = template.clone();
	for i in 0..2 {
		let s = &w.base.spends[i];
		if s.dummy == 1 {
			p.nf[i] = n4::framed32(id::NF_DUMMY, &s.dx);
			continue;
		}
		let nkc = n4::framed48(id::NKC, &s.nk);
		let sig = yugen_proof_b2::native::sig_d(&w.base.h, &s.salt);
		let auth = n4::framed32(id::AUTH, &[s.rkh, sig].concat());
		let cmin = n4::cm(s.v, &auth, &nkc, &s.rho, &s.rcm);
		p.nf[i] = n4::framed32(id::NF, &[&s.nk[..], &s.rho, &cmin].concat());
		p.anchor_root = n4::tree_children(&n4::framed48(id::LEAF, &cmin), s.pos, &s.path).1;
		let r = &w.reg[i];
		p.reg_root = m1::reg_root(&m1::reg_leaf(&r.lo, &r.hi), r.rpos, &r.rpath);
	}
	for j in 0..2 {
		let o = &w.base.outputs[j];
		let rho = n4::framed48(id::RHO, &[&p.nf[0][..], &[j as u8 + 1]].concat());
		p.cm[j] = n4::cm(o.w, &o.auth, &o.nkc, &rho, &o.rcm);
	}
	p
}

fn base1(name: &str) -> (Case1, Witness1) {
	let (public, w) = vector1(name);
	(Case1 { raw: w.raw(&public), public }, w)
}

fn rebuilt(name: &str, change: impl FnOnce(&mut Witness1)) -> (Case1, Witness1) {
	let (template, mut w) = vector1(name);
	change(&mut w);
	let public = public_for(&w, &template);
	(Case1 { raw: w.raw(&public), public }, w)
}

/// The faulty instance of a group and its native label (`None`: the fault is in the witness
/// words and has no form in the decoded witness).
fn fault1(g: G) -> (Case1, Option<Witness1>, &'static str) {
	let (_, w0) = vector1(NOTE_DUMMY);
	assert_eq!((w0.base.spends[0].dummy, w0.base.spends[1].dummy), (0, 1));
	let (c, w, label): (Case1, Option<Witness1>, &str) = match g {
		G::Mode => {
			let (mut c, w) = base1(NOTE_DUMMY);
			c.public.auth_mode = 0;
			(c, Some(w), "P8")
		}
		G::DummyBit => {
			let (mut c, mut w) = base1(NOTE_DUMMY);
			c.raw.base.spends[0].dummy = 2;
			w.base.spends[0].dummy = 2;
			(c, Some(w), "C1")
		}
		G::PosRange => {
			let (mut c, mut w) = base1(NOTE_DUMMY);
			c.raw.base.spends[0].pos |= 1 << 40;
			w.base.spends[0].pos |= 1 << 40;
			(c, Some(w), "C2")
		}
		G::RPosRange => {
			let (mut c, mut w) = base1(NOTE_DUMMY);
			c.raw.reg[0].rpos |= 1 << 40;
			w.reg[0].rpos |= 1 << 40;
			(c, Some(w), "C2")
		}
		G::DummyValue => {
			let (mut c, mut w) = base1(NOTE_DUMMY);
			w.base.spends[1].v = 1;
			c.public.fee += 1;
			c.raw = w.raw(&c.public);
			(c, Some(w), "C3.2")
		}
		G::NfDummy => {
			let (mut c, _) = base1(NOTE_DUMMY);
			c.raw.base.spends[1].dx[0] ^= 1;
			(c, None, "C3.2")
		}
		G::NfReal => {
			let (mut c, w) = base1(DUMMY_NOTE);
			c.public.nf[1][0] ^= 1;
			(c, Some(w), "C4.2")
		}
		G::PathChild => {
			let (mut c, _) = base1(NOTE_DUMMY);
			c.raw.base.spends[0].pos ^= 1 << 8;
			(c, None, "C5.1")
		}
		G::Root => {
			let (mut c, w) = base1(NOTE_DUMMY);
			c.public.anchor_root[47] ^= 1;
			(c, Some(w), "C5.1")
		}
		G::OutputCm => {
			let (mut c, w) = base1(NOTE_DUMMY);
			c.public.cm[1][47] ^= 1;
			(c, Some(w), "C6.2")
		}
		G::BalanceLow => {
			let (mut c, w) = base1(NOTE_DUMMY);
			c.public.fee += 1;
			(c, Some(w), "C7")
		}
		G::BalanceCarry => {
			let (mut c, w) = base1(NOTE_DUMMY);
			c.public.fee += 1 << 63;
			c.public.vb_out += 1 << 63;
			(c, Some(w), "C7")
		}
		G::HWidth => {
			let (mut c, _) = base1(NOTE_DUMMY);
			c.raw.base.h[0] |= 1 << 15;
			(c, None, "C8")
		}
		G::HMax => {
			let t = (0..512).find(|&t| w0.base.h[t] < 4095).unwrap();
			let (c, w) = rebuilt(NOTE_DUMMY, |w| w.base.h[t] += 12289);
			(c, Some(w), "C8")
		}
		G::RecoveryKey => {
			// Another rk under the same rkh; its tag stays inside the vector's leaf (0, 2^256 - 1).
			assert_eq!((w0.reg[0].lo, w0.reg[0].hi), ([0u8; 32], [0xffu8; 32]));
			let (mut c, mut w) = base1(NOTE_DUMMY);
			w.reg[0].rk[0] ^= 1;
			c.raw = w.raw(&c.public);
			(c, Some(w), "C10.1")
		}
		G::RegLow => {
			let tag = m1::exit_tag(&n4::framed48(id::NKC, &w0.base.spends[0].nk), &w0.reg[0].rk);
			let (c, w) = rebuilt(NOTE_DUMMY, |w| w.reg[0].lo = tag);
			(c, Some(w), "C11.1")
		}
		G::RegHigh => {
			let tag = m1::exit_tag(&n4::framed48(id::NKC, &w0.base.spends[0].nk), &w0.reg[0].rk);
			let (c, w) = rebuilt(NOTE_DUMMY, |w| w.reg[0].hi = tag);
			(c, Some(w), "C11.1")
		}
		G::RegRoot => {
			// Byte 47 of P9: the sixth word of the 48-byte registry root.
			let (mut c, w) = base1(NOTE_DUMMY);
			c.public.reg_root[47] ^= 1;
			(c, Some(w), "C11.1")
		}
	};
	(c, w, label)
}

#[test]
fn every_mode1_group_of_the_04_statement_is_live() {
	let real = s1::build(false);
	let mut shown = Vec::new();
	for &g in G::ALL {
		let (case, w, label) = fault1(g);
		let err = w1::fill(&real, &case.public, &case.raw).expect_err(&format!("{g:?}: statement accepts the faulty witness"));
		let msg = err.0.join("\n");
		assert!(msg.contains(&format!(".{g:?}:")), "{g:?}: refused for another reason: {msg}");
		for &other in G::ALL {
			assert!(other == g || !msg.contains(&format!(".{other:?}:")), "{g:?}: {other:?} also fails: {msg}");
		}
		if let Some(w) = w {
			if label == "P8" {
				assert_eq!(case.public.precheck(1), Err("P8"));
			} else {
				assert_eq!(w.check(&case.public), Err(label.to_string()), "{g:?}: native label");
			}
		}
		let mutant = s1::build_with(false, Mask::of(&[g]));
		let (values, verdict) = w1::fill_unchecked(&mutant, &case.public, &case.raw);
		verdict.unwrap_or_else(|e| panic!("{g:?}: mutant refuses: {e:?}"));
		proves(mutant.circuit.constraint_system(), &values, &case.public, &format!("{g:?}"));
		shown.push(g);
	}
	println!("0.4 mode-1 groups live: {} of {}: {shown:?}", shown.len(), G::ALL.len());
	assert_eq!(shown.len(), 18);
}

/// Every level of the 48-byte registry path reads its own bit of `rpos`.
#[test]
fn registry_path_reads_every_bit_of_rpos_04() {
	let st = s1::build(false);
	let mut n = 0;
	for rpos in [0u64, (1 << 40) - 1, 0x55_5555_5555, 0xaa_aaaa_aaaa, 0x12_3456_789a] {
		let (case, w) = rebuilt(NOTE_DUMMY, |w| {
			w.reg[0].rpos = rpos;
			let mut x = [rpos as u8; 48];
			for l in 0..REG_DEPTH {
				x = n4::framed48(0x7d, &x);
				w.reg[0].rpath[l] = x;
			}
		});
		assert_eq!(w.check(&case.public), Ok(()));
		w1::fill(&st, &case.public, &case.raw).unwrap_or_else(|e| panic!("rpos {rpos:#x}: {e:?}"));
		for bit in 0..REG_DEPTH {
			let mut raw = case.raw.clone();
			raw.reg[0].rpos ^= 1 << bit;
			let msg = w1::fill(&st, &case.public, &raw).expect_err("flipped bit accepted").0.join("\n");
			assert!(msg.contains(".RegRoot:"), "bit {bit}: {msg}");
			n += 1;
		}
	}
	assert_eq!(n, 5 * REG_DEPTH);
}
