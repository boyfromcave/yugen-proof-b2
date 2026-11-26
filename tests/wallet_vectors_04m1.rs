//! D-1: the statement vectors of yugen-spec 0.4 (`vectors/0.4.5/statement.json`, unchanged
//! through 0.4.9) against the 0.4 mode-1 circuit (`statement04m1.rs`), T1; and the T1b mode-1
//! vector (`statement_t1b.json`). Each negative vector is refused in its labelled component: the
//! native evaluation names the label, the full circuit refuses, and the circuit with that
//! label's constraint family masked out gives the same verdict as the native evaluation with that
//! family left out (so the refusal is the family's, unless the vector also breaks another one).

use std::collections::BTreeMap;

use binius_core::word::Word;
use binius_frontend::CircuitStat;
use serde_json::Value;
use yugen_proof_b2::{
	prove::{PlainLeaf, ZkLeaf},
	statement04m1::{self as s1, Mask},
	witness04::Public,
	witness04m1::{Witness1, fill, fill_unchecked},
};

const CIRCUIT: &str = "wallet/mode1/0.4";

fn load(name: &str) -> Vec<Value> {
	let path = format!("{}/vectors/0.4.5/{name}.json", env!("CARGO_MANIFEST_DIR"));
	let v: Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
	assert_eq!(v["spec_version"], "0.4");
	v["vectors"].as_array().unwrap().clone()
}

fn mode1(vectors: &[Value]) -> Vec<&Value> {
	vectors.iter().filter(|v| v["public"]["auth_mode"] == 1).collect()
}

fn words(p: &Public) -> Vec<Word> {
	p.words().into_iter().map(Word::from_u64).collect()
}

fn family(label: &str) -> &str {
	label.split('.').next().unwrap()
}

#[test]
fn valid_mode1_vectors_prove_and_verify() {
	let st = s1::build(false);
	let s = CircuitStat::collect(&st.circuit);
	println!(
		"STAT {CIRCUIT}: AND {} IMUL {} BMUL {} ZERO {} const {} inout {} witness {} internal {}",
		s.n_and_constraints, s.n_imul_constraints, s.n_bmul_constraints, s.n_zero_constraints, s.n_const, s.n_inout, s.n_witness, s.n_internal
	);
	assert_eq!(s.n_inout, 44);
	assert_eq!((s.n_imul_constraints, s.n_bmul_constraints), (0, 0));
	let cs = st.circuit.constraint_system();
	let plain = PlainLeaf::setup(CIRCUIT, cs, 3);
	let zk = ZkLeaf::setup(CIRCUIT, cs, 3);
	let mut n = 0;
	for v in mode1(&load("statement")).into_iter().filter(|v| v["expect"] == "ok") {
		let name = v["name"].as_str().unwrap();
		let p = Public::from_json(&v["public"]).unwrap();
		let w = Witness1::from_json(&v["witness"]).unwrap();
		assert_eq!(p.precheck(1), Ok(()), "{name}");
		assert_eq!(w.check(&p), Ok(()), "{name}: native");
		let values = fill(&st, &p, &w.raw(&p)).unwrap_or_else(|e| panic!("{name}: {e:?}"));
		// Byte 47 of P9 (the registry root's last word) and byte 63 of m.
		let mut q_reg = p.clone();
		q_reg.reg_root[47] ^= 1;
		let mut q_m = p.clone();
		q_m.m[63] ^= 0x80;
		let proof = plain.prove(&values);
		plain.verify_words(&words(&p), &proof).unwrap_or_else(|e| panic!("{name}: {e:?}"));
		assert!(plain.verify_words(&words(&q_reg), &proof).is_err(), "{name}");
		assert!(plain.verify_words(&words(&q_m), &proof).is_err(), "{name}");
		if n == 0 {
			let zproof = zk.prove(&values);
			zk.verify_words(&words(&p), &zproof).unwrap_or_else(|e| panic!("{name}: {e:?}"));
			assert!(zk.verify_words(&words(&q_reg), &zproof).is_err(), "{name}");
		}
		n += 1;
	}
	assert_eq!(n, 7);
}

#[test]
fn negative_mode1_vectors_are_refused_in_their_component() {
	let st = s1::build(false);
	let all = load("statement");
	let mut masked: BTreeMap<String, s1::Statement> = BTreeMap::new();
	let mut by: BTreeMap<String, usize> = BTreeMap::new();
	let mut also: Vec<String> = Vec::new();
	let mut n = 0;
	for v in mode1(&all).into_iter().filter(|v| v["expect"] != "ok") {
		n += 1;
		let name = v["name"].as_str().unwrap();
		let expect = v["expect"].as_str().unwrap();
		let p = Public::from_json(&v["public"]).unwrap();
		if expect == "C0" {
			assert_eq!(p.precheck(1), Err("C0"), "{name}");
			*by.entry("precheck C0".into()).or_default() += 1;
			continue;
		}
		assert_eq!(p.precheck(1), Ok(()), "{name}");
		let w = match Witness1::from_json(&v["witness"]) {
			Ok(w) => w,
			Err(e) => {
				assert_eq!(v["layer"], "representation", "{name}: {e:?}");
				*by.entry(format!("decoder {expect}")).or_default() += 1;
				continue;
			}
		};
		assert_eq!(w.check(&p), Err(expect.to_string()), "{name}: native label");
		let raw = w.raw(&p);
		let (_, verdict) = fill_unchecked(&st, &p, &raw);
		assert!(verdict.is_err(), "{name} ({expect}) satisfies the statement");
		let f = family(expect);
		let mst = masked.entry(f.to_string()).or_insert_with(|| s1::build_with(false, Mask::family(f)));
		let (_, mv) = fill_unchecked(mst, &p, &raw);
		let native = w.check_skipping(&p, &[f]);
		assert_eq!(mv.is_ok(), native.is_ok(), "{name}: masking {f}: circuit {mv:?}, native {native:?}");
		if let Err(second) = native {
			also.push(format!("{name}: {expect} then {second}"));
		}
		*by.entry(format!("circuit {f}")).or_default() += 1;
	}
	println!("negative mode-1 vectors: {by:?}");
	println!("vectors that also break a later family: {also:?}");
	assert_eq!(n, 58);
	assert_eq!(by.values().sum::<usize>(), 58);
}

/// `prechecks.json` of 0.4.5: the mode-1 entries' witnesses against the mode-1 circuit.
#[test]
fn prechecks_mode1() {
	let st = s1::build(false);
	let statements = load("statement");
	let mut seen = 0;
	for e in &load("prechecks") {
		let name = e["name"].as_str().unwrap();
		let p = Public::from_json(&e["public"]).unwrap();
		if p.auth_mode != 1 {
			continue;
		}
		let sv = statements.iter().find(|v| v["name"] == e["statement_vector"]).unwrap();
		let w = Witness1::from_json(&sv["witness"]).unwrap();
		let held = fill(&st, &p, &w.raw(&p)).is_ok();
		assert_eq!(held, e["leaf_constraints_hold"].as_bool().unwrap(), "{name}");
		seen += 1;
	}
	println!("prechecks with a mode-1 statement vector: {seen}");
	assert!(seen > 0);
}

/// The T1b mode-1 vector (`statement_t1b.json`) in the T1b mode-1 circuit; the T1 circuit's
/// shape refuses it.
#[test]
fn t1b_mode1_vector() {
	let st = s1::build(true);
	let all = {
		let path = format!("{}/vectors/0.4.5/statement_t1b.json", env!("CARGO_MANIFEST_DIR"));
		let v: Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
		v["vectors"].as_array().unwrap().clone()
	};
	let mut n = 0;
	for v in mode1(&all) {
		let name = v["name"].as_str().unwrap();
		let p = Public::from_json(&v["public"]).unwrap();
		let w = Witness1::from_json(&v["witness"]).unwrap();
		let expect = v["expect"].as_str().unwrap();
		assert_eq!(w.check(&p).err().as_deref().unwrap_or("ok"), expect, "{name}: native");
		let res = fill(&st, &p, &w.raw_tree(&p, true));
		assert_eq!(res.is_ok(), expect == "ok", "{name}");
		if let Ok(values) = res {
			let plain = PlainLeaf::setup("wallet/mode1/0.4/t1b", st.circuit.constraint_system(), 3);
			let proof = plain.prove(&values);
			plain.verify_words(&words(&p), &proof).unwrap();
		}
		n += 1;
	}
	assert_eq!(n, 1);
}
