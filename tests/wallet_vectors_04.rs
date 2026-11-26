//! The statement vectors of yugen-spec 0.4.5 (`vectors/0.4.5/`, tag spec-0.4.5, 228b2f5) against
//! the 0.4 mode-0 circuit (`statement04.rs`, tree shape T1).

use std::collections::BTreeMap;

use binius_core::word::Word;
use binius_frontend::CircuitStat;
use serde_json::Value;
use yugen_proof_b2::{
	native::{self as nat, id},
	native04 as n4,
	prove::{PlainLeaf, ZkLeaf},
	statement04,
	witness04::{Public, Witness, fill, fill_unchecked},
};

const CIRCUIT: &str = "wallet/mode0/0.4";

fn load(name: &str) -> Vec<Value> {
	let path = format!("{}/vectors/0.4.5/{name}.json", env!("CARGO_MANIFEST_DIR"));
	let v: Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
	assert_eq!(v["spec_version"], "0.4");
	v["vectors"].as_array().unwrap().clone()
}

fn mode0(vectors: &[Value]) -> Vec<&Value> {
	vectors.iter().filter(|v| v["public"]["auth_mode"] == 0).collect()
}

fn words(p: &Public) -> Vec<Word> {
	p.words().into_iter().map(Word::from_u64).collect()
}

/// The native definitions reproduce every valid vector's public inputs (so `native04` is the
/// specification's 0.4 hashing, independently of the circuit).
#[test]
fn native_definitions_reproduce_valid_vectors() {
	let mut n = 0;
	for v in mode0(&load("statement")).into_iter().filter(|v| v["expect"] == "ok") {
		let name = v["name"].as_str().unwrap();
		let p = Public::from_json(&v["public"]).unwrap();
		let w = Witness::from_json(&v["witness"]).unwrap();
		for (i, s) in w.spends.iter().enumerate() {
			if s.dummy == 1 {
				assert_eq!(n4::framed32(id::NF_DUMMY, &s.dx), p.nf[i], "{name}");
				continue;
			}
			let nkc = n4::framed48(id::NKC, &s.nk);
			let sig = nat::sig_d(&w.h, &s.salt);
			let auth = n4::framed32(id::AUTH, &[s.rkh, sig].concat());
			let cm = n4::cm(s.v, &auth, &nkc, &s.rho, &s.rcm);
			assert_eq!(n4::framed32(id::NF, &[&s.nk[..], &s.rho, &cm].concat()), p.nf[i], "{name}: nf");
			let (_, root) = n4::tree_children(&n4::framed48(id::LEAF, &cm), s.pos, &s.path);
			assert_eq!(root, p.anchor_root, "{name}: root");
		}
		for (j, o) in w.outputs.iter().enumerate() {
			let rho = n4::framed48(id::RHO, &[&p.nf[0][..], &[j as u8 + 1]].concat());
			assert_eq!(n4::cm(o.w, &o.auth, &o.nkc, &rho, &o.rcm), p.cm[j], "{name}: cm");
		}
		n += 1;
	}
	assert_eq!(n, 13);
}

#[test]
fn valid_vectors_prove_and_verify() {
	let st = statement04::build(None);
	let s = CircuitStat::collect(&st.circuit);
	println!(
		"STAT wallet/mode0/0.4: AND {} IMUL {} BMUL {} ZERO {} const {} inout {} witness {} internal {}",
		s.n_and_constraints, s.n_imul_constraints, s.n_bmul_constraints, s.n_zero_constraints, s.n_const, s.n_inout, s.n_witness, s.n_internal
	);
	assert_eq!(s.n_inout as usize, statement04::N_PUBLIC);
	let cs = st.circuit.constraint_system();
	let plain = PlainLeaf::setup(CIRCUIT, cs, 3);
	let zk = ZkLeaf::setup(CIRCUIT, cs, 3);
	let mut n = 0;
	for v in mode0(&load("statement")).into_iter().filter(|v| v["expect"] == "ok") {
		let name = v["name"].as_str().unwrap();
		let p = Public::from_json(&v["public"]).unwrap();
		let w = Witness::from_json(&v["witness"]).unwrap();
		assert_eq!(p.precheck(0), Ok(()), "{name}");
		let values = fill(&st, &p, &w.raw(&p)).unwrap_or_else(|e| panic!("{name}: {e:?}"));
		// A change in byte 47 of P1 or byte 32 of P9 (the words a 32-byte circuit would not hold).
		let mut q47 = p.clone();
		q47.anchor_root[47] ^= 1;
		let mut q32 = p.clone();
		q32.reg_root[32] ^= 0x80;
		let proof = plain.prove(&values);
		plain.verify_words(&words(&p), &proof).unwrap_or_else(|e| panic!("{name}: {e:?}"));
		assert!(plain.verify_words(&words(&q47), &proof).is_err(), "{name}");
		assert!(plain.verify_words(&words(&q32), &proof).is_err(), "{name}");
		if n < 2 {
			let zproof = zk.prove(&values);
			zk.verify_words(&words(&p), &zproof).unwrap_or_else(|e| panic!("{name}: {e:?}"));
			assert!(zk.verify_words(&words(&q47), &zproof).is_err(), "{name}");
		}
		n += 1;
	}
	assert_eq!(n, 13);
}

/// Every negative mode-0 vector is refused: by the decoder, a precheck, or the constraints.
#[test]
fn negative_vectors_are_refused() {
	let st = statement04::build(None);
	let all = load("statement");
	let mut by: BTreeMap<&str, usize> = BTreeMap::new();
	for v in mode0(&all).into_iter().filter(|v| v["expect"] != "ok") {
		let name = v["name"].as_str().unwrap();
		let expect = v["expect"].as_str().unwrap();
		let p = Public::from_json(&v["public"]).unwrap();
		let Ok(w) = Witness::from_json(&v["witness"]) else {
			assert!(matches!(expect, "C2" | "C9.F3" | "C1" | "C8"), "{name} ({expect}) lacks an encoding");
			*by.entry("decoder").or_default() += 1;
			continue;
		};
		if p.precheck(0).is_err() {
			assert_eq!(expect, "C0", "{name}");
			*by.entry("precheck").or_default() += 1;
			continue;
		}
		let (_, verdict) = fill_unchecked(&st, &p, &w.raw(&p));
		assert!(verdict.is_err(), "{name} ({expect}) satisfies the 0.4 statement");
		*by.entry("constraints").or_default() += 1;
	}
	println!("negative mode-0 vectors refused: {by:?}");
	assert_eq!(by.values().sum::<usize>(), 97);
	// Other modes: PC-1 refuses them where mode 0 is in force.
	for v in all.iter().filter(|v| v["public"]["auth_mode"] != 0) {
		if let Ok(p) = Public::from_json(&v["public"]) {
			assert_eq!(p.precheck(0), Err("P8"), "{}", v["name"]);
		}
	}
}

/// `prechecks.json` of 0.4.5 under PC-1 with one mode per scheme (SPEC-150) and PC-2.
#[test]
fn prechecks() {
	let st = statement04::build(None);
	let statements = load("statement");
	let (mut proven, mut seen) = (0, 0);
	for e in &load("prechecks") {
		let name = e["name"].as_str().unwrap();
		let expect = e["expect"].as_str().unwrap();
		let scheme = e["scheme"].as_u64().unwrap_or(1);
		let p = Public::from_json(&e["public"]).unwrap();
		let modes = [0, 1].map(|k| e["consensus_auth_modes"][k].as_u64());
		let pre = p.precheck_scheme(modes, scheme);
		match expect {
			"accept" => assert_eq!(pre, Ok(()), "{name}"),
			label => assert_eq!(pre, Err(label), "{name}"),
		}
		seen += 1;
		let sv = statements.iter().find(|v| v["name"] == e["statement_vector"]).unwrap();
		assert_eq!(Public::from_json(&sv["public"]).unwrap(), p, "{name}");
		if p.auth_mode != 0 {
			continue;
		}
		let w = Witness::from_json(&sv["witness"]).unwrap();
		let held = fill(&st, &p, &w.raw(&p)).is_ok();
		assert_eq!(held, e["leaf_constraints_hold"].as_bool().unwrap(), "{name}");
		proven += held as usize;
	}
	println!("prechecks 0.4.5: {seen} entries, {proven} mode-0 witnesses that satisfy the circuit");
	assert_eq!(seen, 23);
}
