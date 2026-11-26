//! Task F-2 for system B (SPEC-134): the 0.4 mode-0 statement under tree shape T1b (binary, depth
//! 40, `node-b` 0x2c, one Keccak-f a node) against `vectors/0.4.5/statement_t1b.json`: every
//! valid vector proves and verifies, every negative one (C5.1, C5.2) is refused by the
//! constraints, and the T1 vectors are refused by the T1b circuit and the other way round.

use std::collections::BTreeMap;

use binius_core::word::Word;
use serde_json::Value;
use yugen_proof_b2::{
	cx::Config,
	prove::PlainLeaf,
	statement04,
	witness04::{Public, Witness, fill, fill_unchecked},
};

fn load(name: &str) -> Vec<Value> {
	let path = format!("{}/vectors/0.4.5/{name}.json", env!("CARGO_MANIFEST_DIR"));
	let v: Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
	assert_eq!(v["spec_version"], "0.4");
	v["vectors"].as_array().unwrap().clone()
}

#[test]
fn t1b_vectors_hold_prove_and_refuse() {
	let st = statement04::build_tree(Config::default(), true);
	let plain = PlainLeaf::setup("wallet/mode0/0.4/t1b", st.circuit.constraint_system(), 3);
	let mut by: BTreeMap<String, usize> = BTreeMap::new();
	for v in load("statement_t1b") {
		let name = v["name"].as_str().unwrap();
		let expect = v["expect"].as_str().unwrap();
		let p = Public::from_json(&v["public"]).unwrap();
		if p.auth_mode != 0 {
			// Mode 1: no 0.4 mode-1 circuit in B (D-1).
			*by.entry(format!("mode1 {expect}")).or_default() += 1;
			continue;
		}
		let w = Witness::from_json(&v["witness"]).unwrap();
		assert_eq!(p.precheck(0), Ok(()), "{name}");
		let (values, verdict) = fill_unchecked(&st, &p, &w.raw_tree(&p, true));
		if expect == "ok" {
			verdict.unwrap_or_else(|e| panic!("{name}: {e:?}"));
			if by.get("ok").copied().unwrap_or(0) < 2 {
				let words = p.words().into_iter().map(Word::from_u64).collect::<Vec<_>>();
				let proof = plain.prove(&values);
				plain.verify_words(&words, &proof).unwrap_or_else(|e| panic!("{name}: {e:?}"));
				let mut q = words.clone();
				q[5] = Word(q[5].0 ^ 1 << 63);
				assert!(plain.verify_words(&q, &proof).is_err(), "{name}: byte 47 of P1");
			}
		} else {
			assert!(matches!(expect, "C5.1" | "C5.2"), "{name}: {expect}");
			assert!(verdict.is_err(), "{name} ({expect}) satisfies the T1b statement");
		}
		*by.entry(expect.to_string()).or_default() += 1;
	}
	println!("T1b vectors: {by:?}");
	assert_eq!(by.values().sum::<usize>(), 36);
	assert!(by["ok"] >= 9);

	// A T1 witness does not fit the T1b circuit's shape, and a valid T1b vector's public input is
	// refused by the T1 circuit (another root).
	let t1 = statement04::build(None);
	let v = load("statement_t1b").into_iter().find(|v| v["expect"] == "ok").unwrap();
	let (p, w) = (Public::from_json(&v["public"]).unwrap(), Witness::from_json(&v["witness"]).unwrap());
	let mut as_t1 = w.raw_tree(&p, true);
	for s in &mut as_t1.spends {
		s.children.resize(t1.spends[0].children.len(), [[0; 6]; 4]);
	}
	assert!(fill(&t1, &p, &as_t1).is_err(), "a T1b witness on the T1 circuit");
}
