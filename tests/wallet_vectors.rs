//! The pinned statement vectors (yugen-spec 8d298f0, specification 0.3) against the circuit.

mod common;

use std::collections::BTreeMap;

use binius_frontend::CircuitStat;
use serde_json::Value;
use yugen_proof_b2::{
	prove::{PlainLeaf, VerifyError, WALLET_MODE0, ZkLeaf, verify_wallet_plain, verify_wallet_zk},
	statement::{self, Statement},
	witness::{Public, Witness, fill, fill_unchecked},
};

fn mode0(vectors: &[Value]) -> Vec<&Value> {
	vectors.iter().filter(|v| v["public"]["auth_mode"] == 0).collect()
}

fn by_name<'a>(vectors: &'a [Value], name: &str) -> &'a Value {
	vectors.iter().find(|v| v["name"] == name).unwrap_or_else(|| panic!("no vector {name}"))
}

fn decode(v: &Value) -> (Public, Witness) {
	(Public::from_json(&v["public"]).unwrap(), Witness::from_json(&v["witness"]).unwrap())
}

#[test]
fn valid_vectors_prove_and_verify() {
	let st = statement::build(None);
	let s = CircuitStat::collect(&st.circuit);
	println!(
		"STAT wallet/mode0: AND {} IMUL {} BMUL {} ZERO {} const {} inout {} witness {} internal {}",
		s.n_and_constraints, s.n_imul_constraints, s.n_bmul_constraints, s.n_zero_constraints,
		s.n_const, s.n_inout, s.n_witness, s.n_internal
	);
	assert_eq!((s.n_imul_constraints, s.n_bmul_constraints), (0, 0), "AND and ZERO rows only");
	let cs = st.circuit.constraint_system();
	let plain = PlainLeaf::setup(WALLET_MODE0, cs, 3);
	let zk = ZkLeaf::setup(WALLET_MODE0, cs, 3);
	let vectors = common::load("statement");
	assert_eq!(vectors.len(), 131);
	let mut n = 0;
	for v in mode0(&vectors).into_iter().filter(|v| v["expect"] == "ok") {
		let name = v["name"].as_str().unwrap();
		let (public, witness) = decode(v);
		assert_eq!(public.precheck(0), Ok(()), "{name}");
		let values = fill(&st, &public, &witness.raw(&public)).unwrap_or_else(|e| panic!("{name}: {e:?}"));
		let mut other_fee = public.clone();
		other_fee.fee ^= 1;
		let mut other_reg = public.clone();
		other_reg.reg_root[31] ^= 0x80;

		let proof = plain.prove(&values);
		verify_wallet_plain(&plain, 0, &public, &proof).unwrap_or_else(|e| panic!("{name}: {e:?}"));
		assert!(matches!(verify_wallet_plain(&plain, 0, &other_fee, &proof), Err(VerifyError::Proof(_))));
		assert!(matches!(verify_wallet_plain(&plain, 0, &other_reg, &proof), Err(VerifyError::Proof(_))));

		let zproof = zk.prove(&values);
		verify_wallet_zk(&zk, 0, &public, &zproof).unwrap_or_else(|e| panic!("{name}: {e:?}"));
		assert!(matches!(verify_wallet_zk(&zk, 0, &other_fee, &zproof), Err(VerifyError::Proof(_))));
		assert!(matches!(verify_wallet_zk(&zk, 0, &other_reg, &zproof), Err(VerifyError::Proof(_))));
		// A plain proof is not a zero-knowledge proof and the reverse.
		assert!(verify_wallet_zk(&zk, 0, &public, &proof).is_err());
		assert!(verify_wallet_plain(&plain, 0, &public, &zproof).is_err());
		n += 1;
	}
	assert_eq!(n, 13, "valid mode-0 vectors");
	println!("valid mode-0 vectors proven and verified, plain and zero-knowledge: {n}");
}

/// Every negative mode-0 vector is refused: by the decoder (no encoding), by a precheck, or by
/// the constraints at witness level; one vector per label is also refused through the prover.
#[test]
fn negative_vectors_are_refused() {
	let st = statement::build(None);
	let plain = PlainLeaf::setup(WALLET_MODE0, st.circuit.constraint_system(), 3);
	let vectors = common::load("statement");
	let (mut by_decoder, mut by_precheck, mut by_witness, mut by_proof) = (0, 0, 0, 0);
	let mut proof_labels: BTreeMap<String, &str> = BTreeMap::new();
	for v in mode0(&vectors).into_iter().filter(|v| v["expect"] != "ok") {
		let name = v["name"].as_str().unwrap();
		let expect = v["expect"].as_str().unwrap();
		let public = Public::from_json(&v["public"]).unwrap();
		let witness = match Witness::from_json(&v["witness"]) {
			Ok(w) => w,
			Err(e) => {
				// SPEC-66: only a representation-layer vector may lack an encoding.
				assert_eq!(v["layer"], "representation", "{name}: {e:?}");
				by_decoder += 1;
				continue;
			}
		};
		if expect == "C0" {
			assert_eq!(v["layer"], "precheck");
			assert_eq!(public.precheck(0), Err("C0"), "{name}");
			by_precheck += 1;
			continue;
		}
		assert_eq!(public.precheck(0), Ok(()), "{name}");
		let (values, verdict) = fill_unchecked(&st, &public, &witness.raw(&public));
		assert!(verdict.is_err(), "{name} ({expect}) satisfies the statement");
		by_witness += 1;
		if !proof_labels.contains_key(expect) {
			proof_labels.insert(expect.to_string(), name);
			refused_by_proof(&st, &plain, &public, values, name);
			by_proof += 1;
		}
	}
	println!(
		"negative mode-0 vectors: {by_decoder} without encoding, {by_precheck} by precheck, \
		 {by_witness} at witness level, of which {by_proof} also by a proof attempt: {proof_labels:?}"
	);
	assert_eq!(by_decoder + by_precheck + by_witness, 75);
	assert_eq!((by_decoder, by_precheck), (5, 1));
	// Vectors of other modes: PC-1 refuses them where mode 0 is in force.
	let mut other = 0;
	for v in vectors.iter().filter(|v| v["public"]["auth_mode"] != 0) {
		if let Ok(public) = Public::from_json(&v["public"]) {
			assert_eq!(public.precheck(0), Err("P8"), "{}", v["name"]);
		}
		other += 1;
	}
	assert_eq!(other, 43);
}

fn refused_by_proof(_st: &Statement, plain: &PlainLeaf, public: &Public, values: binius_core::constraint_system::ValueVec, name: &str) {
	// The prover may refuse the vector itself; if it emits bytes, they must not verify.
	let attempt = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| plain.try_prove(&values)));
	if let Ok(Ok(proof)) = attempt {
		assert!(verify_wallet_plain(plain, 0, public, &proof).is_err(), "{name}: proof of a false statement verified");
	}
}

#[test]
fn prechecks() {
	let st = statement::build(None);
	let plain = PlainLeaf::setup(WALLET_MODE0, st.circuit.constraint_system(), 3);
	let statements = common::load("statement");
	let entries = common::load("prechecks");
	assert_eq!(entries.len(), 15);
	let (mut run, mut mode1_accept) = (0, 0);
	for e in &entries {
		let name = e["name"].as_str().unwrap();
		let consensus = e["consensus_auth_mode"].as_u64().unwrap();
		let expect = e["expect"].as_str().unwrap();
		let public = Public::from_json(&e["public"]).unwrap();
		let pre = public.precheck(consensus);
		match expect {
			"accept" => assert_eq!(pre, Ok(()), "{name}"),
			label => assert_eq!(pre, Err(label), "{name}"),
		}
		let sv = by_name(&statements, e["statement_vector"].as_str().unwrap());
		assert_eq!(Public::from_json(&sv["public"]).unwrap(), public, "{name}: public inputs");
		if public.auth_mode != 0 {
			// The proof would be of the mode-1 circuit, which this repository does not build.
			if expect == "accept" {
				mode1_accept += 1;
			}
			continue;
		}
		// A mode-0 instance: make the proof and run the whole leaf verifier.
		let witness = Witness::from_json(&sv["witness"]).unwrap();
		let res = fill(&st, &public, &witness.raw(&public));
		assert_eq!(res.is_ok(), e["leaf_constraints_hold"].as_bool().unwrap(), "{name}");
		let Ok(values) = res else { continue };
		let proof = plain.prove(&values);
		let verdict = verify_wallet_plain(&plain, consensus, &public, &proof);
		match expect {
			"accept" => verdict.unwrap_or_else(|e| panic!("{name}: {e:?}")),
			label => {
				assert!(matches!(verdict, Err(VerifyError::Precheck(l)) if l == label), "{name}");
				// The leaf constraints hold: without the precheck the proof verifies. This is
				// why every verifier of a leaf proof, a bundle circuit included, makes it.
				let words: Vec<_> = public.words().into_iter().map(binius_core::word::Word::from_u64).collect();
				plain.verify_words(&words, &proof).unwrap();
			}
		}
		run += 1;
	}
	println!("prechecks: 15 entries; {run} with a mode-0 proof; {mode1_accept} accept entries of mode 1 not proven (no mode-1 circuit)");
	assert_eq!((run, mode1_accept), (11, 1));
}
