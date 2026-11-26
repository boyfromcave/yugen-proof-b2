//! The pinned statement vectors of mode 1 (yugen-spec 01058da, specification 0.3.2) against the
//! mode-1 circuit (`statement1`), and the two modes against each other.

mod common;

use std::collections::BTreeMap;

use binius_core::word::Word;
use binius_frontend::CircuitStat;
use serde_json::Value;
use yugen_proof_b2::{
	prove::{PlainLeaf, VerifyError, WALLET_MODE0, WALLET_MODE1, ZkLeaf, verify_wallet_plain, verify_wallet1_plain, verify_wallet1_zk},
	statement, statement1,
	witness::{Public, Witness, fill},
	witness1::{Witness1, fill1, fill1_unchecked},
};

fn mode1(vectors: &[Value]) -> Vec<&Value> {
	vectors.iter().filter(|v| v["public"]["auth_mode"] == 1).collect()
}

fn by_name<'a>(vectors: &'a [Value], name: &str) -> &'a Value {
	vectors.iter().find(|v| v["name"] == name).unwrap_or_else(|| panic!("no vector {name}"))
}

fn words(p: &Public) -> Vec<Word> {
	p.words().into_iter().map(Word::from_u64).collect()
}

#[test]
fn valid_mode1_vectors_prove_and_verify() {
	let st = statement1::build(None);
	let s = CircuitStat::collect(&st.circuit);
	println!(
		"STAT wallet/mode1: AND {} IMUL {} BMUL {} ZERO {} const {} inout {} witness {} internal {}",
		s.n_and_constraints, s.n_imul_constraints, s.n_bmul_constraints, s.n_zero_constraints,
		s.n_const, s.n_inout, s.n_witness, s.n_internal
	);
	assert_eq!((s.n_imul_constraints, s.n_bmul_constraints), (0, 0), "AND and ZERO rows only");
	assert_eq!(s.n_inout, 36);
	// Within 2^17, as the mode-0 leaf.
	assert!(s.n_and_constraints <= 1 << 17 && s.n_witness + s.n_internal <= 1 << 17);
	let cs = st.circuit.constraint_system();
	let plain = PlainLeaf::setup(WALLET_MODE1, cs, 3);
	let zk = ZkLeaf::setup(WALLET_MODE1, cs, 3);
	let vectors = common::load("statement");
	assert_eq!(vectors.len(), 131);
	let mut n = 0;
	for v in mode1(&vectors).into_iter().filter(|v| v["expect"] == "ok") {
		let name = v["name"].as_str().unwrap();
		let public = Public::from_json(&v["public"]).unwrap();
		let witness = Witness1::from_json(&v["witness"]).unwrap();
		assert_eq!(public.precheck(1), Ok(()), "{name}");
		// The native definitions agree with the vector before the circuit is asked.
		assert_eq!(witness.check(&public), Ok(()), "{name}");
		assert_eq!(witness.public_for(&public), public, "{name}");
		let values = fill1(&st, &public, &witness.raw()).unwrap_or_else(|e| panic!("{name}: {e:?}"));
		let mut other_fee = public.clone();
		other_fee.fee ^= 1;
		let mut other_reg = public.clone();
		other_reg.reg_root[31] ^= 0x80;
		// `m` is not read in mode 1; the transcript binds it.
		let mut other_m = public.clone();
		other_m.m[63] ^= 0x80;

		let proof = plain.prove(&values);
		verify_wallet1_plain(&plain, 1, &public, &proof).unwrap_or_else(|e| panic!("{name}: {e:?}"));
		let zproof = zk.prove(&values);
		verify_wallet1_zk(&zk, 1, &public, &zproof).unwrap_or_else(|e| panic!("{name}: {e:?}"));
		for other in [&other_fee, &other_reg, &other_m] {
			assert!(matches!(verify_wallet1_plain(&plain, 1, other, &proof), Err(VerifyError::Proof(_))), "{name}");
			assert!(matches!(verify_wallet1_zk(&zk, 1, other, &zproof), Err(VerifyError::Proof(_))), "{name}");
		}
		// A plain proof is not a zero-knowledge proof and the reverse.
		assert!(verify_wallet1_zk(&zk, 1, &public, &proof).is_err());
		assert!(verify_wallet1_plain(&plain, 1, &public, &zproof).is_err());
		// Where mode 0 is in force the same proof is refused by PC-1.
		assert!(matches!(verify_wallet1_plain(&plain, 0, &public, &proof), Err(VerifyError::Precheck("P8"))));
		n += 1;
	}
	assert_eq!(n, 6, "valid mode-1 vectors");
	println!("valid mode-1 vectors proven and verified, plain and zero-knowledge: {n}");
}

/// Every negative mode-1 vector is refused: by the decoder (no encoding), by a precheck, or by
/// the constraints at witness level, where the native evaluation names the vector's own label;
/// one vector per label is also refused through the prover.
#[test]
fn negative_mode1_vectors_are_refused() {
	let st = statement1::build(None);
	let plain = PlainLeaf::setup(WALLET_MODE1, st.circuit.constraint_system(), 3);
	let vectors = common::load("statement");
	let (mut by_decoder, mut by_precheck, mut by_witness, mut by_proof) = (0, 0, 0, 0);
	let mut proof_labels: BTreeMap<String, &str> = BTreeMap::new();
	let mut routes: Vec<(String, &str)> = Vec::new();
	for v in mode1(&vectors).into_iter().filter(|v| v["expect"] != "ok") {
		let name = v["name"].as_str().unwrap();
		let expect = v["expect"].as_str().unwrap();
		let public = Public::from_json(&v["public"]).unwrap();
		let witness = match Witness1::from_json(&v["witness"]) {
			Ok(w) => w,
			Err(e) => {
				// SPEC-66: only a representation-layer vector may lack an encoding.
				assert_eq!(v["layer"], "representation", "{name}: {e:?}");
				println!("no encoding: {name} ({expect}): {e:?}");
				by_decoder += 1;
				continue;
			}
		};
		if expect == "C0" {
			assert_eq!(v["layer"], "precheck");
			assert_eq!(public.precheck(1), Err("C0"), "{name}");
			by_precheck += 1;
			continue;
		}
		assert_eq!(public.precheck(1), Ok(()), "{name}");
		assert_eq!(witness.check(&public), Err(expect.to_string()), "{name}: label of the native evaluation");
		let (values, verdict) = fill1_unchecked(&st, &public, &witness.raw());
		assert!(verdict.is_err(), "{name} ({expect}) satisfies the statement");
		by_witness += 1;
		if !proof_labels.contains_key(expect) {
			proof_labels.insert(expect.to_string(), name);
			// The prover may refuse the vector itself; if it emits bytes, they must not verify.
			let attempt = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| plain.try_prove(&values)));
			let route = match attempt {
				Ok(Ok(proof)) => {
					let verdict = verify_wallet1_plain(&plain, 1, &public, &proof);
					assert!(matches!(verdict, Err(VerifyError::Proof(_))), "{name}: proof of a false statement verified");
					"proof emitted, refused by the verifier"
				}
				Ok(Err(_)) => "prover returned an error",
				Err(_) => "prover panicked",
			};
			routes.push((expect.to_string(), route));
			by_proof += 1;
		}
	}
	println!(
		"negative mode-1 vectors: {by_decoder} without encoding, {by_precheck} by precheck, \
		 {by_witness} at witness level, of which {by_proof} also by a proof attempt: {proof_labels:?}"
	);
	println!("proof attempts by route: {routes:?}");
	assert_eq!(by_decoder + by_precheck + by_witness, 36);
	assert_eq!((by_decoder, by_precheck, by_witness, by_proof), (2, 1, 33, 16));
	// Vectors of other modes: PC-1 refuses them where mode 1 is in force.
	let mut other = 0;
	for v in vectors.iter().filter(|v| v["public"]["auth_mode"] != 1) {
		if let Ok(public) = Public::from_json(&v["public"]) {
			assert_eq!(public.precheck(1), Err("P8"), "{}", v["name"]);
		}
		other += 1;
	}
	assert_eq!(other, 89);
}

/// `prechecks.json`: every entry's verdict, and for every entry whose public inputs are of
/// mode 1 a proof of the mode-1 circuit run through the whole leaf verifier.
#[test]
fn prechecks_mode1() {
	let st = statement1::build(None);
	let plain = PlainLeaf::setup(WALLET_MODE1, st.circuit.constraint_system(), 3);
	let statements = common::load("statement");
	let entries = common::load("prechecks");
	assert_eq!(entries.len(), 15);
	let mut run = Vec::new();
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
		if public.auth_mode != 1 {
			// A mode-0 instance (tests/wallet_vectors.rs proves those) or `auth-mode-2`. Where
			// mode 1 is in force the mode-1 verifier refuses it before any proof is read.
			if consensus == 1 {
				assert!(matches!(verify_wallet1_plain(&plain, consensus, &public, &[]), Err(VerifyError::Precheck("P8"))), "{name}");
			}
			continue;
		}
		let witness = Witness1::from_json(&sv["witness"]).unwrap();
		let res = fill1(&st, &public, &witness.raw());
		assert_eq!(res.is_ok(), e["leaf_constraints_hold"].as_bool().unwrap(), "{name}");
		assert_eq!(witness.check(&public).is_ok(), res.is_ok(), "{name}");
		let values = res.unwrap_or_else(|e| panic!("{name}: {e:?}"));
		let proof = plain.prove(&values);
		let verdict = verify_wallet1_plain(&plain, consensus, &public, &proof);
		match expect {
			"accept" => verdict.unwrap_or_else(|e| panic!("{name}: {e:?}")),
			label => {
				assert!(matches!(verdict, Err(VerifyError::Precheck(l)) if l == label), "{name}");
				// The leaf constraints hold: without the precheck the proof verifies.
				plain.verify_words(&words(&public), &proof).unwrap();
			}
		}
		run.push((name, expect));
	}
	println!("prechecks: 15 entries, every verdict matches; with a mode-1 proof: {run:?}");
	assert_eq!(
		run,
		[
			("valid-shape-6", "accept"),
			("same-note-spent-twice-recovery", "C0"),
			("mode-1-proof-where-consensus-is-mode-0", "P8"),
		]
	);
}

/// A mode-0 proof is not a mode-1 proof and the reverse: the circuits differ and so do the
/// statement identifiers. The verifiers are called on the proof directly, without PC-1.
#[test]
fn a_proof_of_one_mode_is_not_a_proof_of_the_other() {
	let vectors = common::load("statement");
	let st0 = statement::build(None);
	let st1 = statement1::build(None);
	let (cs0, cs1) = (st0.circuit.constraint_system(), st1.circuit.constraint_system());
	let leaf0 = PlainLeaf::setup(WALLET_MODE0, cs0, 3);
	let leaf1 = PlainLeaf::setup(WALLET_MODE1, cs1, 3);
	assert_ne!(leaf0.id.cs_digest, leaf1.id.cs_digest);
	assert_ne!(leaf0.id.bytes(), leaf1.id.bytes());

	let v0 = by_name(&vectors, "valid-shape-1");
	let p0 = Public::from_json(&v0["public"]).unwrap();
	let values0 = fill(&st0, &p0, &Witness::from_json(&v0["witness"]).unwrap().raw(&p0)).unwrap();
	let proof0 = leaf0.prove(&values0);
	verify_wallet_plain(&leaf0, 0, &p0, &proof0).unwrap();

	let v1 = by_name(&vectors, "valid-shape-6");
	let p1 = Public::from_json(&v1["public"]).unwrap();
	let values1 = fill1(&st1, &p1, &Witness1::from_json(&v1["witness"]).unwrap().raw()).unwrap();
	let proof1 = leaf1.prove(&values1);
	verify_wallet1_plain(&leaf1, 1, &p1, &proof1).unwrap();

	// The proof of one mode under the verifier of the other, with its own public words and with
	// the mode word changed to the verifier's.
	let mut p0_as_1 = p0.clone();
	p0_as_1.auth_mode = 1;
	let mut p1_as_0 = p1.clone();
	p1_as_0.auth_mode = 0;
	for p in [&p0, &p0_as_1] {
		assert!(leaf1.verify_words(&words(p), &proof0).is_err(), "mode-0 proof verified as mode 1");
	}
	for p in [&p1, &p1_as_0] {
		assert!(leaf0.verify_words(&words(p), &proof1).is_err(), "mode-1 proof verified as mode 0");
	}
	// The name alone separates them: each circuit under the other's statement name.
	let leaf1_named0 = PlainLeaf::setup(WALLET_MODE0, cs1, 3);
	let leaf0_named1 = PlainLeaf::setup(WALLET_MODE1, cs0, 3);
	assert!(leaf1_named0.verify_words(&words(&p1), &proof1).is_err());
	assert!(leaf0_named1.verify_words(&words(&p0), &proof0).is_err());
	// And the whole verifiers refuse by PC-1 where the other mode is in force.
	assert!(matches!(verify_wallet_plain(&leaf0, 1, &p0, &proof0), Err(VerifyError::Precheck("P8"))));
	assert!(matches!(verify_wallet1_plain(&leaf1, 0, &p1, &proof1), Err(VerifyError::Precheck("P8"))));

	// The same pair with zero knowledge.
	let zk0 = ZkLeaf::setup(WALLET_MODE0, cs0, 3);
	let zk1 = ZkLeaf::setup(WALLET_MODE1, cs1, 3);
	let (z0, z1) = (zk0.prove(&values0), zk1.prove(&values1));
	zk0.verify_words(&words(&p0), &z0).unwrap();
	zk1.verify_words(&words(&p1), &z1).unwrap();
	for p in [&p0, &p0_as_1] {
		assert!(zk1.verify_words(&words(p), &z0).is_err(), "mode-0 zero-knowledge proof verified as mode 1");
	}
	for p in [&p1, &p1_as_0] {
		assert!(zk0.verify_words(&words(p), &z1).is_err(), "mode-1 zero-knowledge proof verified as mode 0");
	}
}
