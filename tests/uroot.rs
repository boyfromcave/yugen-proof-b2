//! The merge slot's kind choice and the native root checks as library code (`src/uroot.rs`;
//! guest-equivalence review G-1, G-2, tests RT-B1, RT-B5, RT-B6 in the form of the root rule,
//! RT-B7). The slot's recorded verifier around the kind choice and the real chain are
//! exercised by `recbench uplan`, `unode`, `ufinal` (section 17.2).
#![cfg(all(feature = "recursion", feature = "cat1"))]
// The fold needs 256-bit challenges (lemma rev 5): uniform nodes are built only with cat1 / cat1t.

use binius_core::word::Word;
use binius_field::Field;
use binius_frontend::{CircuitBuilder, Wire};
use binius_verifier::config::B128;
use yugen_proof_b2::{
	batch::Family,
	node::{LeafLayout, UNIFORM_FW, UNIFORM_K0, UNIFORM_KI, UNIFORM_KI0, UNIFORM_KM, Uniform},
	uroot::{RootRule, check_root, kind_choice},
};

const UNIFORM: Uniform = Uniform { leaf: LeafLayout { n_inner_vars: 9, n_r_x: 3, n_point: [2, 3, 4] }, n_wiring: 5 };

/// The kind subcircuit alone, over `UNIFORM_HEAD` public words standing for a child's head.
fn kind_circuit() -> (binius_frontend::Circuit, Vec<Wire>, [Wire; 4], Wire) {
	let b = CircuitBuilder::new();
	let public = (0..yugen_proof_b2::node::UNIFORM_HEAD).map(|_| b.add_inout()).collect::<Vec<_>>();
	let digest: [Wire; 4] = std::array::from_fn(|_| b.add_witness());
	let f = kind_choice(&b, &public, &digest);
	(b.build(), public, digest, f)
}

fn head() -> Vec<Word> {
	(0..yugen_proof_b2::node::UNIFORM_HEAD as u64).map(|i| Word::from_u64(0x1000 + i)).collect()
}

fn satisfied(f: u64, digest_from: usize) -> bool {
	let (circuit, public, digest, fw) = kind_circuit();
	let words = head();
	let mut w = circuit.new_witness_filler();
	for (&wire, &word) in public.iter().zip(&words) {
		w[wire] = word;
	}
	w[fw] = Word::from_u64(f);
	for i in 0..4 {
		w[digest[i]] = words[digest_from + i];
	}
	circuit.populate_wire_witness(&mut w).is_ok()
}

/// RT-B1 and the choice: `f = 0` takes the identifier's key from `K0`, `f = 1` from `KM`; the
/// other choice, and every flag word other than 0 and 1, has no satisfying assignment.
#[test]
fn rtb1_the_kind_flag_is_0_or_1_and_chooses_the_key() {
	assert!(satisfied(0, UNIFORM_K0));
	assert!(satisfied(1, UNIFORM_KM));
	assert!(!satisfied(0, UNIFORM_KM), "f = 0 with the merge key");
	assert!(!satisfied(1, UNIFORM_K0), "f = 1 with the level-0 key");
	for f in [2, 3, u64::MAX] {
		assert!(!satisfied(f, UNIFORM_KM) && !satisfied(f, UNIFORM_K0), "f = {f}");
	}
}

fn zero_families() -> Vec<Family> {
	yugen_proof_b2::node::SlotKind::Leaf(UNIFORM.leaf)
		.groups()
		.iter()
		.map(|g| Family { n_vars: g.n_vars, sets: vec![Vec::new(); g.n_sets()], stamped: Vec::new(), phased: None })
		.collect()
}

/// Public words of a root whose claims are all the zero claim (true of any family whose sets
/// are empty; the folded claim at the zero point reads `W_0(0)`), with the given keys and flag.
fn root(k0: [u64; 4], km: [u64; 4], fw: u64) -> Vec<Word> {
	let mut inout = vec![Word::from_u64(0); UNIFORM.n_public()];
	for i in 0..4 {
		inout[UNIFORM_K0 + i] = Word::from_u64(k0[i]);
		inout[UNIFORM_KM + i] = Word::from_u64(km[i]);
		inout[UNIFORM_KI + i] = Word::from_u64(KI[i]);
		inout[UNIFORM_KI0 + i] = Word::from_u64(KI0[i]);
	}
	inout[UNIFORM_FW] = Word::from_u64(fw);
	inout
}

/// The first word of selector coordinate `b` of the folded claim's point.
fn selector_word(b: usize) -> usize {
	let leaf: usize = yugen_proof_b2::node::SlotKind::Leaf(UNIFORM.leaf).groups().iter().map(|g| g.n_elems()).sum();
	yugen_proof_b2::node::UNIFORM_HEAD + yugen_proof_b2::node::EW * (leaf + UNIFORM.n_wiring + b)
}

const K0: [u64; 4] = [1, 2, 3, 4];
const KM: [u64; 4] = [5, 6, 7, 8];
const KI: [u64; 4] = [11, 12, 13, 14];
const KI0: [u64; 4] = [21, 22, 23, 24];

fn check(inout: &[Word], level0_value: B128, merge: bool) -> Result<(), &'static str> {
	let families = zero_families();
	let zero = |_: &[B128]| B128::ZERO;
	let level0 = move |_: &[B128]| level0_value;
	let rule = RootRule {
		key0: K0.map(Word::from_u64),
		key_m: KM.map(Word::from_u64),
		key_i: KI.map(Word::from_u64),
		key_i0: KI0.map(Word::from_u64),
		internal_wiring: Some(&zero),
		internal0_wiring: Some(&zero),
		leaf_wiring: &zero,
		leaf_families: &families,
		level0_wiring: &level0,
		merge_wiring: if merge { Some(&zero) } else { None },
		folded_wiring: None,
	};
	check_root(&UNIFORM, inout, &rule)
}

#[test]
fn an_honest_root_passes() {
	assert_eq!(check(&root(K0, KM, 1), B128::ZERO, true), Ok(()));
	assert_eq!(check(&root(K0, KM, 0), B128::ZERO, false), Ok(()));
}

/// RT-B6 in the root rule: a root stating another level-0 or merge key (an attacker's circuit
/// whose proof verified under its own identifier) is refused by the key compare.
#[test]
fn rtb6_a_root_under_another_key_is_refused_by_the_key_compare() {
	assert_eq!(check(&root([9, 2, 3, 4], KM, 1), B128::ZERO, true), Err("a key word"));
	assert_eq!(check(&root(K0, [5, 6, 7, 9], 1), B128::ZERO, true), Err("a key word"));
	let mut r = root(K0, KM, 1);
	r[UNIFORM_KI + 2] = Word::from_u64(99);
	assert_eq!(check(&r, B128::ZERO, true), Err("a key word"));
	let mut r = root(K0, KM, 1);
	r[UNIFORM_KI0 + 3] = Word::from_u64(99);
	assert_eq!(check(&r, B128::ZERO, true), Err("a key word"));
}

/// RT-B7 (G-2): a flag word other than 0 or 1 is refused, not read as "not 1".
#[test]
fn rtb7_a_flag_word_outside_0_and_1_is_refused() {
	for bad in [2, 3, u64::MAX] {
		assert_eq!(check(&root(K0, KM, bad), B128::ZERO, true), Err("a flag word outside 0 and 1"));
	}
	assert!(UNIFORM.read(&root(K0, KM, 2)).is_err());
	assert!(UNIFORM.read(&root(K0, KM, 0)[1..]).is_err(), "a short word list");
}

/// RT-B5 in the root rule (parameters 24.1): a false folded wiring claim is refused where `fW`
/// is set and asserts nothing where it is not.
#[test]
fn rtb5_a_false_folded_claim_is_refused() {
	assert_eq!(check(&root(K0, KM, 1), B128::ONE, false), Err("the folded wiring claim"));
	assert_eq!(check(&root(K0, KM, 0), B128::ONE, false), Ok(()));
}

/// The folded claim is discharged as `sum_k eq(s, k) W_k(r)`: at a selector of kind 1 the merge
/// shape is read (a root rule without it is refused, a false value is refused), and at the
/// selector of kind 2 the internal shape.
#[test]
fn the_folded_claim_reads_the_kind_its_selector_names() {
	let mut r = root(K0, KM, 1);
	r[selector_word(0)] = Word::from_u64(1);
	assert_eq!(check(&r, B128::ONE, true), Ok(()), "kind 1: the level-0 shape is not read");
	assert_eq!(check(&r, B128::ZERO, false), Err("the folded wiring claim"), "kind 1 with no merge shape");
	let families = zero_families();
	let (zero, one) = (|_: &[B128]| B128::ZERO, |_: &[B128]| B128::ONE);
	let mut r = root(K0, KM, 1);
	r[selector_word(1)] = Word::from_u64(1);
	let rule = |internal: &dyn Fn(&[B128]) -> B128| check_root(&UNIFORM, &r, &RootRule {
		key0: K0.map(Word::from_u64),
		key_m: KM.map(Word::from_u64),
		key_i: KI.map(Word::from_u64),
		key_i0: KI0.map(Word::from_u64),
		leaf_wiring: &zero,
		leaf_families: &families,
		level0_wiring: &one,
		merge_wiring: Some(&one),
		internal_wiring: Some(internal),
		internal0_wiring: None,
		folded_wiring: None,
	});
	assert_eq!(rule(&zero), Ok(()));
	assert_eq!(rule(&one), Err("the folded wiring claim"));
}

/// A false leaf claim is refused.
#[test]
fn a_false_leaf_claim_is_refused() {
	let mut inout = root(K0, KM, 1);
	// The value element of the first wrapper claim (the claim after the leaf wiring claim).
	let groups = yugen_proof_b2::node::SlotKind::Leaf(UNIFORM.leaf).groups();
	let at = yugen_proof_b2::node::UNIFORM_HEAD + yugen_proof_b2::node::EW * (groups[0].n_elems() + groups[1].n_elems() - 1);
	inout[at] = Word::from_u64(1);
	assert_eq!(check(&inout, B128::ZERO, true), Err("a leaf claim"));
}

/// The kind subcircuit of a top node's slot accepts kind 2 under `KI` only (P3).
#[test]
fn the_internal_slot_kind_takes_ki_only() {
	let ok = |f: u64, from: usize| {
		let b = CircuitBuilder::new();
		let public = (0..yugen_proof_b2::node::UNIFORM_HEAD).map(|_| b.add_inout()).collect::<Vec<_>>();
		let digest: [Wire; 4] = std::array::from_fn(|_| b.add_witness());
		let fw = yugen_proof_b2::uroot::kind_choice_for(&b, &public, &digest, yugen_proof_b2::bvirt::Accept::Internal);
		let circuit = b.build();
		let words = head();
		let mut w = circuit.new_witness_filler();
		for (&wire, &word) in public.iter().zip(&words) {
			w[wire] = word;
		}
		w[fw] = Word::from_u64(f);
		for i in 0..4 {
			w[digest[i]] = words[from + i];
		}
		circuit.populate_wire_witness(&mut w).is_ok()
	};
	assert!(ok(2, UNIFORM_KI));
	assert!(!ok(2, UNIFORM_KM) && !ok(1, UNIFORM_KM) && !ok(0, UNIFORM_K0) && !ok(1, UNIFORM_KI), "a published kind or a foreign key");
}

/// Parameters 23: the kind subcircuit of a top-0 node's slot accepts kind 3 under `KI0` only.
#[test]
fn the_internal0_slot_kind_takes_ki0_only() {
	let ok = |f: u64, from: usize| {
		let b = CircuitBuilder::new();
		let public = (0..yugen_proof_b2::node::UNIFORM_HEAD).map(|_| b.add_inout()).collect::<Vec<_>>();
		let digest: [Wire; 4] = std::array::from_fn(|_| b.add_witness());
		let fw = yugen_proof_b2::uroot::kind_choice_for(&b, &public, &digest, yugen_proof_b2::bvirt::Accept::Internal0);
		let circuit = b.build();
		let words = head();
		let mut w = circuit.new_witness_filler();
		for (&wire, &word) in public.iter().zip(&words) {
			w[wire] = word;
		}
		w[fw] = Word::from_u64(f);
		for i in 0..4 {
			w[digest[i]] = words[from + i];
		}
		circuit.populate_wire_witness(&mut w).is_ok()
	};
	assert!(ok(3, UNIFORM_KI0));
	assert!(!ok(3, UNIFORM_KI) && !ok(2, UNIFORM_KI) && !ok(2, UNIFORM_KI0) && !ok(0, UNIFORM_K0) && !ok(3, UNIFORM_K0), "another kind or a foreign key");
}

/// The statement-id decision of `yugen-proofs/docs/ab-statement-equivalence.md` (2026-11-20): a
/// node's identifier names its mode. Mode 0's name and identifier are the ones before the
/// change; every mode has its own name, and the identifiers of two modes differ under one key.
#[test]
fn node_statement_ids_are_named_by_mode() {
	use yugen_proof_b2::uroot::{NODE_NAME, node_name, statement_id, statement_id_mode};
	assert_eq!(node_name(0), NODE_NAME);
	assert_eq!(NODE_NAME, "bundle/node/mode0");
	let names = [0u8, 1, 2, 3].map(node_name);
	assert_eq!(names, ["bundle/node/mode0", "bundle/node/mode1", "bundle/node/mode2", "bundle/node/mode3"]);
	let key = [0x4bu8; 32];
	let ids = [0u8, 1, 2, 3].map(|m| statement_id_mode(m, key, 2));
	assert_eq!(ids[0], statement_id(key, 2), "mode 0 is unchanged");
	assert_eq!(ids[0], yugen_proof_b2::prove::StatementId::from_digest("bundle/node/mode0", key, 2).bytes());
	for a in 0..4 {
		for b in a + 1..4 {
			assert_ne!(ids[a], ids[b], "modes {a} and {b}");
			// Same length: the name's length is the same, so a slot's statement parts keep their offsets.
			assert_eq!(ids[a].len(), ids[b].len());
		}
	}
}
