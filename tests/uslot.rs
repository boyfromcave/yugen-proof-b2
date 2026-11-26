//! The one merge shape below the chain (guest-equivalence review G-1 remainder; tests RT-B2,
//! RT-B3, RT-B4, RT-B8 of `yugen-proofs/docs/b-guest-equivalence-review.md` section 4): a merge
//! main of the uniform kind over synthetic slots (RT-B3, RT-B4), and a merge slot recorded by
//! `uroot::record` against a small system in the uniform public layout, filled from real
//! proofs of that system (RT-B2, RT-B8, and the full slot run of G-1: record, fill, the
//! grouped system holds, refusals). The chain runs (`recbench uplan`, `unode`, `ufinal`) do the
//! same at the real sizes.
//!
//! Provenance: Original (the Ycash developers, 2026); the tests named in the review are the
//! review's, the small system is new here.
#![cfg(all(feature = "recursion", feature = "cat1"))]
// The fold needs 256-bit challenges (lemma rev 5): uniform nodes are built only with cat1 / cat1t.

use binius_core::word::Word;
use binius_field::Field;
use binius_verifier::config::B128;
use rand::{RngExt, SeedableRng, rngs::StdRng};
use yugen_proof_b2::{
	batch::{Claim, Family, powers},
	bundle::{native, words_of_digest},
	node::{Cells, EW, GroupKind, Inputs, LeafLayout, NodeMain, SlotKind, Statement, UNIFORM_FW, UNIFORM_K0, UNIFORM_KM, Uniform},
	fold,
};

const UNIFORM: Uniform = Uniform { leaf: LeafLayout { n_inner_vars: 9, n_r_x: 3, n_point: [2, 3, 4] }, n_wiring: 5 };
const K0: [u8; 32] = [0x10; 32];
const KM: [u8; 32] = [0x20; 32];
const KI: [u8; 32] = [0x30; 32];
const KI0: [u8; 32] = [0x40; 32];

fn rand_elem(rng: &mut StdRng) -> B128 {
	let words: [u64; EW] = std::array::from_fn(|_| rng.random::<u64>());
	binius_field::arch::challenge_from_words(&words)
}

fn family(rng: &mut StdRng, n_vars: usize, n_sets: usize) -> Family {
	Family {
		stamped: Vec::new(),
		phased: None,
		n_vars,
		sets: (0..n_sets).map(|_| (0..50).map(|_| rng.random::<u128>() & ((1 << n_vars) - 1)).collect()).collect(),
	}
}

fn words(elems: &[B128]) -> Vec<Word> {
	elems.iter().flat_map(|&e| binius_recursion::symbolic::elem_words(e).map(Word::from_u64)).collect()
}

/// The five families a uniform node carries (the leaf's four, the folded wiring `W*`), in the
/// order of `Uniform::groups`, then the four kinds' wiring `W_0 .. W_3` (`n_wiring` variables)
/// that `W*` stacks (parameters 24.1): nine in all; a node reads the first five.
fn families(rng: &mut StdRng) -> Vec<Family> {
	let mut out = UNIFORM.groups()[..4].iter().map(|g| family(rng, g.n_vars, g.n_sets())).collect::<Vec<_>>();
	let kinds = (0..fold::KINDS).map(|_| family(rng, UNIFORM.n_wiring, 1)).collect::<Vec<_>>();
	out.push(fold::stacked(&kinds.iter().collect::<Vec<_>>()));
	out.extend(kinds);
	out
}

fn true_claim(rng: &mut StdRng, group: &yugen_proof_b2::node::GroupSpec, family: &Family) -> Vec<B128> {
	let point = (0..group.n_vars).map(|_| rand_elem(rng)).collect::<Vec<_>>();
	let weights = if group.kind == GroupKind::Wiring { vec![B128::ONE] } else { powers(&rand_elem(rng), group.n_sets()) };
	let value = family.evaluate(&point).iter().zip(&weights).map(|(&v, &w)| v * w).sum();
	group.encode(&Claim { point, weights, value })
}

/// A merge slot's public words: `[D | K0 | KM | KI | KI0 | fW | five carried claims | own
/// wiring claim | f]`, every claim true. A level-0 child (`f = 0`, leaf slots) states `KM`, `fW`
/// and the folded place as zeros; a merge child (`f = 1`) states `fW = 1`.
fn slot(rng: &mut StdRng, fams: &[Family], cells: &Cells, f: u64) -> Vec<Word> {
	slot_with(rng, fams, words_of_digest(&cells.digest(0)), f, f & 1)
}

/// A uniform slot's public words for a child of kind `f` with public block `block` (`D`, or
/// `E` for an internal child) and carried flag `fw`: every claim true, the folded place zeros
/// under flag 0; keys `K0`, and `KM`, `KI` for a child above level 0.
pub fn slot_with(rng: &mut StdRng, fams: &[Family], block: [Word; 4], f: u64, fw: u64) -> Vec<Word> {
	let mut out = block.to_vec();
	out.extend(words_of_digest(&K0));
	out.extend(if f == 1 || f == 2 { words_of_digest(&KM) } else { [Word::ZERO; 4] });
	out.extend(if f == 1 || f == 2 { words_of_digest(&KI) } else { [Word::ZERO; 4] });
	out.extend(words_of_digest(&KI0));
	out.push(Word::from_u64(fw));
	let groups = UNIFORM.groups();
	for (g, (group, family)) in groups.iter().zip(fams).enumerate() {
		if g == 4 && fw == 0 {
			out.extend(vec![Word::ZERO; EW * group.n_elems()]);
		} else {
			out.extend(words(&true_claim(rng, group, family)));
		}
	}
	// The child proof's own wiring claim, on its kind's wiring.
	out.extend(words(&true_claim(rng, &UNIFORM.wiring(), &fams[5 + f as usize])));
	out.push(Word::from_u64(f));
	assert_eq!(out.len(), SlotKind::Uniform(UNIFORM).n_inout());
	out
}

fn cells(rng: &mut StdRng) -> Cells {
	let mut content = [0u8; 32];
	rng.fill(&mut content);
	Cells { depth: 0, count: 4, content, attr: native::unclaimed_attr(), proofs: 5 }
}

fn merge_main(capacity: usize) -> NodeMain {
	let mut main = NodeMain::build(Statement::Merge, 0, capacity, SlotKind::Uniform(UNIFORM));
	main.level0_key = K0;
	main.merge_key = KM;
	main.internal_key = KI;
	main.internal0_key = KI0;
	main
}

/// The control: a merge of a level-0 child and a merge child is satisfied, exports both flags
/// and this node's two keys, and every exported claim holds.
#[test]
fn a_uniform_merge_of_both_kinds_holds() {
	let mut rng = StdRng::seed_from_u64(1);
	let fams = families(&mut rng);
	let refs = fams[..5].iter().collect::<Vec<_>>();
	let main = merge_main(2);
	let children = [cells(&mut rng), cells(&mut rng)];
	let slots = [slot(&mut rng, &fams, &children[0], 0), slot(&mut rng, &fams, &children[1], 1)];
	let slot_refs = slots.iter().map(Vec::as_slice).collect::<Vec<_>>();
	let (values, _) = main.witness(&slot_refs, &refs, &Inputs::Merge { k: 2, children: &children }).unwrap();
	let inout = values.inout();
	assert_eq!(inout[UNIFORM_FW].as_u64(), 1);
	assert_eq!(&inout[UNIFORM_K0..UNIFORM_K0 + 4], &words_of_digest(&K0));
	assert_eq!(&inout[UNIFORM_KM..UNIFORM_KM + 4], &words_of_digest(&KM));
	let yugen_proof_b2::node::Read { claims, fw, .. } = UNIFORM.read(&inout[..UNIFORM.n_public()]).unwrap();
	assert!(fw);
	for (claim, family) in claims.iter().zip(&fams) {
		assert!(claim.holds(family));
	}
	main.recorded.circuit.constraint_system().verify(&values).unwrap();
}

/// RT-B3: a merge whose merge child states a `KM` other than the node's has no satisfying
/// assignment (`child[c].KM[i]`); the same word in a level-0 child's `KM` place is not read
/// by the merge (a level-0 child is verified under `K0`) and the merge holds.
#[test]
fn rtb3_a_merge_child_stating_another_merge_key_is_refused() {
	let mut rng = StdRng::seed_from_u64(2);
	let fams = families(&mut rng);
	let refs = fams[..5].iter().collect::<Vec<_>>();
	let main = merge_main(2);
	let children = [cells(&mut rng), cells(&mut rng)];
	let honest = [slot(&mut rng, &fams, &children[0], 0), slot(&mut rng, &fams, &children[1], 1)];
	for i in 0..4 {
		let mut wrong = honest.clone();
		wrong[1][UNIFORM_KM + i] = Word(wrong[1][UNIFORM_KM + i].0 ^ 1);
		let r = wrong.iter().map(Vec::as_slice).collect::<Vec<_>>();
		let error = main.witness(&r, &refs, &Inputs::Merge { k: 2, children: &children }).err().expect("refused");
		assert!(format!("{error:?}").contains(&format!("child[1].KM[{i}]")), "{error:?}");
		let mut free = honest.clone();
		free[0][UNIFORM_KM + i] = Word(free[0][UNIFORM_KM + i].0 ^ 1);
		let r = free.iter().map(Vec::as_slice).collect::<Vec<_>>();
		assert!(main.witness(&r, &refs, &Inputs::Merge { k: 2, children: &children }).is_ok(), "a level-0 child's KM place is free");
	}
	// And every child, of either kind, must state this node's K0.
	let mut wrong = honest.clone();
	wrong[0][UNIFORM_K0] = Word(wrong[0][UNIFORM_K0].0 ^ 1);
	let r = wrong.iter().map(Vec::as_slice).collect::<Vec<_>>();
	let error = main.witness(&r, &refs, &Inputs::Merge { k: 2, children: &children }).err().expect("refused");
	assert!(format!("{error:?}").contains("child[0].K0[0]"), "{error:?}");
}

/// RT-B4 (parameters 24.1, one carried flag): a merge stating `fW = 0` is unsatisfied; a merge
/// child stating `fW = 0` (its folded claim left out), or a level-0 child stating `fW = 1`, is
/// refused by the kind rule of the carried flag (fold referee condition 2). The witness
/// generator computes the head, so a false head is written into its values and the constraint
/// system is checked.
#[test]
fn rtb4_a_false_head_flag_is_refused() {
	let mut rng = StdRng::seed_from_u64(3);
	let fams = families(&mut rng);
	let refs = fams[..5].iter().collect::<Vec<_>>();
	let main = merge_main(2);
	let cs = main.recorded.circuit.constraint_system();
	let children = [cells(&mut rng), cells(&mut rng)];
	let with_flag = |values: &binius_core::constraint_system::ValueVec, at: usize, flag: u64| {
		let mut inout = values.inout().to_vec();
		inout[at] = Word::from_u64(flag);
		cs.value_vec_from_data(&inout, values.non_public())
	};
	let both = [slot(&mut rng, &fams, &children[0], 0), slot(&mut rng, &fams, &children[1], 1)];
	let run = |s: &[Vec<Word>]| main.witness(&s.iter().map(Vec::as_slice).collect::<Vec<_>>(), &refs, &Inputs::Merge { k: 2, children: &children });
	let (values, _) = run(&both).unwrap();
	cs.verify(&values).unwrap();
	assert!(cs.verify(&with_flag(&values, UNIFORM_FW, 0)).is_err(), "fW = 0");
	assert!(cs.verify(&with_flag(&values, UNIFORM_FW, 2)).is_err(), "fW = 2");
	let mut dropped = both.clone();
	dropped[1] = slot_with(&mut rng, &fams, words_of_digest(&children[1].digest(0)), 1, 0);
	assert!(format!("{:?}", run(&dropped).err().expect("refused")).contains("child[1].fW"), "a merge child without its carried claim");
	let mut raised = both.clone();
	raised[0] = slot_with(&mut rng, &fams, words_of_digest(&children[0].digest(0)), 0, 1);
	assert!(format!("{:?}", run(&raised).err().expect("refused")).contains("child[0].fW"), "a level-0 child stating a carried claim");
}

/// Fold referee condition 6: the selector of a child's own claim in the folded place is made
/// from the kind indicators; a kind word outside 0 to 3 (every indicator 0: the selector would
/// name kind 0 with no kind set) has no satisfying assignment in the node circuit, whatever
/// the slot; the indicators themselves are `select`s of the constants 0 and 1 (Boolean by
/// construction, no witness wire to set otherwise).
#[test]
fn a_kind_word_outside_the_four_kinds_is_unsatisfiable_in_the_node() {
	let mut rng = StdRng::seed_from_u64(4);
	let fams = families(&mut rng);
	let refs = fams[..5].iter().collect::<Vec<_>>();
	let main = merge_main(2);
	let children = [cells(&mut rng), cells(&mut rng)];
	for f in [4u64, 5, u64::MAX] {
		let mut s = [slot(&mut rng, &fams, &children[0], 0), slot(&mut rng, &fams, &children[1], 1)];
		*s[0].last_mut().unwrap() = Word::from_u64(f);
		let err = main.witness(&s.iter().map(Vec::as_slice).collect::<Vec<_>>(), &refs, &Inputs::Merge { k: 2, children: &children }).err().expect("refused");
		assert!(format!("{err:?}").contains("child[0] kind is one-hot"), "f = {f}: {err:?}");
	}
}

/// The recorded merge slot at a small shape (G-1 remainder): `uroot::record` against a small
/// system in the uniform public layout (its public words are a node's; a chain of mixes over
/// the head words and a private word stands for the node's constraints), proven by the
/// pinned prover under the identifier of its `K0` (kind 0) or of its `KM` (kind 1).
mod recorded {
	use binius_core::word::Word;
	use binius_field::arch::OptimalPackedChallenge;
	use binius_frontend::CircuitBuilder;
	use binius_hash::StdHashSuite;
	use binius_prover::Prover;
	use binius_transcript::{ProverTranscript, VerifierTranscript};
	use binius_verifier::config::StdChallenger;
	use yugen_proof_b2::{
		bundle::words_of_digest,
		node::{UNIFORM_FW, UNIFORM_K0, UNIFORM_KI, UNIFORM_KM},
		params::Row,
		uroot::{self, USlot},
	};

	use super::{K0, KM, UNIFORM};

	const RATE: usize = 3;

	struct Child {
		cs: binius_core::constraint_system::ConstraintSystem,
		inout: Vec<Word>,
		witness: binius_core::constraint_system::ValueVec,
	}

	/// A system with `UNIFORM.n_public()` public words: `K0`, `KM` and the flags as a node of
	/// kind `f` states them, the other words fixed by a chain of mixes of the head and one
	/// private word.
	fn child(f: u64) -> Child {
		let b = CircuitBuilder::new();
		let public = (0..UNIFORM.n_public()).map(|_| b.add_inout()).collect::<Vec<_>>();
		let y = b.add_witness();
		let mut acc = b.band(public[0], b.rotr(y, 7));
		for (i, &w) in public[1..super::super_head()].iter().enumerate() {
			let (sum, _) = b.iadd_cin_cout(acc, b.bxor(w, b.shl(y, (i % 60) as u32)), b.add_constant_64(0));
			acc = b.bxor(sum, b.add_constant_64(0x9e37_79b9 + i as u64));
		}
		for &w in &public[super::super_head()..] {
			b.assert_eq("tail", w, acc);
		}
		let circuit = b.build();
		let mut filler = circuit.new_witness_filler();
		let mut head = vec![Word::ZERO; super::super_head()];
		head[0] = Word::from_u64(0x0123_4567_89ab_cdef);
		head[1..4].copy_from_slice(&[Word::from_u64(1), Word::from_u64(2), Word::from_u64(3)]);
		head[UNIFORM_K0..UNIFORM_K0 + 4].copy_from_slice(&words_of_digest(&K0));
		if f >= 1 {
			head[UNIFORM_KM..UNIFORM_KM + 4].copy_from_slice(&words_of_digest(&KM));
		}
		if f == 2 {
			head[UNIFORM_KI..UNIFORM_KI + 4].copy_from_slice(&words_of_digest(&super::KI));
		}
		head[UNIFORM_FW] = Word::from_u64(1);
		let yv = 0xfedc_ba98_7654_3210u64;
		let mut acc = head[0].as_u64() & yv.rotate_right(7);
		for (i, w) in head[1..].iter().enumerate() {
			acc = acc.wrapping_add(w.as_u64() ^ (yv << (i % 60))) ^ (0x9e37_79b9 + i as u64);
		}
		let mut inout = head;
		inout.resize(UNIFORM.n_public(), Word::from_u64(acc));
		for (&wire, &word) in public.iter().zip(&inout) {
			filler[wire] = word;
		}
		filler[y] = Word::from_u64(yv);
		circuit.populate_wire_witness(&mut filler).unwrap();
		Child { cs: circuit.constraint_system().clone(), inout, witness: filler.into_value_vec() }
	}

	fn prove(child: &Child, key: [u8; 32]) -> Vec<u8> {
		let prover = Prover::<OptimalPackedChallenge, StdHashSuite>::setup(Row::of_build(RATE).verifier(child.cs.clone())).unwrap();
		let mut transcript = ProverTranscript::new(StdChallenger::default());
		transcript.bind_statement(yugen_proof_b2::prove::fresh_salt(), &uroot::statement_id(key, RATE));
		prover.prove(&child.witness, &mut transcript).unwrap();
		transcript.finalize()
	}

	/// The native verifier of a child proof with its wiring (the transcript's end included).
	fn verify_native(child: &Child, key: [u8; 32], proof: Vec<u8>) -> Result<(), String> {
		let verifier = Row::of_build(RATE).verifier(child.cs.clone());
		let mut t = VerifierTranscript::new(StdChallenger::default(), proof);
		t.bind_statement(&uroot::statement_id(key, RATE)).map_err(|e| format!("{e:?}"))?;
		verifier.verify(&child.inout, &mut t).map_err(|e| e.to_string())?;
		t.finalize().map_err(|e| format!("{e:?}"))
	}

	/// The slot's public words for a child: its public words, its own wiring claim (left as
	/// the slot exports it), `f`; and the slot's grouped system on them.
	fn fill(slot: &USlot, verifier: &binius_verifier::Verifier<StdHashSuite>, child: &Child, key: [u8; 32], proof: Vec<u8>, f: u64) -> Result<binius_core::constraint_system::ValueVec, binius_recursion::Error> {
		slot.fill(verifier, &uroot::statement_id(key, RATE), &child.inout, proof, f)
	}

	/// The full slot run (G-1 remainder) and RT-B2, RT-B8, at one recorded slot (the same
	/// circuit for both kinds: both children have the same system).
	#[test]
	fn the_recorded_merge_slot_holds_on_both_kinds_and_refuses() {
		let (c0, c1) = (child(0), child(1));
		assert_eq!(c0.cs.n_inout, c1.cs.n_inout);
		let row = Row::of_build(RATE);
		let verifier = row.verifier_deferring_wiring(c0.cs.clone());
		let unit = yugen_proof_b2::groups::default_unit(&row, false);
		let slot = uroot::record(&verifier, RATE, unit);
		slot.grouped.cs.validate().unwrap();
		// The child proof's own wiring claim has the small system's variables, not the
		// uniform layout's `n_wiring` (the chain pads both systems to equal sizes for that,
		// `stamp::Pad`): the slot's public words are the child's, that claim, and `f`.
		let n_slot = slot.grouped.cs.n_inout;
		let n_claim = n_slot - UNIFORM.n_public() - 1;
		assert!(n_slot > UNIFORM.n_public() + 1 && n_claim % yugen_proof_b2::node::EW == 0, "public words: {n_slot}");
		println!("USLOT small: {} queries in groups of {unit}; AND {} rows", slot.grouped.groups.n_queries, slot.grouped.cs.and_constraints.len());

		let (p0, p1) = (prove(&c0, K0), prove(&c1, KM));
		verify_native(&c0, K0, p0.clone()).unwrap();
		verify_native(&c1, KM, p1.clone()).unwrap();

		// Honest: kind 0 under K0, kind 1 under KM; the grouped system holds; the slot's
		// public words open with the child's and end with f.
		for (child, key, proof, f) in [(&c0, K0, &p0, 0u64), (&c1, KM, &p1, 1)] {
			let values = fill(&slot, &verifier, child, key, proof.clone(), f).expect("honest");
			slot.grouped.cs.verify(&values).unwrap();
			assert_eq!(&values.inout()[..UNIFORM.n_public()], &child.inout[..]);
			assert_eq!(values.inout()[n_slot - 1].as_u64(), f);
		}

		// RT-B2: a level-0 child fed under f = 1 (the identifier from KM) fails its
		// transcript; so does a merge child fed under f = 0, and a level-0 proof whose KM
		// words were zero (c0) under f = 1. And a child proven under K0 is not a merge child.
		assert!(fill(&slot, &verifier, &c0, KM, p0.clone(), 1).is_err(), "RT-B2: level-0 proof, f = 1");
		assert!(fill(&slot, &verifier, &c1, K0, p1.clone(), 0).is_err(), "merge proof, f = 0");
		let p1_under_k0 = prove(&c1, K0);
		assert!(fill(&slot, &verifier, &c1, K0, p1_under_k0.clone(), 0).is_ok(), "a proof under K0 is a level-0 child: the kind follows the identifier");
		assert!(fill(&slot, &verifier, &c1, KM, p1_under_k0, 1).is_err(), "and is not a merge child");
		// A flag outside 0 and 1 has no assignment (RT-B1 on the recorded slot).
		for f in [2u64, 3] {
			assert!(fill(&slot, &verifier, &c1, KM, p1.clone(), f).is_err(), "f = {f}");
		}
		// The statement and the proof bytes bind (the slot's refusals of 17.2, small).
		let mut bad = c0.inout.clone();
		bad[UNIFORM_K0] = Word(bad[UNIFORM_K0].0 ^ 1);
		let tampered = Child { cs: c0.cs.clone(), inout: bad, witness: c0.witness.clone() };
		assert!(fill(&slot, &verifier, &tampered, K0, p0.clone(), 0).is_err(), "a changed key word");
		for at in [p0.len() / 2, p0.len() - 40] {
			let mut bad = p0.clone();
			bad[at] ^= 4;
			assert!(fill(&slot, &verifier, &c0, K0, bad, 0).is_err(), "a changed proof byte at {at}");
		}

		// RT-B8 as the code stands (G-3 not built; justification accepted by the P-sh code
		// referee under NOTE-1): a child proof with one trailing byte is refused by the native
		// verifier (the empty tape) and accepted by the slot replay with the SAME slot values:
		// the statement proven in circuit is the prefix's. If a digest of the child proof's
		// bytes is ever made public, this test's second half must become a refusal (G-3).
		let mut longer = p0.clone();
		longer.push(0x5a);
		assert!(verify_native(&c0, K0, longer.clone()).is_err(), "RT-B8: natively refused");
		let honest = fill(&slot, &verifier, &c0, K0, p0.clone(), 0).unwrap();
		let replayed = fill(&slot, &verifier, &c0, K0, longer, 0).expect("the replay reads the prefix it consumes");
		assert_eq!(honest.inout(), replayed.inout(), "the same public words: the same statement");
	}

	/// Internal-node referee condition 5 at the recorded slot: a top node's slot
	/// (`Accept::Internal`) holds on an internal child proven under its `KI`, and refuses a proof
	/// under a foreign `KI`, a published child under `K0` or `KM`, and every flag but 2.
	#[test]
	fn the_recorded_internal_slot_refuses_a_foreign_ki() {
		let (c0, c2) = (child(0), child(2));
		let row = Row::of_build(RATE);
		let verifier = row.verifier_deferring_wiring(c2.cs.clone());
		let unit = yugen_proof_b2::groups::default_unit(&row, false);
		let slot = uroot::record_for(&verifier, RATE, unit, yugen_proof_b2::bvirt::Accept::Internal);
		let p2 = prove(&c2, super::KI);
		let values = fill(&slot, &verifier, &c2, super::KI, p2.clone(), 2).expect("honest internal child");
		slot.grouped.cs.validate().unwrap();
		slot.grouped.cs.verify(&values).unwrap();
		let foreign = [0x31u8; 32];
		let pf = prove(&c2, foreign);
		assert!(fill(&slot, &verifier, &c2, foreign, pf, 2).is_err(), "a proof under a foreign KI");
		for f in [0u64, 1, 3] {
			assert!(fill(&slot, &verifier, &c2, super::KI, p2.clone(), f).is_err(), "f = {f}");
		}
		let p0 = prove(&c0, K0);
		assert!(fill(&slot, &verifier, &c0, K0, p0, 0).is_err(), "a level-0 child at a top slot");
	}
}

fn super_head() -> usize {
	yugen_proof_b2::node::UNIFORM_HEAD
}

/// Parameters 22 (task 1): the internal and top nodes wired into `NodeMain` with uniform slots.
mod virtual_tree {
	use super::*;
	use yugen_proof_b2::{bvirt, node::{Read, UNIFORM_FW, UNIFORM_KI}};

	/// No record: an Internal prover's zero cell, an unclaimed slot.
	const Z: [u8; 32] = [0u8; 32];

	/// A child of a virtual-tree node: every kind but internal-0 carries a folded claim.
	fn vslot(rng: &mut StdRng, fams: &[Family], cells: &Cells, f: u64) -> Vec<Word> {
		slot_with(rng, fams, words_of_digest(&cells.digest(0)), f, 1)
	}

	fn main(statement: Statement) -> NodeMain {
		let mut m = NodeMain::build(statement, 0, 2, SlotKind::Uniform(UNIFORM));
		(m.level0_key, m.merge_key, m.internal_key, m.internal0_key) = (K0, KM, KI, KI0);
		m
	}

	fn level0_child(rng: &mut StdRng, i: u8) -> Cells {
		let mut c = cells(rng);
		c.count = 1 + u16::from(i % 4);
		c.proofs = 1 + u32::from(c.count);
		c
	}

	fn witness(m: &NodeMain, slots: &[Vec<Word>], fams: &[Family], inputs: &Inputs<'_>) -> Result<(binius_core::constraint_system::ValueVec, [u8; 32]), String> {
		let refs = fams[..fams.len().min(5)].iter().collect::<Vec<_>>();
		m.witness(&slots.iter().map(Vec::as_slice).collect::<Vec<_>>(), &refs, inputs).map_err(|e| format!("{e:?}"))
	}

	/// An internal node over level-0 children `kids` (1 or 2): its public words.
	fn internal_words(rng: &mut StdRng, m: &NodeMain, fams: &[Family], kids: &[Cells]) -> Vec<Word> {
		internal_words_c(rng, m, fams, kids, Z)
	}

	/// [`internal_words`] for a prover whose record cell is `cell` (BC-6 (a)).
	fn internal_words_c(rng: &mut StdRng, m: &NodeMain, fams: &[Family], kids: &[Cells], cell: [u8; 32]) -> Vec<Word> {
		let at = |j: usize| if j < kids.len() { kids[j] } else { kids[0] };
		let mut slots = vec![vslot(rng, fams, &at(0), 0), vslot(rng, fams, &at(1), 0)];
		if kids.len() == 1 {
			slots[1] = slots[0].clone();
		}
		let (values, e) = witness(m, &slots, fams, &Inputs::Internal { k: kids.len(), children: kids, cell }).unwrap();
		m.recorded.circuit.constraint_system().verify(&values).unwrap();
		assert_eq!(e, bvirt::native::commit_cells(kids.len() as u16, kids, &cell));
		values.inout()[..UNIFORM.n_public()].to_vec()
	}

	/// The slot words of a top node over an internal node's public words.
	fn top_slot(rng: &mut StdRng, fams: &[Family], internal: &[Word]) -> Vec<Word> {
		let mut out = internal.to_vec();
		out.extend(words(&true_claim(rng, &UNIFORM.wiring(), &fams[7])));
		out.push(Word::from_u64(2));
		out
	}

	/// A published merge of `k` level-0 children through two internal nodes and a top node, to
	/// a root whose digest is the published one and whose seven claims hold (the statement
	/// chain: witnesses and constraint systems; no proofs).
	#[test]
	fn a_merge_of_four_sub_bundles_through_internal_and_top_nodes_to_a_root() {
		let mut rng = StdRng::seed_from_u64(21);
		let fams = families(&mut rng);
		let (int, top) = (main(Statement::Internal), main(Statement::Top));
		println!(
			"COUNT internal main AND {} public {}; top main AND {} public {}",
			int.recorded.circuit.constraint_system().and_constraints.len(),
			int.recorded.circuit.constraint_system().n_inout,
			top.recorded.circuit.constraint_system().and_constraints.len(),
			top.recorded.circuit.constraint_system().n_inout
		);
		let kids = (0..4).map(|i| level0_child(&mut rng, i)).collect::<Vec<_>>();
		for k in 1..=4 {
			let (l, r) = bvirt::native::split(k);
			let left = internal_words(&mut rng, &int, &fams, &kids[..l]);
			let right = if r > 0 { internal_words(&mut rng, &int, &fams, &kids[l..k]) } else { left.clone() };
			let slots = [top_slot(&mut rng, &fams, &left), top_slot(&mut rng, &fams, &right)];
			let (values, d) = witness(&top, &slots, &fams, &Inputs::Top { k, children: &kids[..k], recs: [Z; 4] }).unwrap();
			top.recorded.circuit.constraint_system().verify(&values).unwrap();
			let digests = kids[..k].iter().map(|c| c.digest(0)).collect::<Vec<_>>();
			let proofs = 1 + kids[..k].iter().map(|c| c.proofs).sum::<u32>();
			assert_eq!(d, native::merge_digest(1, 0, &digests, proofs), "k = {k}");
			let inout = values.inout();
			let Read { k0, km, ki, fw, claims, .. } = UNIFORM.read(&inout[..UNIFORM.n_public()]).unwrap();
			assert_eq!((k0, km, ki), (words_of_digest(&K0), words_of_digest(&KM), words_of_digest(&KI)));
			assert!(fw, "one folded claim carried");
			for (g, (claim, family)) in claims.iter().zip(&fams).enumerate() {
				assert!(claim.holds(family), "k = {k}, group {g}");
			}
		}
	}

	fn pq(tag: u8) -> [u8; 32] {
		let mut s = vec![0x20];
		s.extend([tag; 32]);
		s.extend([0x51, 0xc2]);
		assert!(native::script_template_ok(&s));
		native::rec_cell(&s)
	}

	/// The values with the public digest words replaced by `d` (a forged public input).
	fn with_digest(m: &NodeMain, values: &binius_core::constraint_system::ValueVec, d: &[u8; 32]) -> binius_core::constraint_system::ValueVec {
		let cs = m.recorded.circuit.constraint_system();
		let mut inout = values.inout().to_vec();
		inout[..4].copy_from_slice(&words_of_digest(d));
		cs.value_vec_from_data(&inout, values.non_public())
	}

	/// Specification 0.5.1, BC-6 (SPEC-208), in the main circuits of a published merge: each
	/// Internal proof states its prover's record cell, and the top node's attr is
	/// `H_node-recs(c_A || c_1 || c_2 || c_T)` over exactly those cells. One negative a clause:
	/// another Internal cell, a cell in the wrong slot, a non-zero cell for an absent proof.
	#[test]
	fn bc6_the_top_node_binds_each_internal_proof_to_its_record_cell() {
		let mut rng = StdRng::seed_from_u64(31);
		let fams = families(&mut rng);
		let (int, top) = (main(Statement::Internal), main(Statement::Top));
		println!(
			"COUNT 0.5.1 internal main AND {} public {}; top main AND {} public {}",
			int.recorded.circuit.constraint_system().and_constraints.len(),
			int.recorded.circuit.constraint_system().n_inout,
			top.recorded.circuit.constraint_system().and_constraints.len(),
			top.recorded.circuit.constraint_system().n_inout
		);
		let cs = top.recorded.circuit.constraint_system();
		let kids = (0..4).map(|i| level0_child(&mut rng, i)).collect::<Vec<_>>();
		let (a, x, y, t, other) = (pq(1), pq(2), pq(3), pq(4), pq(9));
		for k in 1..=4usize {
			let (l, r) = bvirt::native::split(k);
			let recs = [a, x, if r > 0 { y } else { Z }, t];
			let left = internal_words_c(&mut rng, &int, &fams, &kids[..l], x);
			let right = if r > 0 { internal_words_c(&mut rng, &int, &fams, &kids[l..k], y) } else { left.clone() };
			let slots = [top_slot(&mut rng, &fams, &left), top_slot(&mut rng, &fams, &right)];
			let digests = kids[..k].iter().map(|c| c.digest(0)).collect::<Vec<_>>();
			let proofs = 1 + kids[..k].iter().map(|c| c.proofs).sum::<u32>();
			let d_of = |recs: &[[u8; 32]; 4]| native::merge_digest_attr(1, 0, &digests, proofs, &native::node_attr(recs));
			let run = |recs: [[u8; 32]; 4]| witness(&top, &slots, &fams, &Inputs::Top { k, children: &kids[..k], recs });
			let (values, d) = run(recs).unwrap();
			cs.verify(&values).unwrap();
			assert_eq!(d, d_of(&recs), "k = {k}");
			// c_A and c_T are free: other lists over the same Internal proofs, other digests.
			for free in [[other, x, recs[2], t], [a, x, recs[2], Z]] {
				let (v, d_free) = run(free).unwrap();
				cs.verify(&v).unwrap();
				assert_eq!(d_free, d_of(&free));
				assert_ne!(d_free, d);
			}
			// (1) Another cell for an Internal proof than that proof states; (2) a cell in the
			// wrong slot; (3) a non-zero cell for an absent proof. No witness, and the honest
			// witness under the forged list's digest does not verify.
			let mut bad = vec![("another cell", [a, other, recs[2], t]), ("unclaimed in place of the cell", [a, Z, recs[2], t]), ("I1's cell in slot A", [x, a, recs[2], t]), ("I1's cell in slot T", [a, t, recs[2], x])];
			if r > 0 {
				bad.extend([("another right cell", [a, x, other, t]), ("the Internal cells exchanged", [a, y, x, t])]);
			} else {
				bad.extend([("a non-zero absent slot", [a, x, y, t]), ("I1's cell in the absent slot", [a, Z, x, t])]);
			}
			for (what, list) in bad {
				let err = run(list).err().unwrap_or_else(|| panic!("k = {k}: {what} is refused"));
				assert!(err.contains("E[") || err.contains("BC-6"), "k = {k}: {what}: {err}");
				assert!(cs.verify(&with_digest(&top, &values, &d_of(&list))).is_err(), "k = {k}: {what}: forged public words");
			}
		}
		// An unclaimed merge (every cell zero) and a merge of one (always so): attr is
		// H_node-recs of 128 zero bytes, native::merge_digest.
		let left = internal_words(&mut rng, &int, &fams, &kids[..1]);
		let slots = [top_slot(&mut rng, &fams, &left), top_slot(&mut rng, &fams, &left)];
		let (_, d) = witness(&top, &slots, &fams, &Inputs::Top { k: 1, children: &kids[..1], recs: [Z; 4] }).unwrap();
		assert_eq!(d, native::merge_digest(1, 0, &[kids[0].digest(0)], 1 + kids[0].proofs));
	}

	#[test]
	fn p3_in_main_internal_takes_published_kinds_and_top_takes_internal_only() {
		let mut rng = StdRng::seed_from_u64(22);
		let fams = families(&mut rng);
		let (int, top) = (main(Statement::Internal), main(Statement::Top));
		let kids = [level0_child(&mut rng, 0), level0_child(&mut rng, 1)];
		let e = bvirt::native::commit_cells(2, &kids, &Z);
		// An internal node over a slot of kind 2.
		let bad = [slot_with(&mut rng, &fams, words_of_digest(&kids[0].digest(0)), 2, 1), vslot(&mut rng, &fams, &kids[1], 0)];
		let err = witness(&int, &bad, &fams, &Inputs::Internal { k: 2, children: &kids, cell: Z }).err().expect("refused");
		assert!(err.contains("child[0] is published"), "{err}");
		// A top node over a published merge slot (kind 1) stating the internal commitment.
		let words = internal_words(&mut rng, &int, &fams, &kids);
		let mut as_merge = top_slot(&mut rng, &fams, &words);
		*as_merge.last_mut().unwrap() = Word::from_u64(1);
		let err = witness(&top, &[as_merge, top_slot(&mut rng, &fams, &words)], &fams, &Inputs::Top { k: 2, children: &kids, recs: [Z; 4] }).err().expect("refused");
		assert!(err.contains("child[0] is internal"), "{err}");
		let _ = e;
	}

	/// Condition 5: head keys equal parent to child: an internal child stating a foreign `KI`
	/// (or `KM`) is refused by the top; a published child stating a foreign `KI` by the internal node.
	#[test]
	fn head_keys_are_equal_parent_to_child() {
		let mut rng = StdRng::seed_from_u64(23);
		let fams = families(&mut rng);
		let (int, top) = (main(Statement::Internal), main(Statement::Top));
		let kids = [level0_child(&mut rng, 0), level0_child(&mut rng, 1)];
		let words = internal_words(&mut rng, &int, &fams, &kids);
		for at in [UNIFORM_KI, UNIFORM_KM + 3, UNIFORM_K0 + 1] {
			let mut s0 = top_slot(&mut rng, &fams, &words);
			s0[at] = Word(s0[at].0 ^ 1);
			let s1 = top_slot(&mut rng, &fams, &words);
			assert!(witness(&top, &[s0, s1], &fams, &Inputs::Top { k: 2, children: &kids, recs: [Z; 4] }).is_err(), "word {at}");
		}
		let merge_child = Cells { depth: 1, ..kids[1] };
		let mut s1 = vslot(&mut rng, &fams, &merge_child, 1);
		s1[UNIFORM_KI] = Word(s1[UNIFORM_KI].0 ^ 1);
		let err = witness(&int, &[vslot(&mut rng, &fams, &kids[0], 0), s1], &fams, &Inputs::Internal { k: 2, children: &[kids[0], merge_child], cell: Z }).err().expect("refused");
		assert!(err.contains("child[1].KI[0]"), "{err}");
		// And a false fW at the top (no folded claim stated) is refused.
		let s = [top_slot(&mut rng, &fams, &words), top_slot(&mut rng, &fams, &words)];
		let (values, _) = witness(&top, &s, &fams, &Inputs::Top { k: 2, children: &kids, recs: [Z; 4] }).unwrap();
		let cs = top.recorded.circuit.constraint_system();
		let mut inout = values.inout().to_vec();
		inout[UNIFORM_FW] = Word::ZERO;
		assert!(cs.verify(&cs.value_vec_from_data(&inout, values.non_public())).is_err());
	}

	/// The level-0 pair in `NodeMain` (parameters 23): internal-0 over leaf slots states `E0`
	/// under the uniform head (`K0`, `KI0` free, the rest zeros); top-0 over two internal-0
	/// proofs (kind 3) states the published level-0 digest, `fI0 = 1`, its own place's claim true.
	mod level0_pair {
		use super::*;
		use yugen_proof_b2::{bundle::N_PUBLIC_WORDS, node::{UNIFORM_KI0, pi_of_words}};

		/// A leaf slot: 44 public words (PC-1, PC-2 hold) and true leaf claims in the leaf layout
		/// (inner claim; shared `r_x` and `lambda`; one wrapper claim a point length).
		fn leaf_slot(rng: &mut StdRng, fams: &[Family], i: u64) -> Vec<Word> {
			let mut w = (0..N_PUBLIC_WORDS as u64).map(|j| Word::from_u64((i + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ (j << 3))).collect::<Vec<_>>();
			w[37] = Word::from_u64(0);
			let leaf = UNIFORM.leaf;
			let mut elems = Vec::new();
			let inner = (0..leaf.n_inner_vars).map(|_| rand_elem(rng)).collect::<Vec<_>>();
			let v = fams[0].evaluate(&inner)[0];
			elems.extend(inner);
			elems.push(v);
			let r_x = (0..leaf.n_r_x).map(|_| rand_elem(rng)).collect::<Vec<_>>();
			let lambda = rand_elem(rng);
			elems.extend(r_x.iter().copied());
			elems.push(lambda);
			for (g, n) in leaf.n_point.into_iter().enumerate() {
				let point = (0..n).map(|_| rand_elem(rng)).collect::<Vec<_>>();
				let full = point.iter().chain(&r_x).copied().collect::<Vec<_>>();
				let value = fams[1 + g].evaluate(&full).iter().zip(powers(&lambda, 3)).map(|(&v, w)| v * w).sum();
				elems.extend(point);
				elems.push(value);
			}
			w.extend(words(&elems));
			assert_eq!(w.len(), SlotKind::Leaf(UNIFORM.leaf).n_inout());
			w
		}

		fn int0() -> NodeMain {
			let mut m = NodeMain::build_internal0(0, UNIFORM);
			(m.level0_key, m.internal0_key) = (K0, KI0);
			m
		}

		/// Internal-0 over `leaves` (1 or 2): its public words.
		fn int0_words(m: &NodeMain, fams: &[Family], leaves: &[Vec<Word>]) -> Result<Vec<Word>, String> {
			int0_words_c(m, fams, leaves, Z)
		}

		/// [`int0_words`] for a prover whose record cell is `cell` (BC-6 (a)).
		fn int0_words_c(m: &NodeMain, fams: &[Family], leaves: &[Vec<Word>], cell: [u8; 32]) -> Result<Vec<Word>, String> {
			let slots = [leaves[0].clone(), leaves[leaves.len() - 1].clone()];
			let (values, e) = witness(m, &slots, &fams[..4], &Inputs::Internal0 { n: leaves.len(), cell })?;
			m.recorded.circuit.constraint_system().verify(&values).map_err(|e| format!("{e:?}"))?;
			let lpis = leaves.iter().map(|w| native::leaf_pi(&pi_of_words(&w[..N_PUBLIC_WORDS]))).collect::<Vec<_>>();
			assert_eq!(e, bvirt::native::commit_leaves(leaves.len() as u16, &lpis, &cell));
			Ok(values.inout()[..UNIFORM.n_public()].to_vec())
		}

		fn top0_slot(rng: &mut StdRng, fams: &[Family], words: &[Word]) -> Vec<Word> {
			let mut out = words.to_vec();
			out.extend(super::words(&true_claim(rng, &UNIFORM.wiring(), &fams[8])));
			out.push(Word::from_u64(3));
			out
		}

		#[test]
		fn top0_over_internal0_states_the_published_level0_digest() {
			let mut rng = StdRng::seed_from_u64(31);
			let fams = families(&mut rng);
			assert_eq!(fams.len(), 9);
			let int = int0();
			let top = main(Statement::Top0);
			println!(
				"COUNT internal-0 main AND {} public {}; top-0 main AND {} public {}",
				int.recorded.circuit.constraint_system().and_constraints.len(),
				int.recorded.circuit.constraint_system().n_inout,
				top.recorded.circuit.constraint_system().and_constraints.len(),
				top.recorded.circuit.constraint_system().n_inout
			);
			let leaves = (0..4).map(|i| leaf_slot(&mut rng, &fams, i)).collect::<Vec<_>>();
			let lpis = leaves.iter().map(|w| native::leaf_pi(&pi_of_words(&w[..N_PUBLIC_WORDS]))).collect::<Vec<_>>();
			// Slots A and T claimed by one script, the Internal provers unclaimed.
			let recs = [pq(5), Z, Z, pq(5)];
			let host = native::node_attr(&recs);
			for n in 1..=4 {
				let (l, r) = bvirt::native::split(n);
				let left = int0_words(&int, &fams, &leaves[..l]).unwrap();
				assert_eq!(&left[UNIFORM_K0..UNIFORM_K0 + 4], &words_of_digest(&K0));
				assert_eq!(&left[UNIFORM_KI0..UNIFORM_KI0 + 4], &words_of_digest(&KI0));
				assert!(left[UNIFORM_KM..UNIFORM_KI0].iter().chain(&left[UNIFORM_FW..UNIFORM_FW + 1]).all(|w| *w == Word::ZERO));
				let right = if r > 0 { int0_words(&int, &fams, &leaves[l..n]).unwrap() } else { left.clone() };
				let slots = [top0_slot(&mut rng, &fams, &left), top0_slot(&mut rng, &fams, &right)];
				let (values, d) = witness(&top, &slots, &fams, &Inputs::Top0 { n, lpis: &lpis, recs }).unwrap();
				top.recorded.circuit.constraint_system().verify(&values).unwrap();
				assert_eq!(d, native::sub_bundle_digest_of_lpis(0, &lpis[..n], &host), "n = {n}");
				let Read { k0, ki0, fw, claims, .. } = UNIFORM.read(&values.inout()[..UNIFORM.n_public()]).unwrap();
				assert_eq!((k0, ki0), (words_of_digest(&K0), words_of_digest(&KI0)));
				assert!(fw);
				assert!(claims[4].holds(&fams[4]), "n = {n}");
			}
			// Refusals: PC-1 (mode word) and PC-2 (equal nullifier words).
			let mut pc1 = leaves[0].clone();
			pc1[37] = Word::from_u64(1);
			assert!(int0_words(&int, &fams, &[pc1, leaves[1].clone()]).is_err(), "PC-1");
			let mut pc2 = leaves[0].clone();
			for i in 0..4 {
				pc2[10 + i] = pc2[6 + i];
			}
			assert!(int0_words(&int, &fams, &[pc2, leaves[1].clone()]).is_err(), "PC-2");
		}

		#[test]
		fn top0_refuses_other_kinds_foreign_keys_and_swapped_halves() {
			let mut rng = StdRng::seed_from_u64(32);
			let fams = families(&mut rng);
			let (int, top) = (int0(), main(Statement::Top0));
			let leaves = (0..4).map(|i| leaf_slot(&mut rng, &fams, i)).collect::<Vec<_>>();
			let lpis = leaves.iter().map(|w| native::leaf_pi(&pi_of_words(&w[..N_PUBLIC_WORDS]))).collect::<Vec<_>>();
			let host = pq(5);
			let (a, b2) = (int0_words(&int, &fams, &leaves[..2]).unwrap(), int0_words(&int, &fams, &leaves[2..]).unwrap());
			// `host`: the cell of slots A and T (the Internal provers of this test claim none).
			let run = |s: [Vec<Word>; 2], lpis: &[[u8; 32]], n: usize, host: [u8; 32]| witness(&top, &s, &fams, &Inputs::Top0 { n, lpis, recs: [host, Z, Z, host] });
			let honest = || [top0_slot(&mut StdRng::seed_from_u64(34), &fams, &a), top0_slot(&mut StdRng::seed_from_u64(35), &fams, &b2)];
			assert!(run(honest(), &lpis, 4, host).is_ok());
			// A slot of kind 2 (internal) or 0 (published) at a top-0 node.
			for f in [0u64, 1, 2] {
				let mut s = honest();
				*s[0].last_mut().unwrap() = Word::from_u64(f);
				let err = run(s, &lpis, 4, host).err().expect("refused");
				assert!(err.contains("child[0] is internal-0"), "f = {f}: {err}");
			}
			// A foreign KI0 or K0 in a child.
			for at in [UNIFORM_KI0 + 1, UNIFORM_K0] {
				let mut s = honest();
				s[1][at] = Word(s[1][at].0 ^ 1);
				assert!(run(s, &lpis, 4, host).is_err(), "word {at}");
			}
			// Swapped halves, a foreign leaf digest, a foreign host record, a false n.
			let h = honest();
			assert!(run([h[1].clone(), h[0].clone()], &lpis, 4, host).is_err());
			let mut bad = lpis.clone();
			bad[2][0] ^= 1;
			assert!(run(honest(), &bad, 4, host).is_err());
			// A foreign host record states another digest (the witness computes D from it).
			assert_ne!(run(honest(), &lpis, 4, [9u8; 32]).unwrap().1, run(honest(), &lpis, 4, host).unwrap().1);
			assert!(run(honest(), &lpis, 3, host).is_err());
			// A false fW at the top-0.
			let (values, _) = run(honest(), &lpis, 4, host).unwrap();
			let cs = top.recorded.circuit.constraint_system();
			let mut inout = values.inout().to_vec();
			inout[UNIFORM_FW] = Word::ZERO;
			assert!(cs.verify(&cs.value_vec_from_data(&inout, values.non_public())).is_err());
		}

		/// BC-6 in the level-0 pair: each internal-0 proof states its prover's record cell, the
		/// top-0 node's attr is `H_node-recs` over exactly those cells; one negative a clause.
		#[test]
		fn bc6_the_top0_node_binds_each_internal0_proof_to_its_record_cell() {
			let mut rng = StdRng::seed_from_u64(41);
			let fams = families(&mut rng);
			let (int, top) = (int0(), main(Statement::Top0));
			println!(
				"COUNT 0.5.1 internal-0 main AND {} public {}; top-0 main AND {} public {}",
				int.recorded.circuit.constraint_system().and_constraints.len(),
				int.recorded.circuit.constraint_system().n_inout,
				top.recorded.circuit.constraint_system().and_constraints.len(),
				top.recorded.circuit.constraint_system().n_inout
			);
			let cs = top.recorded.circuit.constraint_system();
			let leaves = (0..4).map(|i| leaf_slot(&mut rng, &fams, i)).collect::<Vec<_>>();
			let lpis = leaves.iter().map(|w| native::leaf_pi(&pi_of_words(&w[..N_PUBLIC_WORDS]))).collect::<Vec<_>>();
			let (a, x, y, t, other) = (pq(1), pq(2), pq(3), pq(4), pq(9));
			for n in 1..=4usize {
				let (l, r) = bvirt::native::split(n);
				let recs = [a, x, if r > 0 { y } else { Z }, t];
				let left = int0_words_c(&int, &fams, &leaves[..l], x).unwrap();
				let right = if r > 0 { int0_words_c(&int, &fams, &leaves[l..n], y).unwrap() } else { left.clone() };
				let slots = [top0_slot(&mut rng, &fams, &left), top0_slot(&mut rng, &fams, &right)];
				let d_of = |recs: &[[u8; 32]; 4]| native::sub_bundle_digest_of_lpis(0, &lpis[..n], &native::node_attr(recs));
				let run = |recs: [[u8; 32]; 4]| witness(&top, &slots, &fams, &Inputs::Top0 { n, lpis: &lpis, recs });
				let (values, d) = run(recs).unwrap();
				cs.verify(&values).unwrap();
				assert_eq!(d, d_of(&recs), "n = {n}");
				let (v, d_free) = run([other, x, recs[2], Z]).unwrap();
				cs.verify(&v).unwrap();
				assert_ne!(d_free, d, "c_A and c_T are free and reach the digest");
				let mut bad = vec![("another cell", [a, other, recs[2], t]), ("unclaimed in place of the cell", [a, Z, recs[2], t]), ("I1's cell in slot A", [x, a, recs[2], t])];
				if r > 0 {
					bad.extend([("another right cell", [a, x, other, t]), ("the Internal cells exchanged", [a, y, x, t])]);
				} else {
					bad.extend([("a non-zero absent slot", [a, x, y, t]), ("I1's cell in the absent slot", [a, Z, x, t])]);
				}
				for (what, list) in bad {
					let err = run(list).err().unwrap_or_else(|| panic!("n = {n}: {what} is refused"));
					assert!(err.contains("E[") || err.contains("BC-6"), "n = {n}: {what}: {err}");
					assert!(cs.verify(&with_digest(&top, &values, &d_of(&list))).is_err(), "n = {n}: {what}: forged public words");
				}
			}
		}

		/// A leaf slot carrying a given `pi` (a vector's leaf): its 44 public words and true claims.
		fn leaf_slot_of(rng: &mut StdRng, fams: &[Family], pi: &[u8; yugen_proof_b2::bundle::PI_BYTES]) -> Vec<Word> {
			let mut w = leaf_slot(rng, fams, 0);
			for (word, value) in w.iter_mut().zip(native::pi_words(pi)) {
				*word = Word::from_u64(value);
			}
			w
		}

		/// Task 2 of the 0.5.1 adoption and D-8 of `ab-statement-equivalence.md` at the main
		/// circuits: every mode-0 bundle vector of `vectors/0.5.1/bundle.json`, node by node,
		/// through internal-0 / top-0 (sub-bundles) and internal / top (merges), each Internal
		/// witness with its own record cell, every Top witness stating the vector's node digest and
		/// the root's `bstmt`; every constraint system verified on its witness (the statement chain:
		/// witnesses and constraint systems; the slots' claims are true claims, no proofs).
		#[test]
		fn every_mode0_bundle_vector_walks_through_the_four_main_circuits() {
			use yugen_proof_b2::bundle::{SLOT_I1, SLOT_I2, native::tree::{Tree, decode_tree_prefix}};
			struct Mains {
				int0: NodeMain,
				top0: NodeMain,
				int: NodeMain,
				top: NodeMain,
			}
			/// Returns the node's cells; `digests` gets every node's digest in preorder.
			fn walk(m: &Mains, rng: &mut StdRng, fams: &[Family], tree: &Tree, pis: &mut std::slice::Iter<'_, [u8; yugen_proof_b2::bundle::PI_BYTES]>, digests: &mut Vec<[u8; 32]>) -> Cells {
				let recs = tree.cells();
				let at = digests.len();
				digests.push(Z);
				let verify = |main: &NodeMain, values: &binius_core::constraint_system::ValueVec| main.recorded.circuit.constraint_system().verify(values).unwrap();
				let (cells, d) = match tree {
					Tree::Sub { count, .. } => {
						let leaves = pis.by_ref().take(*count).map(|pi| leaf_slot_of(rng, fams, pi)).collect::<Vec<_>>();
						let lpis = leaves.iter().map(|w| native::leaf_pi(&pi_of_words(&w[..N_PUBLIC_WORDS]))).collect::<Vec<_>>();
						let (l, r) = bvirt::native::split(*count);
						let left = int0_words_c(&m.int0, fams, &leaves[..l], recs[SLOT_I1]).unwrap();
						let right = if r > 0 { int0_words_c(&m.int0, fams, &leaves[l..], recs[SLOT_I2]).unwrap() } else { left.clone() };
						let slots = [top0_slot(rng, fams, &left), top0_slot(rng, fams, &right)];
						let (values, d) = witness(&m.top0, &slots, fams, &Inputs::Top0 { n: *count, lpis: &lpis, recs }).unwrap();
						verify(&m.top0, &values);
						(Cells { depth: 0, count: *count as u16, content: native::hvar(yugen_proof_b2::bundle::id::BUNDLE_LIST, &lpis.concat()), attr: native::node_attr(&recs), proofs: 1 + *count as u32 }, d)
					}
					Tree::Merge { kids, .. } => {
						let kids = kids.iter().map(|kid| walk(m, rng, fams, kid, pis, digests)).collect::<Vec<_>>();
						let (l, r) = bvirt::native::split(kids.len());
						// An internal node over published children: kind 0 (level 0) or 1 (merge).
						let words = |rng: &mut StdRng, half: &[Cells], cell: [u8; 32]| {
							let at = |j: usize| if j < half.len() { half[j] } else { half[0] };
							let slots = [0, 1].map(|j| vslot(rng, fams, &at(j), u64::from(at(j).depth > 0)));
							let (values, e) = witness(&m.int, &slots, fams, &Inputs::Internal { k: half.len(), children: half, cell }).unwrap();
							verify(&m.int, &values);
							assert_eq!(e, bvirt::native::commit_cells(half.len() as u16, half, &cell));
							values.inout()[..UNIFORM.n_public()].to_vec()
						};
						let left = words(rng, &kids[..l], recs[SLOT_I1]);
						let right = if r > 0 { words(rng, &kids[l..], recs[SLOT_I2]) } else { left.clone() };
						let slots = [top_slot(rng, fams, &left), top_slot(rng, fams, &right)];
						let (values, d) = witness(&m.top, &slots, fams, &Inputs::Top { k: kids.len(), children: &kids, recs }).unwrap();
						verify(&m.top, &values);
						let child_digests = kids.iter().map(|k| k.digest(0)).collect::<Vec<_>>();
						let cells = Cells {
							depth: 1 + kids.iter().map(|k| k.depth).max().unwrap(),
							count: kids.len() as u16,
							content: native::hvar(yugen_proof_b2::bundle::id::BUNDLE_KIDS, &child_digests.concat()),
							attr: native::node_attr(&recs),
							proofs: 1 + kids.iter().map(|k| k.proofs).sum::<u32>(),
						};
						(cells, d)
					}
				};
				assert_eq!(d, cells.digest(0), "the Top witness states the node's digest");
				digests[at] = d;
				cells
			}
			let mut rng = StdRng::seed_from_u64(51);
			let fams = families(&mut rng);
			let m = Mains { int0: int0(), top0: main(Statement::Top0), int: main(Statement::Internal), top: main(Statement::Top) };
			let path = format!("{}/vectors/0.5.1/bundle.json", env!("CARGO_MANIFEST_DIR"));
			let file: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
			assert_eq!(file["spec_version"], "0.5.1");
			let h32 = |v: &serde_json::Value| -> [u8; 32] { hex::decode(v.as_str().unwrap()).unwrap().try_into().unwrap() };
			let (mut n_bundles, mut n_nodes) = (0, 0);
			for v in file["vectors"].as_array().unwrap().iter().filter(|v| v["kind"] == "bundle" && v["auth_mode"] == 0) {
				let bytes = hex::decode(v["encoding"].as_str().unwrap()).unwrap();
				let (tree, _) = decode_tree_prefix(&bytes[2 + 129 * usize::from(bytes[1])..]).unwrap();
				let pis = v["transfers"].as_array().unwrap().iter().map(|t| hex::decode(t["pi_bytes"].as_str().unwrap()).unwrap().try_into().unwrap()).collect::<Vec<[u8; yugen_proof_b2::bundle::PI_BYTES]>>();
				let mut digests = Vec::new();
				let root = walk(&m, &mut rng, &fams, &tree, &mut pis.iter(), &mut digests);
				assert_eq!(root.digest(0), h32(&v["bstmt"]), "{}: bstmt", v["name"]);
				let expected = v["nodes_preorder"].as_array().unwrap().iter().map(|e| h32(&e["digest"])).collect::<Vec<_>>();
				assert_eq!(digests, expected, "{}: node digests", v["name"]);
				n_bundles += 1;
				n_nodes += digests.len();
			}
			assert_eq!((n_bundles, n_nodes), (16, 46));
			println!("WALK main circuits: {n_bundles} bundles, {n_nodes} nodes");
		}

		/// A published merge's internal node refuses an internal-0 child (kind 3).
		#[test]
		fn internal_refuses_an_internal0_child() {
			let mut rng = StdRng::seed_from_u64(36);
			let fams = families(&mut rng);
			let int = main(Statement::Internal);
			let kids = [level0_child(&mut rng, 0), level0_child(&mut rng, 1)];
			let bad = [slot_with(&mut rng, &fams, words_of_digest(&kids[0].digest(0)), 3, 0), vslot(&mut rng, &fams, &kids[1], 0)];
			let err = witness(&int, &bad, &fams, &Inputs::Internal { k: 2, children: &kids, cell: Z }).err().expect("refused");
			assert!(err.contains("child[0] is published"), "{err}");
		}
	}
}
