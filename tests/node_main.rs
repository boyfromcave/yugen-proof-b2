//! The main circuit of a bundle node (`src/node.rs`) on its own: the statement, the batching
//! of the slots' claims to one per shape, the lift mode, and a mutation pass. The slots here
//! are their public words only (claims that hold on small families); the slot circuits and
//! real proofs are run by `examples/recbench.rs`.
#![cfg(feature = "recursion")]

use binius_core::word::Word;
use binius_field::Field;
use binius_verifier::config::B128;
use rand::{RngExt, SeedableRng, rngs::StdRng};
use yugen_proof_b2::{
	batch::{Claim, Family, powers},
	bundle::{Rules, digest_of_words, native},
	node::{Cells, GroupKind, GroupSpec, Inputs, LeafLayout, NodeMain, SlotKind, Statement, carried_claims},
	witness04::Public,
};

mod common;

fn rand_elem(rng: &mut StdRng) -> B128 {
	let words: [u64; yugen_proof_b2::node::EW] = std::array::from_fn(|_| rng.random::<u64>());
	binius_field::arch::challenge_from_words(&words)
}

fn random(rng: &mut StdRng, n: usize) -> Vec<B128> {
	(0..n).map(|_| rand_elem(rng)).collect()
}

fn family(rng: &mut StdRng, n_vars: usize, n_sets: usize) -> Family {
	Family {
		stamped: Vec::new(),
		phased: None,
		n_vars,
		sets: (0..n_sets).map(|_| (0..300).map(|_| rng.random::<u128>() & ((1 << n_vars) - 1)).collect()).collect(),
	}
}

fn words(elems: &[B128]) -> Vec<Word> {
	elems
		.iter()
		.flat_map(|&e| binius_recursion::symbolic::elem_words(e).map(Word::from_u64))
		.collect()
}

const LEAF: LeafLayout = LeafLayout { n_inner_vars: 9, n_r_x: 5, n_point: [4, 3, 6] };

fn leaf_families(rng: &mut StdRng) -> Vec<Family> {
	let mut families = vec![family(rng, LEAF.n_inner_vars, 1)];
	families.extend(LEAF.n_point.map(|n| family(rng, n + LEAF.n_r_x, 3)));
	families
}

/// The claim elements of a leaf slot, all four claims true.
fn leaf_claims(rng: &mut StdRng, families: &[Family]) -> Vec<B128> {
	let inner = random(rng, LEAF.n_inner_vars);
	let mut elems = inner.clone();
	elems.push(families[0].evaluate(&inner)[0]);
	let r_x = random(rng, LEAF.n_r_x);
	let lambda = rand_elem(rng);
	elems.extend(&r_x);
	elems.push(lambda);
	for (s, n) in LEAF.n_point.into_iter().enumerate() {
		let point = random(rng, n);
		let values = families[1 + s].evaluate(&[point.clone(), r_x.clone()].concat());
		elems.extend(&point);
		elems.push(values.iter().zip(powers(&lambda, 3)).map(|(&v, w)| v * w).sum());
	}
	elems
}

fn leaves() -> Vec<Public> {
	common::load04("0.4.5", "statement")
		.iter()
		.filter(|v| v["name"].as_str().unwrap().starts_with("valid-shape"))
		.map(|v| Public::from_json(&v["public"]).unwrap())
		.collect()
}

#[test]
fn a_sub_bundle_main_carries_four_claims_whatever_its_capacity() {
	let mut rng = StdRng::seed_from_u64(21);
	let families = leaf_families(&mut rng);
	let family_refs = families.iter().collect::<Vec<_>>();
	let leaves = leaves();
	let host_rec = native::unclaimed_attr();
	let mut n_public = Vec::new();
	// 1, 2 and the shape's largest (5 at 16/16/3 was an interior capacity; 4 under 4/4/5).
	for capacity in [1, 2, yugen_proof_b2::bundle::BUNDLE_LEAVES_MAX.min(5)] {
		let main = NodeMain::build(Statement::SubBundle, 0, capacity, SlotKind::Leaf(LEAF));
		let slots = (0..capacity)
			.map(|i| {
				let mut slot = leaves[i % leaves.len()].words().into_iter().map(Word::from_u64).collect::<Vec<_>>();
				slot.extend(words(&leaf_claims(&mut rng, &families)));
				slot
			})
			.collect::<Vec<_>>();
		let slot_refs = slots.iter().map(Vec::as_slice).collect::<Vec<_>>();
		for n in [1, capacity] {
			let (values, digest) = main.witness(&slot_refs, &family_refs, &Inputs::SubBundle { n, attr: host_rec }).unwrap();
			let pis = leaves.iter().cycle().take(n).map(native::pi_bytes).collect::<Vec<_>>();
			assert_eq!(digest, native::sub_bundle_digest(0, &pis, &host_rec));
			assert_eq!(digest_of_words(&values.inout()[..4]), digest);
			// One claim per shape leaves the node, and each holds.
			let carried = carried_claims(&main.kind, values.inout());
			assert_eq!(carried.len(), 4);
			for (claim, family) in carried.iter().zip(&families) {
				assert!(claim.holds(family), "capacity {capacity}: a carried claim");
			}
		}
		n_public.push(main.recorded.circuit.constraint_system().n_inout);

		// One false claim in one slot, of each of the four kinds: no satisfying assignment.
		let at = [LEAF.n_inner_vars, LEAF.n_inner_vars + 1 + LEAF.n_r_x + 1 + LEAF.n_point[0]];
		for position in at {
			let mut bad = slots.clone();
			let word = yugen_proof_b2::bundle::N_PUBLIC_WORDS + yugen_proof_b2::node::EW * position;
			bad[capacity - 1][word] = Word(bad[capacity - 1][word].0 ^ 1);
			let bad_refs = bad.iter().map(Vec::as_slice).collect::<Vec<_>>();
			assert!(
				main.witness(&bad_refs, &family_refs, &Inputs::SubBundle { n: capacity, attr: host_rec }).is_err(),
				"capacity {capacity}: a false claim at element {position}"
			);
		}
	}
	assert!(n_public.windows(2).all(|pair| pair[0] == pair[1]), "public words by capacity: {n_public:?}");
	println!("NODEMAIN sub-bundle public words at capacities 1, 2, 5: {n_public:?}");
}

/// A level-1 slot: `[D | the four carried leaf claims | the child proof's wiring claim]`.
fn level1_kind() -> SlotKind {
	SlotKind::Node {
		carried: SlotKind::Leaf(LEAF).groups(),
		own: GroupSpec { kind: GroupKind::Wiring, n_vars: 11 },
	}
}

fn node_slot(rng: &mut StdRng, kind: &SlotKind, families: &[Family], digest: &[u8; 32]) -> Vec<Word> {
	let mut slot = yugen_proof_b2::bundle::words_of_digest(digest).to_vec();
	for (group, family) in kind.groups().iter().zip(families) {
		let point = random(rng, group.n_vars);
		let mu = rand_elem(rng);
		let weights = if group.kind == GroupKind::Wiring { vec![B128::ONE] } else { powers(&mu, 3) };
		let value = family.evaluate(&point).iter().zip(&weights).map(|(&v, &w)| v * w).sum();
		slot.extend(words(&group.encode(&Claim { point, weights, value })));
	}
	slot
}

fn sub_cells(rng: &mut StdRng, count: u16) -> Cells {
	let mut content = [0u8; 32];
	rng.fill(&mut content);
	Cells { depth: 0, count, content, attr: native::unclaimed_attr(), proofs: 1 + u32::from(count) }
}

#[test]
fn a_merge_main_merges_lifts_and_refuses() {
	let mut rng = StdRng::seed_from_u64(22);
	let kind = level1_kind();
	let mut families = leaf_families(&mut rng);
	families.push(family(&mut rng, 11, 1));
	let family_refs = families.iter().collect::<Vec<_>>();
	let capacity = 3;
	let main = NodeMain::build(Statement::Merge, 0, capacity, kind.clone());
	assert_eq!(main.groups().len(), 5);

	// Children of differing depth cells: a sub-bundle, a node that states depth 1, and again
	// the sub-bundle in the unused slot.
	let sub = sub_cells(&mut rng, 4);
	let mut deeper = sub_cells(&mut rng, 2);
	deeper.depth = 1;
	deeper.attr = [0u8; 32];
	deeper.proofs = 9;
	let children = [sub, deeper, sub];
	let slots = children.iter().map(|c| node_slot(&mut rng, &kind, &families, &c.digest(0))).collect::<Vec<_>>();
	let slot_refs = slots.iter().map(Vec::as_slice).collect::<Vec<_>>();

	// A merge of the first two: depth 1 + max(0, 1), proofs 1 + 5 + 9.
	let (values, digest) = main.witness(&slot_refs, &family_refs, &Inputs::Merge { k: 2, children: &children }).unwrap();
	assert_eq!(digest, native::merge_digest(2, 0, &[sub.digest(0), deeper.digest(0)], 15));
	assert_eq!(digest_of_words(&values.inout()[..4]), digest);
	for (claim, family) in carried_claims(&main.kind, values.inout()).iter().zip(&families) {
		assert!(claim.holds(family));
	}
	// A merge of one: depth 1, proofs 6.
	let (_, one) = main.witness(&slot_refs, &family_refs, &Inputs::Merge { k: 1, children: &children }).unwrap();
	assert_eq!(one, native::merge_digest(1, 0, &[sub.digest(0)], 6));

	// Lift: the node in slot 0 again, one level up; its digest, depth cell and proof count
	// are unchanged.
	let lifted_slots = vec![slots[0].clone(); capacity];
	let lifted_refs = lifted_slots.iter().map(Vec::as_slice).collect::<Vec<_>>();
	let (values, lifted) = main.witness(&lifted_refs, &family_refs, &Inputs::Lift { child: sub }).unwrap();
	assert_eq!(lifted, sub.digest(0));
	assert_eq!(digest_of_words(&values.inout()[..4]), sub.digest(0));

	// Refused: cells that are not the proof's digest (depth, count, proofs, content), a child
	// that states depth 3 or 2^17 proofs, a false carried claim, a false wiring claim.
	let refused = |children: &[Cells; 3], slots: &[Vec<Word>], k: usize| {
		let refs = slots.iter().map(Vec::as_slice).collect::<Vec<_>>();
		main.witness(&refs, &family_refs, &Inputs::Merge { k, children }).is_err()
	};
	for change in 0..4 {
		let mut wrong = children;
		match change {
			0 => wrong[0].depth = 1,
			1 => wrong[0].count += 1,
			2 => wrong[0].proofs += 1,
			_ => wrong[0].content[3] ^= 1,
		}
		assert!(refused(&wrong, &slots, 2), "cells changed ({change}) under a proof for the digest");
	}
	// A child one above BC-3's bound (3 under 16/16/3, 5 under 4/4/5).
	for (depth, proofs) in [(yugen_proof_b2::bundle::CHILD_DEPTH_MAX as u8 + 1, 9u32), (1, 1 << 17)] {
		let mut wrong = children;
		wrong[1].depth = depth;
		wrong[1].proofs = proofs;
		let mut wrong_slots = slots.clone();
		wrong_slots[1] = node_slot(&mut rng, &kind, &families, &wrong[1].digest(0));
		assert!(refused(&wrong, &wrong_slots, 2), "a child of depth {depth} with {proofs} proofs");
	}
	for word in [4 + yugen_proof_b2::node::EW * 3, slots[0].len() - 1] {
		let mut wrong_slots = slots.clone();
		wrong_slots[1][word] = Word(wrong_slots[1][word].0 ^ 1);
		assert!(refused(&children, &wrong_slots, 2), "a false claim at word {word}");
	}
	// A lift cannot change the node: slot 0 holding another node than the cells.
	assert!(main.witness(&slot_refs, &family_refs, &Inputs::Lift { child: deeper }).is_err());

	// Mutation pass on the merge circuit: each rule off alone accepts what the circuit refuses.
	let full = Rules::default();
	let mutant = |rules: Rules| NodeMain::build_with(Statement::Merge, 0, capacity, kind.clone(), rules);
	let mut caught = Vec::new();
	{
		// child_binding: cells of another node under slot 0's proof.
		let mut wrong = children;
		wrong[0].content[3] ^= 1;
		let accepts = mutant(Rules { child_binding: false, ..full })
			.witness(&slot_refs, &family_refs, &Inputs::Merge { k: 2, children: &wrong })
			.is_ok();
		assert!(accepts && refused(&wrong, &slots, 2));
		caught.push("child_binding");
	}
	{
		// proofs_bound: a child that states 2^17 proofs. (The depth bound, the depth rule, the
		// count range, the occupancy mask and the proof sum are the gadget's own rules, each
		// shown needed on the same gadget by `tests/bundle_statement.rs`.)
		let mut wrong = children;
		wrong[1].proofs = 1 << 17;
		let mut wrong_slots = slots.clone();
		wrong_slots[1] = node_slot(&mut rng, &kind, &families, &wrong[1].digest(0));
		let refs = wrong_slots.iter().map(Vec::as_slice).collect::<Vec<_>>();
		let accepts = mutant(Rules { proofs_bound: false, ..full })
			.witness(&refs, &family_refs, &Inputs::Merge { k: 2, children: &wrong })
			.is_ok();
		assert!(accepts && refused(&wrong, &wrong_slots, 2));
		caught.push("proofs_bound");
	}
	{
		// lift: without the mode a lift has no satisfying assignment (the circuit only merges).
		let lifts = mutant(Rules { lift: false, ..full }).witness(&lifted_refs, &family_refs, &Inputs::Lift { child: sub });
		assert!(lifts.is_err());
		caught.push("lift");
	}
	assert_eq!(caught, ["child_binding", "proofs_bound", "lift"]);
}
