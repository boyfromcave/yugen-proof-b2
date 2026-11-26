//! The mode byte through the node circuits at the statement level (specification 15.8,
//! SPEC-88): a mode-1 sub-bundle over the public words of mode-1 leaves, a merge and a lift in
//! mode 1, and no mixed bundle: a leaf of the other mode has no satisfying assignment in a used
//! or an unused slot (PC-1 in BC-1), and neither has a child whose digest was made with the
//! other mode (BC-3). The leaves are the valid mode-1 vectors of `statement.json`, which
//! `tests/wallet_mode1_vectors.rs` proves with the mode-1 leaf circuit; the slots here are
//! public words only, as in `tests/node_main.rs`.
#![cfg(feature = "recursion")]

use binius_core::word::Word;
use binius_field::Field;
use binius_frontend::{CircuitBuilder, Wire};
use binius_verifier::config::B128;
use rand::{RngExt, SeedableRng, rngs::StdRng};
use yugen_proof_b2::{
	batch::{Claim, Family, powers},
	bundle::{ChildCells, Rules, digest_of_words, merge_statement_with, native, sub_bundle_statement_with, words_of_digest},
	node::{Cells, GroupKind, GroupSpec, Inputs, LeafLayout, NodeMain, SlotKind, Statement},
	witness04::Public,
};

mod common;

type H32 = [u8; 32];
type Pi = [u8; yugen_proof_b2::bundle::PI_BYTES];

/// The statement words of the valid mode-1 vectors as the 0.4 mode-1 leaf circuit
/// (`statement04m1`, D-1) states them: each vector's witness filled into that circuit, which
/// holds, and its 44 public words read back (parameters 30: the node's mode-1 slots carry the
/// mode-1 leaf circuit's own public input, not the vector's words alone).
fn mode1_leaf_words() -> Vec<(Public, Vec<Word>)> {
	use yugen_proof_b2::{statement04m1 as s1, witness04m1::{Witness1, fill}};
	let st = s1::build(false);
	let out = common::load04("0.4.5", "statement")
		.iter()
		.filter(|v| v["expect"] == "ok" && v["public"]["auth_mode"] == 1)
		.map(|v| {
			let p = Public::from_json(&v["public"]).unwrap();
			let w = Witness1::from_json(&v["witness"]).unwrap();
			let values = fill(&st, &p, &w.raw(&p)).unwrap_or_else(|e| panic!("{}: {e:?}", v["name"]));
			st.circuit.constraint_system().verify(&values).unwrap();
			let inout = values.inout().to_vec();
			assert_eq!(inout, p.words().into_iter().map(Word::from_u64).collect::<Vec<_>>(), "the circuit states the vector's words");
			(p, inout)
		})
		.collect::<Vec<_>>();
	assert_eq!(out.len(), 7);
	out
}

/// The public inputs of the valid vectors of one mode.
fn leaves(mode: u64) -> Vec<Public> {
	common::load04("0.4.5", "statement")
		.iter()
		.filter(|v| v["expect"] == "ok" && v["public"]["auth_mode"] == mode)
		.map(|v| Public::from_json(&v["public"]).unwrap())
		.filter(|p| p.precheck(mode).is_ok())
		.collect()
}

// ---- The statement gadgets alone (as tests/bundle_statement.rs builds them) ----

struct SubCircuit {
	circuit: binius_frontend::Circuit,
	leaves: Vec<Vec<Wire>>,
	n: Wire,
	host_rec: [Wire; 4],
	out: [Wire; 4],
}

fn sub_circuit(mode: u8, capacity: usize, rules: Rules) -> SubCircuit {
	let b = CircuitBuilder::new();
	let leaves = (0..capacity).map(|_| (0..yugen_proof_b2::bundle::N_PUBLIC_WORDS).map(|_| b.add_witness()).collect::<Vec<_>>()).collect::<Vec<_>>();
	let n = b.add_witness();
	let host_rec: [Wire; 4] = std::array::from_fn(|_| b.add_witness());
	let out: [Wire; 4] = std::array::from_fn(|_| b.add_inout());
	let computed = sub_bundle_statement_with(&b, mode, &leaves, n, &host_rec, rules);
	for (i, (&o, c)) in out.iter().zip(computed).enumerate() {
		b.assert_eq(format!("D[{i}]"), o, c);
	}
	SubCircuit { circuit: b.build(), leaves, n, host_rec, out }
}

impl SubCircuit {
	/// `Ok` when the circuit holds for these leaves (one per slot), count, record and digest;
	/// `Err` carries the failed assertions.
	fn check(&self, pis: &[Pi], n: u64, host_rec: &H32, digest: &H32) -> Result<(), String> {
		assert_eq!(pis.len(), self.leaves.len());
		let mut w = self.circuit.new_witness_filler();
		for (wires, pi) in self.leaves.iter().zip(pis) {
			for (&wire, word) in wires.iter().zip(native::pi_words(pi)) {
				w[wire] = Word::from_u64(word);
			}
		}
		w[self.n] = Word::from_u64(n);
		for (&wire, word) in self.host_rec.iter().zip(words_of_digest(host_rec)) {
			w[wire] = word;
		}
		for (&wire, word) in self.out.iter().zip(words_of_digest(digest)) {
			w[wire] = word;
		}
		self.circuit.populate_wire_witness(&mut w).map_err(|e| e.to_string())?;
		assert_eq!(digest_of_words(&w.into_value_vec().inout()[..4]), *digest);
		Ok(())
	}

	fn holds(&self, pis: &[Pi], n: u64, host_rec: &H32, digest: &H32) -> bool {
		self.check(pis, n, host_rec, digest).is_ok()
	}
}

/// The leaves of `used` followed by repeats of the first, as a host fills unused slots.
fn padded(used: &[Pi], capacity: usize) -> Vec<Pi> {
	let mut all = used.to_vec();
	all.resize(capacity, used[0]);
	all
}

#[test]
fn a_mode1_sub_bundle_statement_holds_over_mode1_leaves_and_no_other() {
	let mode1 = leaves(1).iter().map(native::pi_bytes).collect::<Vec<_>>();
	let mode0 = leaves(0).iter().map(native::pi_bytes).collect::<Vec<_>>();
	assert_eq!((mode1.len(), mode0.len()), (7, 13), "0.4.5 vectors");
	assert!(mode1.iter().all(|pi| pi[yugen_proof_b2::bundle::AUTH_MODE_BYTE] == 1) && mode0.iter().all(|pi| pi[yugen_proof_b2::bundle::AUTH_MODE_BYTE] == 0));
	let rec = native::unclaimed_attr();
	let full = Rules::default();
	let no_pc1 = Rules { pc1: false, ..full };
	let mut n_refused = 0;
	for capacity in [1usize, 4, yugen_proof_b2::bundle::BUNDLE_LEAVES_MAX] {
		let circuit = sub_circuit(1, capacity, full);
		let mutant = sub_circuit(1, capacity, no_pc1);
		let other = sub_circuit(0, capacity, full);
		for n in [1, capacity.min(mode1.len())] {
			let used = &mode1[..n];
			let all = padded(used, capacity);
			let digest = native::sub_bundle_digest(1, used, &rec);
			assert!(circuit.holds(&all, n as u64, &rec, &digest), "capacity {capacity}, n {n}");
			// The node digest carries the mode: the same leaves under mode 0 have another
			// statement, and the mode-1 circuit does not hold for it.
			let digest0 = native::sub_bundle_digest(0, used, &rec);
			assert_ne!(digest, digest0);
			assert!(!circuit.holds(&all, n as u64, &rec, &digest0));
			// The mode-0 circuit holds for neither: its leaves are of the other mode.
			assert!(!other.holds(&all, n as u64, &rec, &digest0) && !other.holds(&all, n as u64, &rec, &digest));

			// A mode-0 leaf in a used slot: a valid mode-0 leaf, and the same mode-1 leaf with
			// its mode byte cleared. The digest is the one of the list as it then is, so only
			// PC-1 stands in the way; the mutant without PC-1 holds.
			let mut cleared = used[n - 1];
			cleared[yugen_proof_b2::bundle::AUTH_MODE_BYTE] = 0;
			for foreign in [mode0[1], cleared] {
				let mut mixed = used.to_vec();
				mixed[n - 1] = foreign;
				let all = padded(&mixed, capacity);
				let digest = native::sub_bundle_digest(1, &mixed, &rec);
				let err = circuit.check(&all, n as u64, &rec, &digest).expect_err("a mode-0 leaf in a used slot");
				assert!(err.contains("PC-1") && !err.contains("D["), "{err}");
				assert!(mutant.holds(&all, n as u64, &rec, &digest));
				n_refused += 1;
			}
			// A mode-0 leaf in an unused slot: nothing of it reaches the digest, and still
			// there is no satisfying assignment.
			if n < capacity {
				let mut all = padded(used, capacity);
				all[capacity - 1] = mode0[1];
				let err = circuit.check(&all, n as u64, &rec, &digest).expect_err("a mode-0 leaf in an unused slot");
				assert!(err.contains("PC-1") && !err.contains("D["), "{err}");
				assert!(mutant.holds(&all, n as u64, &rec, &digest));
				n_refused += 1;
			}
		}
		// The reverse: a mode-1 leaf in a mode-0 sub-bundle, used and unused slot.
		let no_pc1_mode0 = sub_circuit(0, capacity, no_pc1);
		let mut mixed = vec![mode0[1]];
		mixed[0] = mode1[0];
		let digest = native::sub_bundle_digest(0, &mixed, &rec);
		let all = padded(&mixed, capacity);
		assert!(!other.holds(&all, 1, &rec, &digest) && no_pc1_mode0.holds(&all, 1, &rec, &digest));
		n_refused += 1;
		if capacity > 1 {
			let digest = native::sub_bundle_digest(0, &mode0[1..2], &rec);
			let mut all = padded(&mode0[1..2], capacity);
			all[capacity - 1] = mode1[0];
			assert!(!other.holds(&all, 1, &rec, &digest) && no_pc1_mode0.holds(&all, 1, &rec, &digest));
			n_refused += 1;
		}
	}
	println!("mixed sub-bundles refused by PC-1 alone: {n_refused}");
}

struct MergeCircuit {
	circuit: binius_frontend::Circuit,
	children: Vec<ChildCells>,
	k: Wire,
	out: [Wire; 4],
	/// The child digests the circuit recomputes, forced public for the test to read.
	child_digests: Vec<[Wire; 4]>,
}

fn merge_circuit(mode: u8, capacity: usize) -> MergeCircuit {
	let b = CircuitBuilder::new();
	let out: [Wire; 4] = std::array::from_fn(|_| b.add_inout());
	let child_digests: Vec<[Wire; 4]> = (0..capacity).map(|_| std::array::from_fn(|_| b.add_inout())).collect();
	let children = (0..capacity)
		.map(|_| ChildCells {
			depth: b.add_witness(),
			count: b.add_witness(),
			content: std::array::from_fn(|_| b.add_witness()),
			attr: std::array::from_fn(|_| b.add_witness()),
			proofs: b.add_witness(),
		})
		.collect::<Vec<_>>();
	let k = b.add_witness();
	let (computed, digests) = merge_statement_with(&b, mode, &children, k, Rules::default());
	for (i, (&o, c)) in out.iter().zip(computed).enumerate() {
		b.assert_eq(format!("D[{i}]"), o, c);
	}
	for (c, (public, computed)) in child_digests.iter().zip(&digests).enumerate() {
		for i in 0..4 {
			b.assert_eq(format!("child[{c}].D[{i}]"), public[i], computed[i]);
		}
	}
	MergeCircuit { circuit: b.build(), children, k, out, child_digests }
}

impl MergeCircuit {
	/// Whether the circuit holds for these cells, the digests claimed for the children (what
	/// their proofs would be proofs for) and the merge's digest.
	fn holds(&self, cells: &[Cells], k: u64, child_digests: &[H32], digest: &H32) -> bool {
		let mut w = self.circuit.new_witness_filler();
		for (wires, child) in self.children.iter().zip(cells) {
			w[wires.depth] = Word::from_u64(u64::from(child.depth));
			w[wires.count] = Word::from_u64(u64::from(child.count));
			w[wires.proofs] = Word::from_u64(u64::from(child.proofs));
			for (&wire, word) in wires.content.iter().zip(words_of_digest(&child.content)) {
				w[wire] = word;
			}
			for (&wire, word) in wires.attr.iter().zip(words_of_digest(&child.attr)) {
				w[wire] = word;
			}
		}
		w[self.k] = Word::from_u64(k);
		for (&wire, word) in self.out.iter().zip(words_of_digest(digest)) {
			w[wire] = word;
		}
		for (wires, d) in self.child_digests.iter().zip(child_digests) {
			for (&wire, word) in wires.iter().zip(words_of_digest(d)) {
				w[wire] = word;
			}
		}
		self.circuit.populate_wire_witness(&mut w).is_ok()
	}
}

/// The cells of the sub-bundle of these leaves.
fn cells_of(pis: &[Pi], rec: &H32) -> Cells {
	let lpis = pis.iter().map(native::leaf_pi).collect::<Vec<_>>();
	Cells {
		depth: 0,
		count: pis.len() as u16,
		content: native::hvar(yugen_proof_b2::bundle::id::BUNDLE_LIST, &lpis.concat()),
		attr: *rec,
		proofs: 1 + pis.len() as u32,
	}
}

#[test]
fn a_mode1_merge_statement_takes_mode1_children_only() {
	let mode1 = leaves(1).iter().map(native::pi_bytes).collect::<Vec<_>>();
	let rec = native::unclaimed_attr();
	// Two mode-1 sub-bundles and the first again in the unused slot.
	let (a, c) = (cells_of(&mode1[..4], &rec), cells_of(&mode1[4..], &rec));
	assert_eq!(a.digest(1), native::sub_bundle_digest(1, &mode1[..4], &rec));
	let cells = [a, c, a];
	let merge1 = merge_circuit(1, 3);
	let merge0 = merge_circuit(0, 3);
	let of = |mode: u8| cells.iter().map(|x| x.digest(mode)).collect::<Vec<_>>();
	let merged = |mode: u8, children: &[H32]| native::merge_digest(1, mode, children, 1 + a.proofs + c.proofs);

	// The mode-1 merge of the two mode-1 children.
	let d1 = merged(1, &of(1)[..2]);
	assert!(merge1.holds(&cells, 2, &of(1), &d1));
	// Another bstmt under the other mode (15.8), and neither circuit holds for the other's.
	let d0 = merged(0, &of(0)[..2]);
	assert_ne!(d1, d0);
	assert!(merge0.holds(&cells, 2, &of(0), &d0));
	assert!(!merge1.holds(&cells, 2, &of(1), &d0) && !merge0.holds(&cells, 2, &of(0), &d1));

	// A child digest made with the other mode: the circuit recomputes every child's digest with
	// its own mode, so a proof for the mode-0 digest of the same cells is a proof for another
	// statement. In a used slot (0, 1) and in the unused one (2); and the merge digest over
	// the children's mode-0 digests is not the circuit's either.
	for slot in 0..3 {
		let mut mixed = of(1);
		mixed[slot] = cells[slot].digest(0);
		assert_ne!(mixed[slot], of(1)[slot]);
		assert!(!merge1.holds(&cells, 2, &mixed, &d1), "mode-0 child digest in slot {slot}");
		let over_mixed = merged(1, &mixed[..2]);
		assert!(!merge1.holds(&cells, 2, &mixed, &over_mixed), "slot {slot}: merge over the mixed digests");
		assert!(!merge1.holds(&cells, 2, &of(1), &over_mixed) || slot == 2, "slot {slot}");
		// The reverse under the mode-0 merge.
		let mut mixed0 = of(0);
		mixed0[slot] = cells[slot].digest(1);
		assert!(!merge0.holds(&cells, 2, &mixed0, &d0), "mode-1 child digest in slot {slot} under mode 0");
	}
}

// ---- The node main circuits (src/node.rs) in mode 1 ----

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

fn leaf_slot(rng: &mut StdRng, families: &[Family], leaf: &Public) -> Vec<Word> {
	leaf_slot_of(rng, families, leaf.words().into_iter().map(Word::from_u64).collect())
}

/// A leaf slot over a leaf circuit's public words.
fn leaf_slot_of(rng: &mut StdRng, families: &[Family], statement: Vec<Word>) -> Vec<Word> {
	let mut slot = statement;
	slot.extend(words(&leaf_claims(rng, families)));
	slot
}

#[test]
fn a_mode1_sub_bundle_main_takes_mode1_leaves_only() {
	let mut rng = StdRng::seed_from_u64(31);
	let families = leaf_families(&mut rng);
	let family_refs = families.iter().collect::<Vec<_>>();
	let (mode1, mode0) = (leaves(1), leaves(0));
	let host_rec = native::unclaimed_attr();
	let capacity = 4;
	let main = NodeMain::build(Statement::SubBundle, 1, capacity, SlotKind::Leaf(LEAF));
	let mutant = NodeMain::build_with(Statement::SubBundle, 1, capacity, SlotKind::Leaf(LEAF), Rules { pc1: false, ..Rules::default() });
	let main0 = NodeMain::build(Statement::SubBundle, 0, capacity, SlotKind::Leaf(LEAF));
	let slots_of = |rng: &mut StdRng, list: &[&Public]| list.iter().map(|p| leaf_slot(rng, &families, p)).collect::<Vec<_>>();
	let run = |main: &NodeMain, slots: &[Vec<Word>], n: usize| {
		let refs = slots.iter().map(Vec::as_slice).collect::<Vec<_>>();
		main.witness(&refs, &family_refs, &Inputs::SubBundle { n, attr: host_rec })
	};

	// Mode-1 leaves in every slot, counts 1, 3 and the capacity: the slots carry the 0.4
	// mode-1 leaf circuit's public words.
	let m1 = mode1_leaf_words();
	assert!(m1.iter().zip(&mode1).all(|((p, _), q)| native::pi_bytes(p) == native::pi_bytes(q)));
	let all1 = m1[..4].iter().map(|(_, w)| leaf_slot_of(&mut rng, &families, w.clone())).collect::<Vec<_>>();
	for n in [1, 3, capacity] {
		let (values, digest) = run(&main, &all1, n).unwrap();
		let pis = mode1[..n].iter().map(native::pi_bytes).collect::<Vec<_>>();
		assert_eq!(digest, native::sub_bundle_digest(1, &pis, &host_rec));
		assert_eq!(digest_of_words(&values.inout()[..4]), digest);
		assert_ne!(digest, native::sub_bundle_digest(0, &pis, &host_rec));
		// The same slots under the mode-0 circuit: refused.
		assert!(run(&main0, &all1, n).is_err());
	}
	// A mode-0 leaf in a used slot (1 of 3) and in an unused slot (3 of 3 used): refused, and
	// accepted by the circuit without PC-1 (the node's witness takes the digest of the list as
	// it is, under the circuit's mode).
	for (at, n) in [(1usize, 3usize), (3, 3), (0, 1), (2, 1)] {
		let mut list = vec![&mode1[0], &mode1[1], &mode1[2], &mode1[3]];
		list[at] = &mode0[1];
		let mixed = slots_of(&mut rng, &list);
		assert!(run(&main, &mixed, n).is_err(), "a mode-0 leaf in slot {at} of a mode-1 sub-bundle of {n}");
		assert!(run(&mutant, &mixed, n).is_ok(), "slot {at}, n {n}: refused by something other than PC-1");
		// And a mode-1 leaf in a mode-0 sub-bundle.
		let mut list = vec![&mode0[0], &mode0[1], &mode0[2], &mode0[4]];
		assert!(run(&main0, &slots_of(&mut rng, &list), n).is_ok());
		list[at] = &mode1[0];
		assert!(run(&main0, &slots_of(&mut rng, &list), n).is_err(), "a mode-1 leaf in slot {at} of a mode-0 sub-bundle of {n}");
	}
}

/// A level-1 slot: `[D | the four carried leaf claims | the child proof's wiring claim]`.
fn level1_kind() -> SlotKind {
	SlotKind::Node { carried: SlotKind::Leaf(LEAF).groups(), own: GroupSpec { kind: GroupKind::Wiring, n_vars: 11 } }
}

fn node_slot(rng: &mut StdRng, kind: &SlotKind, families: &[Family], digest: &[u8; 32]) -> Vec<Word> {
	let mut slot = words_of_digest(digest).to_vec();
	for (group, family) in kind.groups().iter().zip(families) {
		let point = random(rng, group.n_vars);
		let mu = rand_elem(rng);
		let weights = if group.kind == GroupKind::Wiring { vec![B128::ONE] } else { powers(&mu, 3) };
		let value = family.evaluate(&point).iter().zip(&weights).map(|(&v, &w)| v * w).sum();
		slot.extend(words(&group.encode(&Claim { point, weights, value })));
	}
	slot
}

#[test]
fn a_mode1_merge_main_merges_and_lifts_mode1_children_only() {
	let mut rng = StdRng::seed_from_u64(32);
	let kind = level1_kind();
	let mut families = leaf_families(&mut rng);
	families.push(family(&mut rng, 11, 1));
	let family_refs = families.iter().collect::<Vec<_>>();
	let capacity = 3;
	let main = NodeMain::build(Statement::Merge, 1, capacity, kind.clone());
	let main0 = NodeMain::build(Statement::Merge, 0, capacity, kind.clone());
	let unbound = NodeMain::build_with(Statement::Merge, 1, capacity, kind.clone(), Rules { child_binding: false, ..Rules::default() });

	// Two mode-1 sub-bundles of the vectors' leaves, and the first again in the unused slot.
	let mode1 = leaves(1).iter().map(native::pi_bytes).collect::<Vec<_>>();
	let rec = native::unclaimed_attr();
	let (a, c) = (cells_of(&mode1[..4], &rec), cells_of(&mode1[4..], &rec));
	let children = [a, c, a];
	let slots_for = |rng: &mut StdRng, modes: [u8; 3]| {
		children.iter().zip(modes).map(|(x, mode)| node_slot(rng, &kind, &families, &x.digest(mode))).collect::<Vec<_>>()
	};
	let run = |main: &NodeMain, slots: &[Vec<Word>], inputs: &Inputs<'_>| {
		let refs = slots.iter().map(Vec::as_slice).collect::<Vec<_>>();
		main.witness(&refs, &family_refs, inputs)
	};
	let merge = Inputs::Merge { k: 2, children: &children };

	let slots1 = slots_for(&mut rng, [1, 1, 1]);
	let (values, digest) = run(&main, &slots1, &merge).unwrap();
	assert_eq!(digest, native::merge_digest(1, 1, &[a.digest(1), c.digest(1)], 1 + a.proofs + c.proofs));
	assert_eq!(digest_of_words(&values.inout()[..4]), digest);
	assert_ne!(digest, native::merge_digest(1, 0, &[a.digest(0), c.digest(0)], 1 + a.proofs + c.proofs));
	// A lift in mode 1 keeps the mode-1 digest.
	let lifted_slots = vec![slots1[0].clone(); capacity];
	let (_, lifted) = run(&main, &lifted_slots, &Inputs::Lift { child: a }).unwrap();
	assert_eq!(lifted, a.digest(1));

	// A child whose proof is for the digest made with the other mode, in a used slot (0, 1)
	// and in the unused one (2): refused, and by the child binding alone (the circuit without
	// it accepts). The same for a lift.
	for slot in 0..3 {
		let mut modes = [1u8; 3];
		modes[slot] = 0;
		let mixed = slots_for(&mut rng, modes);
		assert!(run(&main, &mixed, &merge).is_err(), "a mode-0 child digest in slot {slot} of a mode-1 merge");
		assert!(run(&unbound, &mixed, &merge).is_ok(), "slot {slot}: refused by something other than the child binding");
		// The reverse: the mode-0 merge takes the mode-0 digests and no mode-1 digest.
		let mut modes0 = [0u8; 3];
		assert!(run(&main0, &slots_for(&mut rng, modes0), &merge).is_ok());
		modes0[slot] = 1;
		assert!(run(&main0, &slots_for(&mut rng, modes0), &merge).is_err(), "a mode-1 child digest in slot {slot} of a mode-0 merge");
	}
	let lifted0 = vec![node_slot(&mut rng, &kind, &families, &a.digest(0)); capacity];
	assert!(run(&main, &lifted0, &Inputs::Lift { child: a }).is_err(), "a mode-0 node lifted by the mode-1 circuit");
	assert!(run(&unbound, &lifted0, &Inputs::Lift { child: a }).is_ok(), "lift: refused by something other than the child binding");
	assert!(run(&main0, &lifted0, &Inputs::Lift { child: a }).is_ok());
	// The reverse: a mode-1 node under the mode-0 lift.
	assert!(run(&main0, &lifted_slots, &Inputs::Lift { child: a }).is_err(), "a mode-1 node lifted by the mode-0 circuit");
}
