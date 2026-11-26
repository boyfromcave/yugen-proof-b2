//! Specification 0.5.1 §15.3, **BC-6** (SPEC-208), on the statement parts of B's four node
//! circuits (internal-0, top-0, internal, top; the slots' verifiers are not in these circuits:
//! what a slot binds is modelled by the public words the gadgets compare, as in `tests/bvirt.rs`).
//!
//! - Every bundle vector of `vectors/0.5.1/bundle.json` is walked through the circuits, node by
//!   node: each Internal circuit states its commitment with its own prover's record cell, each
//!   Top circuit states the node's digest of the vectors, the root's is `bstmt`
//!   (`yugen-proofs/docs/ab-statement-equivalence.md` D-8).
//! - Every `statement-differs` vector walks to its own `bstmt`; where it differs from its base
//!   in an Internal slot, the base's Internal commitments are refused by the Top circuit; where
//!   it differs only in slots `A` and `T`, they carry over.
//! - One negative per clause of BC-6: a Top that names another cell than the Internal proof
//!   states, a cell in the wrong slot, a non-zero cell for an absent proof; and the two mutants
//!   (`Rules::rec_binding`, `Rules::absent_zero`) that accept what the circuits refuse.
#![cfg(all(feature = "recursion", not(feature = "shape16")))]

mod common;

use binius_core::word::Word;
use binius_frontend::{Circuit, CircuitBuilder, Wire};
use serde_json::Value;
use yugen_proof_b2::{
	bundle::{self, ChildCells, Rules, SLOT_A, SLOT_I1, SLOT_I2, SLOT_T, digest_of_words, native, native::tree::Tree, words_of_digest},
	bvirt,
	node::Cells,
};

type H32 = [u8; 32];
const Z: H32 = [0u8; 32];
const PI: usize = bundle::PI_BYTES;

fn h32(v: &Value) -> H32 {
	hex::decode(v.as_str().unwrap()).unwrap().try_into().unwrap()
}

fn fill4(w: &mut binius_frontend::WitnessFiller<'_>, wires: &[Wire; 4], d: &H32) {
	for (&x, v) in wires.iter().zip(words_of_digest(d)) {
		w[x] = v;
	}
}

fn w4(b: &CircuitBuilder) -> [Wire; 4] {
	std::array::from_fn(|_| b.add_witness())
}

fn cells_wires(b: &CircuitBuilder) -> ChildCells {
	ChildCells { depth: b.add_witness(), count: b.add_witness(), content: w4(b), attr: w4(b), proofs: b.add_witness() }
}

fn fill_cells(w: &mut binius_frontend::WitnessFiller<'_>, wires: &ChildCells, c: &Cells) {
	w[wires.depth] = Word::from_u64(c.depth.into());
	w[wires.count] = Word::from_u64(c.count.into());
	fill4(w, &wires.content, &c.content);
	fill4(w, &wires.attr, &c.attr);
	w[wires.proofs] = Word::from_u64(c.proofs.into());
}

fn counts(c: &Circuit) -> (usize, usize, usize) {
	let cs = c.constraint_system();
	(cs.and_constraints.len(), cs.zero_constraints.len(), cs.bmul_constraints.len())
}

/// The internal node's statement: two children's cells, the count, the digest words of its two
/// slots, its prover's record cell (a free witness), and the public commitment.
struct Internal {
	circuit: Circuit,
	cells: [ChildCells; 2],
	k: Wire,
	c: [Wire; 4],
	slot_d: [[Wire; 4]; 2],
	e: [Wire; 4],
}

fn internal(mode: u8) -> Internal {
	let b = CircuitBuilder::new();
	let cells = [cells_wires(&b), cells_wires(&b)];
	let k = b.add_witness();
	let c = w4(&b);
	let slot_d = [w4(&b), w4(&b)];
	let e: [Wire; 4] = std::array::from_fn(|_| b.add_inout());
	let (computed, digests) = bvirt::internal_statement(&b, mode, &cells, k, &c);
	for j in 0..2 {
		for i in 0..4 {
			b.assert_eq(format!("slot[{j}].D[{i}]"), slot_d[j][i], digests[j][i]);
		}
	}
	for i in 0..4 {
		b.assert_eq(format!("E[{i}]"), e[i], computed[i]);
	}
	Internal { circuit: b.build(), cells, k, c, slot_d, e }
}

impl Internal {
	/// Whether the circuit holds over `kids` (1 or 2; slot 1 repeats slot 0 for one), stating
	/// commitment `e` with record cell `c`. The slots hold proofs for the children's digests.
	fn holds(&self, mode: u8, kids: &[Cells], c: &H32, e: &H32) -> bool {
		let at = |j: usize| if j < kids.len() { kids[j] } else { kids[0] };
		let mut w = self.circuit.new_witness_filler();
		for j in 0..2 {
			fill_cells(&mut w, &self.cells[j], &at(j));
			fill4(&mut w, &self.slot_d[j], &at(j).digest(mode));
		}
		w[self.k] = Word::from_u64(kids.len() as u64);
		fill4(&mut w, &self.c, c);
		fill4(&mut w, &self.e, e);
		self.circuit.populate_wire_witness(&mut w).is_ok()
	}
}

struct Internal0 {
	circuit: Circuit,
	leaves: [Vec<Wire>; 2],
	n: Wire,
	c: [Wire; 4],
	e: [Wire; 4],
}

fn internal0(mode: u8) -> Internal0 {
	let b = CircuitBuilder::new();
	let leaves: [Vec<Wire>; 2] = std::array::from_fn(|_| (0..bundle::N_PUBLIC_WORDS).map(|_| b.add_witness()).collect());
	let n = b.add_witness();
	let c = w4(&b);
	let e: [Wire; 4] = std::array::from_fn(|_| b.add_inout());
	let computed = bvirt::internal0_statement(&b, mode, &leaves, n, &c);
	for i in 0..4 {
		b.assert_eq(format!("E[{i}]"), e[i], computed[i]);
	}
	Internal0 { circuit: b.build(), leaves, n, c, e }
}

impl Internal0 {
	fn holds(&self, pis: &[[u8; PI]], c: &H32, e: &H32) -> bool {
		let at = |j: usize| if j < pis.len() { &pis[j] } else { &pis[0] };
		let mut w = self.circuit.new_witness_filler();
		for j in 0..2 {
			for (&x, v) in self.leaves[j].iter().zip(native::pi_words(at(j))) {
				w[x] = Word::from_u64(v);
			}
		}
		w[self.n] = Word::from_u64(pis.len() as u64);
		fill4(&mut w, &self.c, c);
		fill4(&mut w, &self.e, e);
		self.circuit.populate_wire_witness(&mut w).is_ok()
	}
}

/// The top node's statement of a published merge.
struct Top {
	circuit: Circuit,
	halves: [[ChildCells; 2]; 2],
	k_half: [Wire; 2],
	k: Wire,
	recs: [[Wire; 4]; 4],
	slot_e: [[Wire; 4]; 2],
	d: [Wire; 4],
}

fn top(mode: u8, rules: Rules) -> Top {
	let b = CircuitBuilder::new();
	let halves = std::array::from_fn(|_| [cells_wires(&b), cells_wires(&b)]);
	let k_half = [b.add_witness(), b.add_witness()];
	let k = b.add_witness();
	let recs = [w4(&b), w4(&b), w4(&b), w4(&b)];
	let slot_e = [w4(&b), w4(&b)];
	let d: [Wire; 4] = std::array::from_fn(|_| b.add_inout());
	let computed = bvirt::top_statement_with(&b, mode, &halves, k_half, k, &recs, &slot_e, rules);
	for i in 0..4 {
		b.assert_eq(format!("D[{i}]"), d[i], computed[i]);
	}
	Top { circuit: b.build(), halves, k_half, k, recs, slot_e, d }
}

impl Top {
	/// Whether the circuit holds over the `kids` (canonical split), the four record cells
	/// `recs`, the commitments `e` its slots' proofs state, and the public digest `d`.
	fn holds(&self, kids: &[Cells], recs: &[H32; 4], e: &[H32; 2], d: &H32) -> bool {
		let k = kids.len();
		let (l, r) = bvirt::native::split(k);
		let at = |j: usize| if j < k { kids[j] } else { kids[0] };
		let mut w = self.circuit.new_witness_filler();
		for h in 0..2 {
			for j in 0..2 {
				fill_cells(&mut w, &self.halves[h][j], &at(2 * h + j));
			}
			fill4(&mut w, &self.slot_e[h], &e[h]);
		}
		w[self.k_half[0]] = Word::from_u64(l as u64);
		w[self.k_half[1]] = Word::from_u64(r as u64);
		w[self.k] = Word::from_u64(k as u64);
		for (wires, cell) in self.recs.iter().zip(recs) {
			fill4(&mut w, wires, cell);
		}
		fill4(&mut w, &self.d, d);
		let ok = self.circuit.populate_wire_witness(&mut w).is_ok();
		if ok {
			assert_eq!(digest_of_words(&w.into_value_vec().inout()[..4]), *d);
		}
		ok
	}
}

struct Top0 {
	circuit: Circuit,
	halves: [[[Wire; 4]; 2]; 2],
	n_half: [Wire; 2],
	n: Wire,
	recs: [[Wire; 4]; 4],
	slot_e: [[Wire; 4]; 2],
	d: [Wire; 4],
}

fn top0(mode: u8, rules: Rules) -> Top0 {
	let b = CircuitBuilder::new();
	let halves = [[w4(&b), w4(&b)], [w4(&b), w4(&b)]];
	let n_half = [b.add_witness(), b.add_witness()];
	let n = b.add_witness();
	let recs = [w4(&b), w4(&b), w4(&b), w4(&b)];
	let slot_e = [w4(&b), w4(&b)];
	let d: [Wire; 4] = std::array::from_fn(|_| b.add_inout());
	let computed = bvirt::top0_statement_with(&b, mode, &halves, n_half, n, &recs, &slot_e, rules);
	for i in 0..4 {
		b.assert_eq(format!("D[{i}]"), d[i], computed[i]);
	}
	Top0 { circuit: b.build(), halves, n_half, n, recs, slot_e, d }
}

impl Top0 {
	fn holds(&self, lpis: &[H32], recs: &[H32; 4], e: &[H32; 2], d: &H32) -> bool {
		let n = lpis.len();
		let (l, r) = bvirt::native::split(n);
		let at = |j: usize| if j < n { lpis[j] } else { lpis[0] };
		let mut w = self.circuit.new_witness_filler();
		for h in 0..2 {
			for j in 0..2 {
				fill4(&mut w, &self.halves[h][j], &at(2 * h + j));
			}
			fill4(&mut w, &self.slot_e[h], &e[h]);
		}
		w[self.n_half[0]] = Word::from_u64(l as u64);
		w[self.n_half[1]] = Word::from_u64(r as u64);
		w[self.n] = Word::from_u64(n as u64);
		for (wires, cell) in self.recs.iter().zip(recs) {
			fill4(&mut w, wires, cell);
		}
		fill4(&mut w, &self.d, d);
		let ok = self.circuit.populate_wire_witness(&mut w).is_ok();
		if ok {
			assert_eq!(digest_of_words(&w.into_value_vec().inout()[..4]), *d);
		}
		ok
	}
}

/// The four statement circuits of one mode.
struct Circuits {
	mode: u8,
	int0: Internal0,
	top0: Top0,
	int: Internal,
	top: Top,
}

fn circuits(mode: u8) -> Circuits {
	let rules = Rules::default();
	Circuits { mode, int0: internal0(mode), top0: top0(mode, rules), int: internal(mode), top: top(mode, rules) }
}

/// The commitments the Internal proofs of a node state: each over its half of the inputs, with
/// its own record cell (`cells[SLOT_I1]`, `cells[SLOT_I2]`); the right one absent (given as
/// zeros, never compared) for 1 or 2 inputs.
fn commitments<T>(inputs: &[T], cells: &[H32; 4], commit: impl Fn(u16, &[T], &H32) -> H32) -> [H32; 2] {
	let (l, r) = bvirt::native::split(inputs.len());
	let left = commit(l as u16, &inputs[..l], &cells[SLOT_I1]);
	let right = if r > 0 { commit(r as u16, &inputs[l..], &cells[SLOT_I2]) } else { Z };
	[left, right]
}

/// One published node as the walk proved it.
#[derive(Clone, Debug)]
struct Proved {
	/// The node's own six cells besides the mode.
	cells: Cells,
	recs: [H32; 4],
	e: [H32; 2],
	/// The node's inputs: leaf digests, or child digests.
	inputs: Vec<H32>,
	/// For a merge, its children's cells.
	kids: Vec<Cells>,
}

/// Walks a tree through the four circuits, children first: every Internal circuit holds on its
/// half with its prover's cell, every Top circuit holds on the node's four cells and states the
/// node's digest. Returns the root's cells; `out` gets every node in preorder.
fn walk(c: &Circuits, tree: &Tree, pis: &mut std::slice::Iter<'_, [u8; PI]>, out: &mut Vec<Proved>) -> Cells {
	let recs = tree.cells();
	let attr = native::node_attr(&recs);
	let at = out.len();
	out.push(Proved { cells: Cells { depth: 0, count: 0, content: Z, attr, proofs: 0 }, recs, e: [Z; 2], inputs: Vec::new(), kids: Vec::new() });
	let (cells, e, inputs, kids) = match tree {
		Tree::Sub { count, .. } => {
			let pis = pis.by_ref().take(*count).copied().collect::<Vec<_>>();
			let lpis = pis.iter().map(native::leaf_pi).collect::<Vec<_>>();
			let (l, r) = bvirt::native::split(*count);
			let e = commitments(&lpis, &recs, bvirt::native::commit_leaves);
			// BC-6 (a): each Internal proof states its own prover's cell.
			assert!(c.int0.holds(&pis[..l], &recs[SLOT_I1], &e[0]), "internal-0 left");
			if r > 0 {
				assert!(c.int0.holds(&pis[l..], &recs[SLOT_I2], &e[1]), "internal-0 right");
			}
			let cells = Cells { depth: 0, count: *count as u16, content: native::hvar(bundle::id::BUNDLE_LIST, &lpis.concat()), attr, proofs: 1 + *count as u32 };
			// BC-6 (b): the Top circuit opens attr over the four cells.
			assert!(c.top0.holds(&lpis, &recs, &e, &cells.digest(c.mode)), "top-0");
			(cells, e, lpis, Vec::new())
		}
		Tree::Merge { kids, .. } => {
			let kids = kids.iter().map(|kid| walk(c, kid, pis, out)).collect::<Vec<_>>();
			let (l, r) = bvirt::native::split(kids.len());
			let e = commitments(&kids, &recs, bvirt::native::commit_cells);
			assert!(c.int.holds(c.mode, &kids[..l], &recs[SLOT_I1], &e[0]), "internal left");
			if r > 0 {
				assert!(c.int.holds(c.mode, &kids[l..], &recs[SLOT_I2], &e[1]), "internal right");
			}
			let digests = kids.iter().map(|k| k.digest(c.mode)).collect::<Vec<_>>();
			let cells = Cells {
				depth: 1 + kids.iter().map(|k| k.depth).max().unwrap(),
				count: kids.len() as u16,
				content: native::hvar(bundle::id::BUNDLE_KIDS, &digests.concat()),
				attr,
				proofs: 1 + kids.iter().map(|k| k.proofs).sum::<u32>(),
			};
			assert!(c.top.holds(&kids, &recs, &e, &cells.digest(c.mode)), "top");
			(cells, e, digests, kids)
		}
	};
	out[at] = Proved { cells, recs, e, inputs, kids };
	cells
}

fn tree_of_json(tree: &Value) -> Tree {
	let recs = |v: &Value| v.as_array().unwrap().iter().map(|s| hex::decode(s.as_str().unwrap()).unwrap()).collect::<Vec<_>>();
	match tree.get("sub") {
		Some(sub) => Tree::Sub { count: sub["count"].as_u64().unwrap() as usize, recs: recs(&sub["records"]) },
		None => Tree::Merge { kids: tree["merge"].as_array().unwrap().iter().map(tree_of_json).collect(), recs: recs(&tree["records"]) },
	}
}

fn pis_of(v: &Value) -> Vec<[u8; PI]> {
	v["transfers"].as_array().unwrap().iter().map(|t| hex::decode(t["pi_bytes"].as_str().unwrap()).unwrap().try_into().unwrap()).collect()
}

/// Task 2 of the 0.5.1 adoption and D-8: every bundle vector, every node, through the internal
/// and top statement circuits, with the digests of the reference.
#[test]
fn every_bundle_vector_walks_through_the_internal_and_top_circuits() {
	let vectors = common::load04("0.5.1", "bundle");
	let both = [circuits(0), circuits(1)];
	println!(
		"COUNT statements (AND, ZERO, BMUL): internal-0 {:?}, top-0 {:?}, internal {:?}, top {:?}",
		counts(&both[0].int0.circuit),
		counts(&both[0].top0.circuit),
		counts(&both[0].int.circuit),
		counts(&both[0].top.circuit)
	);
	let (mut n_bundles, mut n_nodes, mut n_claimed_internal, mut by_mode) = (0, 0, 0, [0usize; 2]);
	for v in vectors.iter().filter(|v| v["kind"] == "bundle") {
		let mode = v["auth_mode"].as_u64().unwrap() as usize;
		let tree = tree_of_json(&v["tree"]);
		let pis = pis_of(v);
		let mut proved = Vec::new();
		let root = walk(&both[mode], &tree, &mut pis.iter(), &mut proved);
		assert_eq!(root.digest(mode as u8), h32(&v["bstmt"]), "{}: bstmt", v["name"]);
		let expected = v["nodes_preorder"].as_array().unwrap();
		assert_eq!(proved.len(), expected.len(), "{}", v["name"]);
		for (node, e) in proved.iter().zip(expected) {
			assert_eq!(node.cells.digest(mode as u8), h32(&e["digest"]), "{}: node digest", v["name"]);
			assert_eq!(node.cells.attr, h32(&e["attr"]), "{}: attr", v["name"]);
			assert_eq!(node.recs.to_vec(), e["cells"].as_array().unwrap().iter().map(h32).collect::<Vec<_>>(), "{}: cells", v["name"]);
			n_claimed_internal += usize::from(node.recs[SLOT_I1] != Z) + usize::from(node.recs[SLOT_I2] != Z);
			n_nodes += 1;
		}
		n_bundles += 1;
		by_mode[mode] += 1;
	}
	assert_eq!((n_bundles, n_nodes, by_mode), (17, 51, [16, 1]));
	assert!(n_claimed_internal >= 20, "{n_claimed_internal} claimed Internal slots walked");
	println!("WALK {n_bundles} bundles, {n_nodes} nodes, {n_claimed_internal} claimed Internal slots");

	// The recursion canary's statement (system B is system 2): a sub-bundle of one leaf with
	// three unclaimed records. PC-2 refuses the leaf in the internal-0 circuit, so there is no
	// commitment to give the top-0; the statement itself is the one the top-0 would state.
	for v in vectors.iter().filter(|v| v["kind"] == "recursion-canary") {
		let mode = v["auth_mode"].as_u64().unwrap() as usize;
		let pi: [u8; PI] = hex::decode(v["pi_bytes"].as_str().unwrap()).unwrap().try_into().unwrap();
		let lpi = native::leaf_pi(&pi);
		let e = bvirt::native::commit_leaves(1, &[lpi], &Z);
		assert!(!both[mode].int0.holds(&[pi], &Z, &e), "the canary leaf is refused (PC-2)");
		assert!(both[mode].top0.holds(&[lpi], &[Z; 4], &[e, Z], &h32(&v["bstmt"])), "canary bstmt");
	}
}

/// The `statement-differs` vectors: each differing tree walks to its own `bstmt`, which is not
/// the base's. Where the differing tree has the base's shape and leaves, node by node: a node
/// whose inputs are the base's and whose Internal cells differ is refused by the Top circuit on
/// the base's Internal commitments (the base proofs do not carry over); a node whose inputs and
/// Internal cells are the base's holds on the base's Internal commitments whatever its `A` and
/// `T` cells (those proofs are made anew for the whole list, the Internal proofs carry over).
#[test]
fn the_differing_statements_do_not_verify_against_the_base_proofs() {
	let vectors = common::load04("0.5.1", "bundle");
	let both = [circuits(0), circuits(1)];
	let (mut n, mut refused_on_base, mut carried_over, mut outside_the_shape) = (0, Vec::new(), Vec::new(), Vec::new());
	for v in vectors.iter().filter(|v| v["kind"] == "statement-differs") {
		let name = v["name"].as_str().unwrap();
		let base = vectors.iter().find(|b| b["name"] == v["base"] && b["kind"] == "bundle").unwrap();
		let base_mode = base["auth_mode"].as_u64().unwrap() as usize;
		let mut base_proved = Vec::new();
		let base_pis = pis_of(base);
		walk(&both[base_mode], &tree_of_json(&base["tree"]), &mut base_pis.iter(), &mut base_proved);

		// The differing tree over its own leaves: the vector lists digests, so the leaves are
		// the base's in the vector's order.
		let mode = v["auth_mode"].as_u64().unwrap() as usize;
		let base_lpis = base_pis.iter().map(native::leaf_pi).collect::<Vec<_>>();
		let pis = v["lpis"].as_array().unwrap().iter().map(|l| base_pis[base_lpis.iter().position(|b| *b == h32(l)).expect("a base leaf")]).collect::<Vec<_>>();
		let tree = tree_of_json(&v["tree"]);
		let lpis = pis.iter().map(native::leaf_pi).collect::<Vec<_>>();
		assert_eq!(tree.digest(mode as u8, &lpis).0, h32(&v["bstmt"]), "{name}: native");
		assert_ne!(h32(&v["bstmt"]), h32(&base["bstmt"]), "{name}");
		n += 1;
		if mode != base_mode {
			// Another mode: another circuit; its leaves are refused by PC-1 there.
			assert_eq!(name, "other-auth-mode");
			continue;
		}
		// A differing statement outside the shape (a sub-bundle of five leaves) has a digest and
		// no circuit: nothing to walk.
		fn widest(t: &Tree) -> usize {
			match t {
				Tree::Sub { count, .. } => *count,
				Tree::Merge { kids, .. } => kids.iter().map(widest).max().unwrap().max(kids.len()),
			}
		}
		if widest(&tree) > 4 {
			outside_the_shape.push(name);
			continue;
		}
		let mut proved = Vec::new();
		let root = walk(&both[mode], &tree, &mut pis.iter(), &mut proved);
		assert_eq!(root.digest(mode as u8), h32(&v["bstmt"]), "{name}: bstmt through the circuits");

		// The base root's Top witness does not state the differing bstmt.
		let b0 = &base_proved[0];
		let holds = |node: &Proved, recs: &[H32; 4], e: &[H32; 2], d: &H32| match node.cells.depth {
			0 => both[mode].top0.holds(&node.inputs, recs, e, d),
			_ => both[mode].top.holds(&node.kids, recs, e, d),
		};
		assert!(holds(b0, &b0.recs, &b0.e, &b0.cells.digest(mode as u8)));
		assert!(!holds(b0, &b0.recs, &b0.e, &h32(&v["bstmt"])), "{name}: the base root proof for the differing bstmt");

		if proved.len() != base_proved.len() {
			continue;
		}
		for (node, base_node) in proved.iter().zip(&base_proved) {
			if node.inputs != base_node.inputs || node.recs == base_node.recs {
				continue;
			}
			let d = node.cells.digest(mode as u8);
			let internal_differs = node.recs[SLOT_I1] != base_node.recs[SLOT_I1] || node.recs[SLOT_I2] != base_node.recs[SLOT_I2];
			let on_base = holds(node, &node.recs, &base_node.e, &d);
			assert_eq!(on_base, !internal_differs, "{name}: a node on the base's Internal proofs");
			if internal_differs { refused_on_base.push(name) } else { carried_over.push(name) }
		}
	}
	assert_eq!(n, 15);
	assert_eq!(outside_the_shape, ["one-sub-bundle-same-leaves"]);
	println!("DIFFERS refused on the base's Internal proofs: {refused_on_base:?}; Internal proofs carried over: {carried_over:?}");
	// Of 0.5.1's four new differing statements: two change an Internal slot (the base's Internal
	// proof is refused), two change only slots A and T (the vector's unclaimed slot is A or T).
	for name in ["one-slot-another-script", "internal-record-on-the-merge"] {
		assert!(refused_on_base.contains(&name) && !carried_over.contains(&name), "{name}: differs in an Internal slot");
	}
	for name in ["one-slot-unclaimed", "a-and-top-exchanged"] {
		assert!(carried_over.contains(&name) && !refused_on_base.contains(&name), "{name}: differs in slots A and T only");
	}
}

fn script(tag: u8) -> Vec<u8> {
	let mut s = vec![0x20];
	s.extend([tag; 32]);
	s.extend([0x51, 0xc2]);
	s
}

fn child(i: u8, depth: u8) -> Cells {
	Cells { depth, count: 2 + u16::from(i % 3), content: [i.wrapping_mul(37).wrapping_add(1); 32], attr: [i ^ 0x5a; 32], proofs: 3 + 5 * u32::from(i) }
}

fn merge_digest(kids: &[Cells], recs: &[H32; 4]) -> H32 {
	let digests = kids.iter().map(|c| c.digest(0)).collect::<Vec<_>>();
	let depth = 1 + kids.iter().map(|c| c.depth).max().unwrap();
	native::merge_digest_attr(depth, 0, &digests, 1 + kids.iter().map(|c| c.proofs).sum::<u32>(), &native::node_attr(recs))
}

fn leaf(i: u8) -> [u8; PI] {
	let mut pi = [0u8; PI];
	for (j, b) in pi.iter_mut().enumerate() {
		*b = (j as u8).wrapping_mul(i.wrapping_mul(7).wrapping_add(3)) ^ i;
	}
	pi[bundle::AUTH_MODE_BYTE] = 0;
	pi
}

/// BC-6, clause by clause, on a merge (`top`) and on a sub-bundle (`top-0`), for every input
/// count. `holds(recs, e, d)` runs the node's Top circuit; `e_of(recs)` are the commitments the
/// Internal proofs state when their provers' cells are `recs[I1]`, `recs[I2]`; `d_of(recs)` is
/// the published digest for the four cells.
fn clauses(label: &str, k: usize, holds: &dyn Fn(&[H32; 4], &[H32; 2], &H32) -> bool, e_of: &dyn Fn(&[H32; 4]) -> [H32; 2], d_of: &dyn Fn(&[H32; 4]) -> H32) {
	let (a, x, y, t) = (native::rec_cell(&script(1)), native::rec_cell(&script(2)), native::rec_cell(&script(3)), native::rec_cell(&script(4)));
	let other = native::rec_cell(&script(9));
	let has_right = k > 2;
	// The honest list: every proof its own script (no right Internal proof for 1 or 2 inputs).
	let recs = [a, x, if has_right { y } else { Z }, t];
	let e = e_of(&recs);
	let d = d_of(&recs);
	assert!(holds(&recs, &e, &d), "{label} k = {k}: honest");

	// Free cells: c_A and c_T take any value over the same Internal proofs (clause (b)).
	for free in [[other, x, recs[2], t], [a, x, recs[2], other], [Z, x, recs[2], Z], [t, x, recs[2], a]] {
		assert!(holds(&free, &e, &d_of(&free)), "{label} k = {k}: c_A, c_T are free");
		assert!(!holds(&free, &e, &d), "{label} k = {k}: another list is another digest");
	}

	// (1) A Top that names another cell for an Internal proof than that proof states: no
	// satisfying assignment, whichever digest it offers.
	let mut named = vec![[a, other, recs[2], t], [a, Z, recs[2], t]];
	if has_right {
		named.extend([[a, x, other, t], [a, x, Z, t]]);
	}
	for bad in &named {
		for digest in [d_of(bad), d] {
			assert!(!holds(bad, &e, &digest), "{label} k = {k}: another Internal cell");
		}
	}

	// (2) A cell in the wrong slot: the two Internal cells exchanged; the left Internal cell
	// moved to slot A, to slot T, or (for 1 or 2 inputs) to the absent slot I2.
	let mut moved = vec![[x, a, recs[2], t], [a, t, recs[2], x], [x, Z, recs[2], t]];
	if has_right {
		moved.extend([[a, y, x, t], [y, x, a, t], [a, x, t, y]]);
	} else {
		moved.extend([[a, Z, x, t], [a, x, x, t]]);
	}
	for bad in &moved {
		for digest in [d_of(bad), d] {
			assert!(!holds(bad, &e, &digest), "{label} k = {k}: a cell in the wrong slot");
		}
	}

	// (3) A non-zero cell for an absent proof: with 1 or 2 inputs there is no right Internal
	// proof, and c_2 is zero whatever the right slot holds (it repeats the left proof, or holds
	// a real Internal proof stating that very cell: neither makes it a proof of this node).
	if !has_right {
		let bad = [a, x, y, t];
		let right_proof = e_of(&[a, x, y, t]);
		for e_right in [e[1], e[0], right_proof[1], [7u8; 32]] {
			for digest in [d_of(&bad), d] {
				assert!(!holds(&bad, &[e[0], e_right], &digest), "{label} k = {k}: a non-zero absent slot");
			}
		}
		// The right slot's content is not read: any words there, the honest list still holds.
		assert!(holds(&recs, &[e[0], [7u8; 32]], &d));
	}
}

#[test]
fn bc6_a_top_binds_each_internal_cell_in_its_slot_and_zero_for_an_absent_proof() {
	let full = Rules::default();
	let (top, top0) = (top(0, full), top0(0, full));
	let kids = [child(1, 0), child(2, 1), child(3, 2), child(4, 0)];
	let lpis = (1..=4).map(|i| native::leaf_pi(&leaf(i))).collect::<Vec<_>>();
	for k in 1..=4 {
		let kids = &kids[..k];
		clauses("top", k, &|recs, e, d| top.holds(kids, recs, e, d), &|recs| commitments(kids, recs, bvirt::native::commit_cells), &|recs| merge_digest(kids, recs));
		let lpis = &lpis[..k];
		clauses("top-0", k, &|recs, e, d| top0.holds(lpis, recs, e, d), &|recs| commitments(lpis, recs, bvirt::native::commit_leaves), &|recs| {
			native::sub_bundle_digest_of_lpis(0, lpis, &native::node_attr(recs))
		});
	}
}

/// BC-6 (a): an Internal proof verifies for no other cell than its prover's. The commitment is
/// the proof's public input; the circuit holds for `(c, E)` only when `E` commits to `c`.
#[test]
fn bc6_an_internal_statement_fixes_its_record_cell() {
	let (int, int0) = (internal(0), internal0(0));
	let kids = [child(1, 0), child(2, 1)];
	let pis = [leaf(1), leaf(2)];
	let lpis = pis.iter().map(native::leaf_pi).collect::<Vec<_>>();
	let (x, y) = (native::rec_cell(&script(2)), native::rec_cell(&script(3)));
	for n in 1..=2 {
		for (c, other) in [(x, y), (x, Z), (Z, x)] {
			let e = bvirt::native::commit_cells(n as u16, &kids[..n], &c);
			assert!(int.holds(0, &kids[..n], &c, &e));
			assert!(!int.holds(0, &kids[..n], &other, &e), "internal: another cell under the same E");
			assert_ne!(e, bvirt::native::commit_cells(n as u16, &kids[..n], &other));
			let e0 = bvirt::native::commit_leaves(n as u16, &lpis[..n], &c);
			assert!(int0.holds(&pis[..n], &c, &e0));
			assert!(!int0.holds(&pis[..n], &other, &e0), "internal-0: another cell under the same E");
			assert_ne!(e0, bvirt::native::commit_leaves(n as u16, &lpis[..n], &other));
		}
	}
	// The cell is the last 32 bytes of the body: a commitment over cells is never one over
	// leaves, and an unclaimed prover's commitment is not the pre-0.5.1 one (no cell at all).
	assert_ne!(bvirt::native::commit_cells(1, &kids[..1], &Z), bvirt::native::commit_leaves(1, &lpis[..1], &Z));
}

/// The mutation pass of BC-6: each rule switched off alone makes a Top circuit accept what the
/// circuit refuses, so the negatives above test these two rules and nothing else.
#[test]
fn each_bc6_rule_is_needed() {
	let full = Rules::default();
	let kids = [child(1, 0), child(2, 1), child(3, 2), child(4, 0)];
	let lpis = (1..=4).map(|i| native::leaf_pi(&leaf(i))).collect::<Vec<_>>();
	let (a, x, y, t) = (native::rec_cell(&script(1)), native::rec_cell(&script(2)), native::rec_cell(&script(3)), native::rec_cell(&script(4)));

	// rec_binding off: the commitments are recomputed with zero cells, so Internal proofs that
	// state no cell are accepted under an attr that names x and y for them.
	let no_binding = Rules { rec_binding: false, ..full };
	let (m, m0) = (top(0, no_binding), top0(0, no_binding));
	let (c, c0) = (top(0, full), top0(0, full));
	let unclaimed = [a, Z, Z, t];
	let forged = [a, x, y, t];
	let e = commitments(&kids, &unclaimed, bvirt::native::commit_cells);
	let e0 = commitments(&lpis, &unclaimed, bvirt::native::commit_leaves);
	let d0_of = |recs: &[H32; 4]| native::sub_bundle_digest_of_lpis(0, &lpis, &native::node_attr(recs));
	assert!(m.holds(&kids, &forged, &e, &merge_digest(&kids, &forged)), "the mutant pays x and y for proofs that state no cell");
	assert!(!c.holds(&kids, &forged, &e, &merge_digest(&kids, &forged)));
	assert!(m0.holds(&lpis, &forged, &e0, &d0_of(&forged)));
	assert!(!c0.holds(&lpis, &forged, &e0, &d0_of(&forged)));

	// absent_zero off: a node of two inputs with a cell in slot I2.
	let free_absent = Rules { absent_zero: false, ..full };
	let (m, m0) = (top(0, free_absent), top0(0, free_absent));
	let two = [a, x, y, t];
	let e = commitments(&kids[..2], &two, bvirt::native::commit_cells);
	let e0 = commitments(&lpis[..2], &two, bvirt::native::commit_leaves);
	let d0 = native::sub_bundle_digest_of_lpis(0, &lpis[..2], &native::node_attr(&two));
	assert!(m.holds(&kids[..2], &two, &e, &merge_digest(&kids[..2], &two)), "the mutant accepts a record for a proof the node does not have");
	assert!(!c.holds(&kids[..2], &two, &e, &merge_digest(&kids[..2], &two)));
	assert!(m0.holds(&lpis[..2], &two, &e0, &d0));
	assert!(!c0.holds(&lpis[..2], &two, &e0, &d0));
	// With the rules on, the same node with a zero I2 cell holds.
	let honest = [a, x, Z, t];
	assert!(c.holds(&kids[..2], &honest, &e, &merge_digest(&kids[..2], &honest)));
	let _ = SLOT_A + SLOT_T;
}
