//! The bundle statement of specification 0.5.1 section 15.3 (the 345-byte leaf `pi`, D-2; the
//! `attr` cell `H_node-recs` of four record cells, SPEC-208) against `vectors/0.5.1/bundle.json`
//! and `vectors/0.4.5/prechecks.json` (PC-1 per scheme, SPEC-150): the native definitions and the
//! circuit gadgets (BC-1 to BC-4 without the proof verifiers, `attr` opaque), byte for byte; the
//! refusals; the mutation pass; the tree field's decoder on every rejection. BC-6 and the
//! vectors through the internal and top circuits: `tests/bc6.rs`.
//!
//! Not built under `shape16`: 0.4.8's digests have another `attr` rule (one `host_rec` a
//! sub-bundle, zero for a merge), which the native functions no longer compute.
#![cfg(all(feature = "recursion", not(feature = "shape16")))]

mod common;

use binius_core::word::Word;
use binius_frontend::{CircuitBuilder, Wire};
use serde_json::Value;
use yugen_proof_b2::{
	bundle::{
		self, ChildCells, Rules, digest_of_words, native,
		sub_bundle_statement_with, words_of_digest,
	},
	bundle::native::tree::{Tree, decode_tree, decode_tree_prefix},
	witness04::Public,
};

/// The bundle vectors: 0.5.1 (4/4/5, a record per proof, the payee table).
const VER: &str = "0.5.1";

/// BC-3's child depth bound (2 under 16/16/3, 4 under 4/4/5).
const DMAX: u8 = bundle::CHILD_DEPTH_MAX as u8;

const PI: usize = bundle::PI_BYTES;
/// Byte offsets in the 0.4 `pi`: `nf_1`, `nf_2`, `fee`, `vb_in`, `auth_mode`.
const NF1: usize = 48;
const NF2: usize = 80;
const FEE: usize = 208;
const VB_IN: usize = 216;
const MODE: usize = bundle::AUTH_MODE_BYTE;

type H32 = [u8; 32];

fn h32(v: &Value) -> H32 {
	hex::decode(v.as_str().unwrap()).unwrap().try_into().unwrap()
}

fn pi(v: &Value) -> [u8; PI] {
	hex::decode(v.as_str().unwrap()).unwrap().try_into().unwrap()
}

/// A node of a vector's tree with what the statement needs.
#[derive(Clone, Debug)]
enum Node {
	/// The leaf digests and the record list (scripts in slot order, empty = unclaimed).
	Sub { lpis: Vec<H32>, recs: Vec<Vec<u8>> },
	/// The children and the merge's record list (none for a merge of one).
	Merge(Vec<Node>, Vec<Vec<u8>>),
}

fn records(v: &Value, inputs: usize, merge: bool) -> Vec<Vec<u8>> {
	let recs = v.as_array().unwrap().iter().map(|s| hex::decode(s.as_str().unwrap()).unwrap()).collect::<Vec<_>>();
	// SPEC-207: 3 records for 1 or 2 inputs, 4 for 3 or 4; none on a merge of one.
	assert_eq!(recs.len(), if merge && inputs == 1 { 0 } else { native::record_slots(inputs) });
	assert!(recs.iter().all(|s| native::script_template_ok(s)), "an accepted vector's records are templates");
	recs
}

impl Node {
	fn from_tree(tree: &Value, lpis: &mut impl Iterator<Item = H32>) -> Self {
		if let Some(sub) = tree.get("sub") {
			let count = sub["count"].as_u64().unwrap() as usize;
			Node::Sub { lpis: lpis.take(count).collect(), recs: records(&sub["records"], count, false) }
		} else {
			let kids: Vec<Node> = tree["merge"].as_array().unwrap().iter().map(|child| Node::from_tree(child, lpis)).collect();
			let recs = records(&tree["records"], kids.len(), true);
			Node::Merge(kids, recs)
		}
	}

	/// The same tree as the library's decoder gives it.
	fn to_tree(&self) -> Tree {
		match self {
			Node::Sub { lpis, recs } => Tree::Sub { count: lpis.len(), recs: recs.clone() },
			Node::Merge(kids, recs) => Tree::Merge { kids: kids.iter().map(Node::to_tree).collect(), recs: recs.clone() },
		}
	}

	fn recs(&self) -> &[Vec<u8>] {
		match self {
			Node::Sub { recs, .. } | Node::Merge(_, recs) => recs,
		}
	}

	fn rec_cells(&self) -> [H32; 4] {
		native::node_cells(self.recs())
	}

	fn depth(&self) -> u8 {
		match self {
			Node::Sub { .. } => 0,
			Node::Merge(children, _) => 1 + children.iter().map(Node::depth).max().unwrap(),
		}
	}

	fn count(&self) -> u16 {
		match self {
			Node::Sub { lpis, .. } => lpis.len() as u16,
			Node::Merge(children, _) => children.len() as u16,
		}
	}

	fn content(&self, mode: u8) -> H32 {
		match self {
			Node::Sub { lpis, .. } => native::hvar(bundle::id::BUNDLE_LIST, &lpis.concat()),
			Node::Merge(children, _) => {
				let digests = children.iter().map(|c| c.digest(mode)).collect::<Vec<_>>();
				native::hvar(bundle::id::BUNDLE_KIDS, &digests.concat())
			}
		}
	}

	fn attr(&self) -> H32 {
		native::node_attr(&self.rec_cells())
	}

	/// The proof-count cell (specification 0.3.2): a sub-bundle's leaves and itself, a merge's
	/// children's counts and itself.
	fn proofs(&self) -> u32 {
		match self {
			Node::Sub { lpis, .. } => 1 + lpis.len() as u32,
			Node::Merge(children, _) => 1 + children.iter().map(Node::proofs).sum::<u32>(),
		}
	}

	fn digest(&self, mode: u8) -> H32 {
		native::node(self.depth(), mode, self.count(), &self.content(mode), &self.attr(), self.proofs())
	}

	fn preorder<'a>(&'a self, out: &mut Vec<&'a Node>) {
		out.push(self);
		if let Node::Merge(children, _) = self {
			for child in children {
				child.preorder(out);
			}
		}
	}
}

fn bundles() -> Vec<Value> {
	common::load04(VER, "bundle").into_iter().filter(|v| v["kind"] == "bundle").collect()
}

fn tree_of(v: &Value) -> (u8, Node) {
	let mode = v["auth_mode"].as_u64().unwrap() as u8;
	let mut lpis = v["transfers"].as_array().unwrap().iter().map(|t| h32(&t["lpi"]));
	(mode, Node::from_tree(&v["tree"], &mut lpis))
}

#[test]
fn the_native_statement_matches_every_bundle_vector_byte_for_byte() {
	let vectors = common::load04(VER, "bundle");
	let mut n_nodes = 0;
	for v in vectors.iter().filter(|v| v["kind"] == "bundle") {
		for t in v["transfers"].as_array().unwrap() {
			let pi = pi(&t["pi_bytes"]);
			assert_eq!(native::leaf_pi(&pi), h32(&t["lpi"]), "{}: lpi", v["name"]);
			// The 44 words of the leaf circuit carry exactly these bytes.
			let words = native::pi_words(&pi);
			assert_eq!(words.len(), bundle::N_PUBLIC_WORDS);
		}
		let (mode, tree) = tree_of(v);
		let mut nodes = Vec::new();
		tree.preorder(&mut nodes);
		let expected = v["nodes_preorder"].as_array().unwrap();
		assert_eq!(nodes.len(), expected.len());
		for (node, e) in nodes.iter().zip(expected) {
			assert_eq!(u64::from(node.depth()), e["depth"].as_u64().unwrap(), "{}", v["name"]);
			assert_eq!(u64::from(node.count()), e["count"].as_u64().unwrap());
			assert_eq!(u64::from(node.proofs()), e["proofs"].as_u64().unwrap(), "{}: proofs", v["name"]);
			assert_eq!(node.digest(mode), h32(&e["digest"]), "{}: node digest", v["name"]);
			// 0.5.1: the four record cells in slot order and `attr = H_node-recs` of them.
			let cells = e["cells"].as_array().unwrap().iter().map(h32).collect::<Vec<_>>();
			assert_eq!(node.rec_cells().to_vec(), cells, "{}: record cells", v["name"]);
			assert_eq!(node.attr(), h32(&e["attr"]), "{}: attr", v["name"]);
			n_nodes += 1;
		}
		assert_eq!(tree.digest(mode), h32(&v["bstmt"]), "{}: bstmt", v["name"]);
		// The library's tree type states the same digest, and decodes from the vector's encoding
		// (the tree field starts after the version, the anchor count and 129 bytes an anchor).
		let lpis = v["transfers"].as_array().unwrap().iter().map(|t| h32(&t["lpi"])).collect::<Vec<_>>();
		assert_eq!(tree.to_tree().digest(mode, &lpis), (h32(&v["bstmt"]), lpis.len()), "{}: Tree::digest", v["name"]);
		let bytes = hex::decode(v["encoding"].as_str().unwrap()).unwrap();
		let (decoded, _) = decode_tree_prefix(&bytes[2 + 129 * usize::from(bytes[1])..]).unwrap();
		assert_eq!(decoded, tree.to_tree(), "{}: decoded tree", v["name"]);
		// The payee table is every claimed script once, in first-use order; no digest reads it.
		let payees = v["payees"].as_array().unwrap().iter().map(|s| hex::decode(s.as_str().unwrap()).unwrap()).collect::<Vec<_>>();
		let mut first_use: Vec<Vec<u8>> = Vec::new();
		for node in &nodes {
			for script in node.recs() {
				if !script.is_empty() && !first_use.contains(script) {
					first_use.push(script.clone());
				}
			}
		}
		assert_eq!(first_use, payees, "{}: payees", v["name"]);
	}
	assert_eq!(n_nodes, 51);

	// `hash.json`: the `node-recs` entry (identifier 0x8a, fixed, 128 bytes in).
	let entry = common::load04(VER, "hash").into_iter().find(|e| e["domain"] == "node-recs").expect("the node-recs entry");
	assert_eq!(entry["id"].as_u64().unwrap(), u64::from(bundle::id::NODE_RECS));
	let body = hex::decode(entry["body"].as_str().unwrap()).unwrap();
	let cells: [H32; 4] = std::array::from_fn(|i| body[32 * i..32 * i + 32].try_into().unwrap());
	assert_eq!(body.len(), 128);
	assert_eq!(native::node_attr(&cells), h32(&entry["out"]), "H_node-recs");

	// Every changed statement has another digest than its base, and the one the vector gives.
	for v in vectors.iter().filter(|v| v["kind"] == "statement-differs") {
		let mode = v["auth_mode"].as_u64().unwrap() as u8;
		let mut lpis = v["lpis"].as_array().unwrap().iter().map(h32);
		let tree = Node::from_tree(&v["tree"], &mut lpis);
		assert_eq!(tree.digest(mode), h32(&v["bstmt"]), "{}", v["name"]);
		let base = vectors.iter().find(|b| b["name"] == v["base"] && b["kind"] == "bundle").unwrap();
		assert_ne!(h32(&v["bstmt"]), h32(&base["bstmt"]), "{}", v["name"]);
	}

	// The recursion canaries: a sub-bundle of one leaf with no host.
	for v in vectors.iter().filter(|v| v["kind"] == "recursion-canary") {
		let pi = pi(&v["pi_bytes"]);
		assert_eq!(native::leaf_pi(&pi), h32(&v["lpi"]));
		let mode = v["auth_mode"].as_u64().unwrap() as u8;
		// 0.5.1 §13.2.2: three unclaimed records, attr = H_node-recs of 128 zero bytes.
		let digest = native::sub_bundle_digest(mode, &[pi], &native::unclaimed_attr());
		assert_eq!(digest, h32(&v["bstmt"]), "canary bstmt");
	}
}

/// A sub-bundle statement circuit of one capacity, with its wires.
struct SubCircuit {
	circuit: binius_frontend::Circuit,
	leaves: Vec<Vec<Wire>>,
	n: Wire,
	attr: [Wire; 4],
	out: [Wire; 4],
}

fn sub_circuit(mode: u8, capacity: usize, rules: Rules) -> SubCircuit {
	let b = CircuitBuilder::new();
	let leaves = (0..capacity)
		.map(|_| (0..bundle::N_PUBLIC_WORDS).map(|_| b.add_witness()).collect::<Vec<_>>())
		.collect::<Vec<_>>();
	let n = b.add_witness();
	let attr: [Wire; 4] = std::array::from_fn(|_| b.add_witness());
	let out: [Wire; 4] = std::array::from_fn(|_| b.add_inout());
	let computed = sub_bundle_statement_with(&b, mode, &leaves, n, &attr, rules);
	for (i, (&o, c)) in out.iter().zip(computed).enumerate() {
		b.assert_eq(format!("D[{i}]"), o, c);
	}
	SubCircuit { circuit: b.build(), leaves, n, attr, out }
}

impl SubCircuit {
	/// Whether the circuit holds for these leaves (one per slot), count, record and digest.
	fn holds(&self, pis: &[[u8; PI]], n: u64, attr: &H32, digest: &H32) -> bool {
		let mut w = self.circuit.new_witness_filler();
		for (wires, pi) in self.leaves.iter().zip(pis) {
			for (&wire, word) in wires.iter().zip(native::pi_words(pi)) {
				w[wire] = Word::from_u64(word);
			}
		}
		w[self.n] = Word::from_u64(n);
		for (&wire, word) in self.attr.iter().zip(words_of_digest(attr)) {
			w[wire] = word;
		}
		for (&wire, word) in self.out.iter().zip(words_of_digest(digest)) {
			w[wire] = word;
		}
		let ok = self.circuit.populate_wire_witness(&mut w).is_ok();
		if ok {
			assert_eq!(digest_of_words(&w.into_value_vec().inout()[..4]), *digest);
		}
		ok
	}
}

/// Pads a list of leaves to the capacity by repeating the first, as a host does.
fn padded(pis: &[[u8; PI]], capacity: usize) -> Vec<[u8; PI]> {
	let mut all = pis.to_vec();
	all.resize(capacity, pis[0]);
	all
}

/// Every sub-bundle of the vectors as (mode, leaves, host record, digest).
fn sub_bundles() -> Vec<(String, u8, Vec<[u8; PI]>, H32, H32)> {
	let mut out = Vec::new();
	for v in bundles() {
		let mode = v["auth_mode"].as_u64().unwrap() as u8;
		let mut transfers = v["transfers"].as_array().unwrap().iter();
		for e in v["nodes_preorder"].as_array().unwrap() {
			if e["depth"].as_u64().unwrap() == 0 {
				let count = e["count"].as_u64().unwrap() as usize;
				let pis = transfers.by_ref().take(count).map(|t| pi(&t["pi_bytes"])).collect();
				out.push((v["name"].to_string(), mode, pis, h32(&e["attr"]), h32(&e["digest"])));
			}
		}
	}
	out
}

#[test]
fn the_sub_bundle_statement_circuit_matches_the_vectors_and_refuses_the_rest() {
	let subs = sub_bundles();
	assert_eq!(subs.len(), 33);
	let rules = Rules::default();
	// Capacity 4 and the full capacity 16; mode 1 at capacity 2 for the mode-1 vector.
	let circuits = [(0u8, 4usize.min(bundle::BUNDLE_LEAVES_MAX - 1)), (0, bundle::BUNDLE_LEAVES_MAX), (1, 2)].map(|(mode, k)| (mode, k, sub_circuit(mode, k, rules)));
	let mut n_checked = 0;
	for (name, mode, pis, attr, digest) in &subs {
		for (c_mode, capacity, circuit) in &circuits {
			if c_mode != mode || pis.len() > *capacity {
				continue;
			}
			let all = padded(pis, *capacity);
			assert!(circuit.holds(&all, pis.len() as u64, attr, digest), "{name} at capacity {capacity}");
			n_checked += 1;

			// Another count: the digest no longer matches (and count 0 or above the capacity
			// has no satisfying assignment at all).
			for bad_n in [0, pis.len() as u64 + 1, *capacity as u64 + 1, 17] {
				assert!(!circuit.holds(&all, bad_n, attr, digest), "{name}: count {bad_n}");
			}
			// An altered leaf, an altered record, an altered digest.
			let mut altered = all.clone();
			altered[pis.len() - 1][FEE] ^= 1;
			assert!(!circuit.holds(&altered, pis.len() as u64, attr, digest), "{name}: altered leaf");
			let mut other_rec = *attr;
			other_rec[31] ^= 0x80;
			assert!(!circuit.holds(&all, pis.len() as u64, &other_rec, digest), "{name}: altered record");
			// A reordered list (when two leaves differ).
			if pis.len() >= 2 && pis[0] != pis[1] {
				let mut swapped = all.clone();
				swapped.swap(0, 1);
				assert!(!circuit.holds(&swapped, pis.len() as u64, attr, digest), "{name}: reordered");
			}
			// What sits in the unused slots does not reach the digest.
			if pis.len() < *capacity {
				let mut other_padding = all.clone();
				other_padding[*capacity - 1] = *pis.last().unwrap();
				other_padding[*capacity - 1][VB_IN] ^= 4; // another valid-looking leaf
				assert!(circuit.holds(&other_padding, pis.len() as u64, attr, digest), "{name}: padding");
			}
		}
	}
	// 40 at 16/16/3 (capacities 4, 16, 2); 39 at 4/4/5 (capacities 3, 4, 2).
	assert!(n_checked >= if cfg!(feature = "shape16") { 40 } else { 39 }, "{n_checked}");

	// A leaf of the other mode in any slot is refused (PC-1), in a used or an unused slot.
	let (_, _, mode0, rec0, d0) = subs.iter().find(|s| s.1 == 0 && s.2.len() >= 2).unwrap();
	let cap = circuits[1].1;
	let mut wrong_mode = padded(mode0, cap);
	wrong_mode[cap - 1][MODE] = 1;
	assert!(!circuits[1].2.holds(&wrong_mode, mode0.len() as u64, rec0, d0));

	// The recursion canaries (system B is system 2): PC-2 fails, so no assignment satisfies.
	for v in common::load04(VER, "bundle").iter().filter(|v| v["kind"] == "recursion-canary") {
		let mode = v["auth_mode"].as_u64().unwrap() as u8;
		assert_eq!(v["precheck"], "C0");
		let circuit = sub_circuit(mode, 1, rules);
		let leaf = pi(&v["pi_bytes"]);
		assert!(!circuit.holds(&[leaf], 1, &native::unclaimed_attr(), &h32(&v["bstmt"])), "canary");
		// With PC-2 switched off the same statement is satisfiable: the vector's digest is the
		// right one, and PC-2 alone refuses it.
		let no_pc2 = sub_circuit(mode, 1, Rules { pc2: false, ..rules });
		assert!(no_pc2.holds(&[leaf], 1, &native::unclaimed_attr(), &h32(&v["bstmt"])));
	}
}

#[test]
fn every_precheck_vector_has_its_verdict_in_the_sub_bundle_statement() {
	let vectors = common::load04("0.4.5", "prechecks");
	let rec = native::unclaimed_attr();
	let (mut accepted, mut refused) = (0, 0);
	for v in &vectors {
		let public = Public::from_json(&v["public"]).unwrap();
		let scheme = v["scheme"].as_u64().unwrap();
		let modes: [Option<u64>; 2] = std::array::from_fn(|s| v["consensus_auth_modes"][s].as_u64());
		let expect = v["expect"].as_str().unwrap();
		assert_eq!(public.precheck_scheme(modes, scheme).err().unwrap_or("accept"), expect, "{}", v["name"]);
		// PC-1 per scheme (SPEC-150): the node's circuit is the one of mode byte
		// `auth_mode[scheme] + 2 (scheme - 1)`; a scheme with no consensus mode has no circuit.
		let Some(mode) = modes[(scheme - 1) as usize].map(|m| (m + 2 * (scheme - 1)) as u8) else {
			assert_eq!(expect, "P8", "{}", v["name"]);
			refused += 1;
			continue;
		};
		let leaf = native::pi_bytes(&public);
		let digest = native::sub_bundle_digest(mode, &[leaf], &rec);
		let holds = sub_circuit(mode, 1, Rules::default()).holds(&[leaf], 1, &rec, &digest);
		assert_eq!(holds, expect == "accept", "{}: {expect}", v["name"]);
		if holds {
			accepted += 1;
		} else {
			refused += 1;
			// The rule the verdict names is the one that refuses it.
			let without = match expect {
				"P8" => Rules { pc1: false, ..Rules::default() },
				"C0" => Rules { pc2: false, ..Rules::default() },
				other => panic!("verdict {other}"),
			};
			// The statement digest with the mode the leaf claims is another one; the mutant
			// accepts the leaf under the node's own mode.
			assert!(sub_circuit(mode, 1, without).holds(&[leaf], 1, &rec, &digest), "{}", v["name"]);
		}
	}
	assert_eq!(vectors.len(), 23);
	assert!(accepted >= 10 && refused >= 10, "{accepted} accepted, {refused} refused");
}

/// A merge statement circuit of one capacity.
struct MergeCircuit {
	circuit: binius_frontend::Circuit,
	children: Vec<ChildCells>,
	k: Wire,
	out: [Wire; 4],
	/// The merge's own `attr` (opaque witness wires, BC-4) and the value the next run fills in
	/// (an unclaimed merge's until set).
	rec: [Wire; 4],
	rec_value: std::cell::Cell<H32>,
}

fn merge_circuit(mode: u8, capacity: usize, rules: Rules) -> MergeCircuit {
	let b = CircuitBuilder::new();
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
	let out: [Wire; 4] = std::array::from_fn(|_| b.add_inout());
	let rec: [Wire; 4] = std::array::from_fn(|_| b.add_witness());
	let (computed, _) = bundle::merge_statement_attr(&b, mode, &children, k, rules, &rec);
	for (i, (&o, c)) in out.iter().zip(computed).enumerate() {
		b.assert_eq(format!("D[{i}]"), o, c);
	}
	MergeCircuit { circuit: b.build(), children, k, out, rec, rec_value: std::cell::Cell::new(native::unclaimed_attr()) }
}

/// A child's six cells as values (without the mode): depth, count, content, attr, proofs.
type Cells = (u8, u16, H32, H32, u32);

impl MergeCircuit {
	fn holds(&self, children: &[Cells], k: u64, digest: &H32) -> bool {
		self.holds_counts(children, &[], k, digest)
	}

	/// With the count cells of `counts` (slot, raw word) in place of the children's.
	fn holds_counts(&self, children: &[Cells], counts: &[(usize, u64)], k: u64, digest: &H32) -> bool {
		self.run(children, counts, k, digest).is_ok()
	}

	fn error(&self, children: &[Cells], k: u64, digest: &H32) -> String {
		self.run(children, &[], k, digest).unwrap_err()
	}

	fn run(&self, children: &[Cells], counts: &[(usize, u64)], k: u64, digest: &H32) -> Result<(), String> {
		let mut w = self.circuit.new_witness_filler();
		for (slot, (wires, (depth, count, content, attr, proofs))) in self.children.iter().zip(children).enumerate() {
			w[wires.proofs] = Word::from_u64(u64::from(*proofs));
			w[wires.depth] = Word::from_u64(u64::from(*depth));
			let raw = counts.iter().find(|(s, _)| *s == slot).map_or(u64::from(*count), |(_, c)| *c);
			w[wires.count] = Word::from_u64(raw);
			for (&wire, word) in wires.content.iter().zip(words_of_digest(content)) {
				w[wire] = word;
			}
			for (&wire, word) in wires.attr.iter().zip(words_of_digest(attr)) {
				w[wire] = word;
			}
		}
		w[self.k] = Word::from_u64(k);
		for (&wire, word) in self.rec.iter().zip(words_of_digest(&self.rec_value.get())) {
			w[wire] = word;
		}
		for (&wire, word) in self.out.iter().zip(words_of_digest(digest)) {
			w[wire] = word;
		}
		self.circuit.populate_wire_witness(&mut w).map(|_| ()).map_err(|e| format!("{e:?}"))
	}
}

fn cells(node: &Node, mode: u8) -> Cells {
	(node.depth(), node.count(), node.content(mode), node.attr(), node.proofs())
}

#[test]
fn the_merge_statement_circuit_matches_the_vectors_and_refuses_the_rest() {
	let rules = Rules::default();
	let circuits = [(0u8, 2usize), (0, bundle::BUNDLE_ARITY_MAX), (1, 2)].map(|(mode, k)| (mode, k, merge_circuit(mode, k, rules)));
	let mut n_merges = 0;
	let mut deepest: Option<(u8, Node)> = None;
	for v in bundles() {
		let (mode, tree) = tree_of(&v);
		let mut nodes = Vec::new();
		tree.preorder(&mut nodes);
		for node in nodes {
			let Node::Merge(children, _) = node else { continue };
			let digest = node.digest(mode);
			for (_, _, circuit) in &circuits {
				circuit.rec_value.set(node.attr());
			}
			let mut values = children.iter().map(|c| cells(c, mode)).collect::<Vec<_>>();
			let k = values.len();
			for (c_mode, capacity, circuit) in &circuits {
				if *c_mode != mode || k > *capacity {
					continue;
				}
				// A merger with fewer children repeats one in the unused slots.
				values.resize(*capacity, values[0]);
				assert!(circuit.holds(&values, k as u64, &digest), "{}: merge", v["name"]);
				n_merges += 1;
				for bad_k in [0, k as u64 + 1, *capacity as u64 + 1, 17] {
					assert!(!circuit.holds(&values, bad_k, &digest), "{}: k {bad_k}", v["name"]);
				}
				// A changed cell of a child: its depth, its count, its content, its record, its
				// proof count.
				for change in 0..5 {
					let mut altered = values.clone();
					match change {
						0 => altered[0].0 = (altered[0].0 + 1) % (DMAX + 1),
						1 => altered[0].1 ^= 1,
						2 => altered[0].2[0] ^= 1,
						3 => altered[0].3[0] ^= 1,
						_ => altered[0].4 ^= 1,
					}
					assert!(!circuit.holds(&altered, k as u64, &digest), "{}: change {change}", v["name"]);
				}
				if k >= 2 && values[0] != values[1] {
					let mut swapped = values.clone();
					swapped.swap(0, 1);
					assert!(!circuit.holds(&swapped, k as u64, &digest), "{}: reordered", v["name"]);
				}
				values.truncate(k);
			}
		}
		if tree.depth() == 3 {
			deepest = Some((mode, tree));
		}
	}
	assert!(n_merges >= 12, "{n_merges}");

	// A fourth merge level: a child of depth 3 has no satisfying assignment, whatever digest
	// the prover offers; with the bound switched off the mutant accepts depth "4" as depth 1.
	for (_, _, circuit) in &circuits {
		circuit.rec_value.set(native::unclaimed_attr());
	}
	let (mode, depth3) = deepest.expect("the vectors hold a tree of depth 3");
	let child = cells(&depth3, mode);
	assert_eq!(child.0, 3);
	let fourth = native::merge_digest(4, mode, &[depth3.digest(mode)], 1 + child.4);
	let circuit = &circuits[0].2;
	if !cfg!(feature = "shape16") {
		// 4/4/5: a depth-3 child is within BC-3 (bound 4) and its parent is depth 4; the refusal
		// of a child of depth 5 is tests/shape445.rs.
		assert!(circuit.holds(&[child, child], 1, &fourth));
		return;
	}
	assert!(!circuit.holds(&[child, child], 1, &fourth));
	for claimed in 1..=3 {
		let digest = native::merge_digest(claimed, mode, &[depth3.digest(mode)], 1 + child.4);
		assert!(!circuit.holds(&[child, child], 1, &digest), "depth {claimed} over a depth-3 child");
	}
}

/// The mutation pass: each rule switched off alone makes the gadget accept an input the
/// circuit refuses, so the tests above would notice the rule missing.
#[test]
fn each_statement_rule_is_needed() {
	let full = Rules::default();
	let subs = sub_bundles();
	let (_, _, leaves, rec, digest) = subs.iter().find(|s| s.1 == 0 && s.2.len() == 2 && s.2[0] != s.2[1]).unwrap();
	let rec0 = native::unclaimed_attr();
	let mut caught = Vec::new();

	// PC-1: a mode-1 leaf under a mode-0 node.
	let mut other_mode = leaves[0];
	other_mode[MODE] = 1;
	let d = native::sub_bundle_digest(0, &[other_mode], &rec0);
	assert!(!sub_circuit(0, 1, full).holds(&[other_mode], 1, &rec0, &d));
	assert!(sub_circuit(0, 1, Rules { pc1: false, ..full }).holds(&[other_mode], 1, &rec0, &d));
	caught.push("pc1");

	// PC-2: one nullifier twice.
	let mut twice = leaves[0];
	let nf_1: [u8; 32] = twice[NF1..NF2].try_into().unwrap();
	twice[NF2..NF2 + 32].copy_from_slice(&nf_1);
	let d = native::sub_bundle_digest(0, &[twice], &rec0);
	assert!(!sub_circuit(0, 1, full).holds(&[twice], 1, &rec0, &d));
	assert!(sub_circuit(0, 1, Rules { pc2: false, ..full }).holds(&[twice], 1, &rec0, &d));
	caught.push("pc2");

	// Count range: with no leaf selected the list is empty and the count cell is free; the
	// mutant then accepts some digest for a count above the capacity, the circuit none. The
	// digest the mutant computes is read off its own public wires.
	let mutant = sub_circuit(0, 2, Rules { count_range: false, ..full });
	let mut w = mutant.circuit.new_witness_filler();
	for (wires, pi) in mutant.leaves.iter().zip(leaves) {
		for (&wire, word) in wires.iter().zip(native::pi_words(pi)) {
			w[wire] = Word::from_u64(word);
		}
	}
	w[mutant.n] = Word::from_u64(17);
	for (&wire, word) in mutant.attr.iter().zip(words_of_digest(rec)) {
		w[wire] = word;
	}
	// Any digest fails the final equality; what matters is that nothing else does. Find the
	// digest by evaluating with a placeholder and reading which assertion fails.
	let error = mutant.circuit.populate_wire_witness(&mut w).unwrap_err();
	let message = format!("{error:?}");
	assert!(message.contains("D["), "only the digest equality may fail: {message}");
	assert!(!message.contains("count in range"));
	let circuit = sub_circuit(0, 2, full);
	let mut w = circuit.circuit.new_witness_filler();
	for (wires, pi) in circuit.leaves.iter().zip(leaves) {
		for (&wire, word) in wires.iter().zip(native::pi_words(pi)) {
			w[wire] = Word::from_u64(word);
		}
	}
	w[circuit.n] = Word::from_u64(17);
	let message = format!("{:?}", circuit.circuit.populate_wire_witness(&mut w).unwrap_err());
	assert!(message.contains("count in range"), "{message}");
	caught.push("count_range");

	// Occupancy: a count of 1 over two slots must hash one digest; the mutant hashes both.
	let one = native::sub_bundle_digest(0, &leaves[..1], rec);
	assert!(sub_circuit(0, 2, full).holds(leaves, 1, rec, &one));
	assert!(!sub_circuit(0, 2, Rules { occupancy: false, ..full }).holds(leaves, 1, rec, &one));
	assert!(sub_circuit(0, 2, full).holds(leaves, 2, rec, digest));
	caught.push("occupancy");

	// Depth bound and depth rule, on a merge of one child.
	let leaf_digest = native::sub_bundle_digest(0, leaves, rec);
	let content = native::hvar(bundle::id::BUNDLE_LIST, &leaves.iter().map(native::leaf_pi).collect::<Vec<_>>().concat());
	let child: Cells = (0, 2, content, *rec, 3);
	assert_eq!(native::node(child.0, 0, child.1, &child.2, &child.3, child.4), leaf_digest);
	let deep: Cells = (DMAX + 1, 1, content, [0u8; 32], 5);
	let deep_digest = native::node(DMAX + 1, 0, 1, &content, &[0u8; 32], 5);
	let over = native::merge_digest(1, 0, &[deep_digest], 6);
	assert!(!merge_circuit(0, 1, full).holds(&[deep], 1, &over));
	assert!(merge_circuit(0, 1, Rules { depth_bound: false, ..full }).holds(&[deep], 1, &over));
	caught.push("depth_bound");

	let mid: Cells = (DMAX, 1, content, [0u8; 32], 5);
	let mid_digest = native::node(DMAX, 0, 1, &content, &[0u8; 32], 5);
	let right = native::merge_digest(DMAX + 1, 0, &[mid_digest], 6);
	let wrong = native::merge_digest(1, 0, &[mid_digest], 6);
	assert!(merge_circuit(0, 1, full).holds(&[mid], 1, &right));
	assert!(!merge_circuit(0, 1, full).holds(&[mid], 1, &wrong));
	assert!(merge_circuit(0, 1, Rules { depth_max: false, ..full }).holds(&[mid], 1, &wrong));
	caught.push("depth_max");

	// BC-3, proofs_c < 2^17: a child that states 2^17 proofs has no satisfying assignment.
	let big: Cells = (DMAX, 1, content, [0u8; 32], 1 << 17);
	let big_digest = native::node(DMAX, 0, 1, &content, &[0u8; 32], 1 << 17);
	let over = native::merge_digest(DMAX + 1, 0, &[big_digest], (1 << 17) + 1);
	assert!(!merge_circuit(0, 1, full).holds(&[big], 1, &over));
	assert!(merge_circuit(0, 1, Rules { proofs_bound: false, ..full }).holds(&[big], 1, &over));
	let at_bound: Cells = (DMAX, 1, content, [0u8; 32], (1 << 17) - 1);
	let at_bound_digest = native::node(DMAX, 0, 1, &content, &[0u8; 32], (1 << 17) - 1);
	assert!(merge_circuit(0, 1, full).holds(&[at_bound], 1, &native::merge_digest(DMAX + 1, 0, &[at_bound_digest], 1 << 17)));
	caught.push("proofs_bound");

	// BC-4, proofs = 1 + sum: the mutant states 1 whatever the children hold; and a merge of
	// two slots with one child counts the first child only.
	let understated = native::merge_digest(DMAX + 1, 0, &[mid_digest], 1);
	assert!(!merge_circuit(0, 1, full).holds(&[mid], 1, &understated));
	assert!(merge_circuit(0, 1, Rules { proofs_sum: false, ..full }).holds(&[mid], 1, &understated));
	assert!(merge_circuit(0, 2, full).holds(&[mid, at_bound], 1, &right));
	let both = native::merge_digest(DMAX + 1, 0, &[mid_digest, at_bound_digest], 6 + (1 << 17) - 1);
	assert!(merge_circuit(0, 2, full).holds(&[mid, at_bound], 2, &both));
	caught.push("proofs_sum");

	// C-4 G-3, count_c < 2^16: the count cell is LE16 in the hash, so in `H_bundle-node` bit 16
	// of `count` leaves the lane (offset 6) and the digest is the honest child's: two cell tuples,
	// one digest. The circuit refuses the wide count; the mutant takes it.
	let wide = |cells: &[Cells]| cells.iter().enumerate().map(|(i, c)| (i, u64::from(c.1) | 1 << 16)).take(1).collect::<Vec<_>>();
	assert!(merge_circuit(0, 1, full).holds(&[mid], 1, &right));
	assert!(!merge_circuit(0, 1, full).holds_counts(&[mid], &wide(&[mid]), 1, &right));
	assert!(merge_circuit(0, 1, Rules { count_bits: false, ..full }).holds_counts(&[mid], &wide(&[mid]), 1, &right));
	// The same in `internal_statement`: there the count sits at offset 8 of the commitment and
	// bit 16 lands on content byte 0, so the mutant's child has content[0] ^ 1.
	{
		use yugen_proof_b2::{bvirt, node};
		let honest = [node::Cells { depth: 2, count: 1, content, attr: [0u8; 32], proofs: 5 }; 2];
		let e = bvirt::native::commit_cells(2, &honest, &[0u8; 32]);
		let mut moved = honest[0].content;
		moved[0] ^= 1;
		let internal = |rules: Rules, count0: u64, content0: H32| {
			let b = CircuitBuilder::new();
			let wires: [ChildCells; 2] = std::array::from_fn(|_| ChildCells {
				depth: b.add_witness(),
				count: b.add_witness(),
				content: std::array::from_fn(|_| b.add_witness()),
				attr: std::array::from_fn(|_| b.add_witness()),
				proofs: b.add_witness(),
			});
			let k = b.add_witness();
			let out: [Wire; 4] = std::array::from_fn(|_| b.add_inout());
			let zero = b.add_constant_64(0);
			let (computed, _) = bvirt::internal_statement_with(&b, 0, &wires, k, &[zero; 4], rules);
			for i in 0..4 {
				b.assert_eq(format!("E[{i}]"), out[i], computed[i]);
			}
			let circuit = b.build();
			let mut w = circuit.new_witness_filler();
			for (j, (cw, c)) in wires.iter().zip(&honest).enumerate() {
				w[cw.depth] = Word::from_u64(c.depth.into());
				w[cw.count] = Word::from_u64(if j == 0 { count0 } else { c.count.into() });
				for (&x, v) in cw.content.iter().zip(words_of_digest(if j == 0 { &content0 } else { &c.content })) {
					w[x] = v;
				}
				for (&x, v) in cw.attr.iter().zip(words_of_digest(&c.attr)) {
					w[x] = v;
				}
				w[cw.proofs] = Word::from_u64(c.proofs.into());
			}
			w[k] = Word::from_u64(2);
			for (&x, v) in out.iter().zip(words_of_digest(&e)) {
				w[x] = v;
			}
			circuit.populate_wire_witness(&mut w).is_ok()
		};
		assert!(internal(full, 1, honest[0].content));
		assert!(!internal(full, 1 | 1 << 16, moved));
		assert!(internal(Rules { count_bits: false, ..full }, 1 | 1 << 16, moved));
	}
	caught.push("count_bits");

	// Count range and occupancy on the merge circuit (C-4 info row: before, on the sub-bundle
	// circuit only, through the shared `Count`).
	let mutant = merge_circuit(0, 2, Rules { count_range: false, ..full });
	let message = mutant.error(&[mid, at_bound], 17, &right);
	assert!(message.contains("D[") && !message.contains("count in range"), "merge count_range mutant: {message}");
	let message = merge_circuit(0, 2, full).error(&[mid, at_bound], 17, &right);
	assert!(message.contains("count in range"), "{message}");
	caught.push("merge count_range");
	assert!(merge_circuit(0, 2, full).holds(&[mid, at_bound], 1, &right));
	assert!(!merge_circuit(0, 2, Rules { occupancy: false, ..full }).holds(&[mid, at_bound], 1, &right));
	caught.push("merge occupancy");

	assert_eq!(caught, ["pc1", "pc2", "count_range", "occupancy", "depth_bound", "depth_max", "proofs_bound", "proofs_sum", "count_bits", "merge count_range", "merge occupancy"]);
}

/// Specification 0.4.9 (SPEC-201) at the 0.5.1 encoding: the eight tree-shape vectors. The proof,
/// transfer and depth figures are the cells the circuits compute (read here without the limits, so
/// that a refused tree's figures are checked too); the verdict is the library decoder's.
#[test]
fn every_tree_shape_vector_has_its_counts_and_verdict() {
	/// A walk without limits: the record count follows the input count (3 for 1 or 2, else 4;
	/// none on a merge of one), two bytes a record.
	fn walk(bytes: &[u8], at: &mut usize) -> (u32, u32, u8) {
		let kind = bytes[*at];
		let n = usize::from(bytes[*at + 1]);
		*at += 2;
		if kind == 0 || n >= 2 {
			*at += 2 * native::record_slots(n);
		}
		if kind == 0 {
			(1 + n as u32, n as u32, 0)
		} else {
			let (mut proofs, mut transfers, mut depth) = (1, 0, 0);
			for _ in 0..n {
				let (p, t, d) = walk(bytes, at);
				proofs += p;
				transfers += t;
				depth = depth.max(d);
			}
			(proofs, transfers, depth + 1)
		}
	}
	let vectors = common::load04(VER, "bundle");
	let shapes = vectors.iter().filter(|v| v["kind"] == "tree-shape").collect::<Vec<_>>();
	assert_eq!(shapes.len(), 8);
	assert_eq!((bundle::BUNDLE_LEAVES_MAX, bundle::BUNDLE_ARITY_MAX, bundle::BUNDLE_DEPTH_MAX), (4, 4, 5));
	for v in shapes {
		let bytes = hex::decode(v["tree_encoding"].as_str().unwrap()).unwrap();
		// An empty payee table, then the nodes.
		assert_eq!(&bytes[..2], &[0, 0], "{}", v["name"]);
		let mut at = 2;
		let (proofs, transfers, depth) = walk(&bytes, &mut at);
		assert_eq!(at, bytes.len(), "{}", v["name"]);
		assert_eq!(u64::from(proofs), v["proofs"].as_u64().unwrap(), "{}: proofs", v["name"]);
		assert_eq!(u64::from(transfers), v["transfers"].as_u64().unwrap(), "{}: transfers", v["name"]);
		assert_eq!(u64::from(depth), v["depth"].as_u64().unwrap(), "{}: depth", v["name"]);
		let decoded = decode_tree(&bytes);
		let verdict = match &decoded {
			Ok(_) => "ok".to_string(),
			Err(e) => format!("{e:?}"),
		};
		assert_eq!(verdict, v["result"].as_str().unwrap(), "{}: verdict", v["name"]);
		if let Ok(tree) = decoded {
			assert_eq!((tree.proofs(), tree.transfers() as u32, tree.depth()), (proofs, transfers, depth), "{}", v["name"]);
			// BC-3: every child's depth is within CHILD_DEPTH_MAX when the tree is accepted.
			assert!(u64::from(depth) <= bundle::CHILD_DEPTH_MAX + 1);
			// Every record unclaimed: every node's attr is the unclaimed one.
			assert_eq!(tree.attr(), native::unclaimed_attr());
		}
	}
}

/// Specification 0.5.1 §15.2 (SPEC-203, SPEC-207, SPEC-213): every decoding rejection whose error
/// is the tree field's is refused by the library decoder with the vector's error. The tree field
/// starts after the version, the anchor count and 129 bytes per anchor entry. The other
/// rejections (version, anchors, transfers, outputs, inputs, length) are the node crate's
/// (`ab-statement-equivalence.md` D-11) and are counted, not checked, here.
#[test]
fn every_tree_field_rejection_is_refused() {
	const TREE_ERRORS: [&str; 9] = ["TreeKind", "Count", "Arity", "Depth", "HostScript", "PayeeCount", "PayeeDuplicate", "PayeeIndex", "PayeeOrder"];
	let vectors = common::load04(VER, "bundle");
	let (mut refused, mut others) = (std::collections::BTreeMap::<String, usize>::new(), 0);
	for v in vectors.iter().filter(|v| v["kind"] == "decode-reject") {
		let error = v["error"].as_str().unwrap();
		if !TREE_ERRORS.contains(&error) {
			others += 1;
			continue;
		}
		let b = hex::decode(v["encoding"].as_str().unwrap()).unwrap();
		let at = 2 + 129 * usize::from(b[1]);
		let got = decode_tree_prefix(&b[at..]).map(|_| ()).map_err(|e| format!("{e:?}"));
		assert_eq!(got, Err(error.to_string()), "{}", v["name"]);
		*refused.entry(error.to_string()).or_default() += 1;
	}
	let counts = refused.iter().map(|(e, n)| (e.as_str(), *n)).collect::<Vec<_>>();
	assert_eq!(
		counts,
		[("Arity", 3), ("Count", 2), ("Depth", 1), ("HostScript", 11), ("PayeeCount", 1), ("PayeeDuplicate", 1), ("PayeeIndex", 2), ("PayeeOrder", 2), ("TreeKind", 1)],
		"the tree-field rejections of 0.5.1"
	);
	assert_eq!(others, 22, "the rejections outside the tree field");
	// 0.5.0's layout (a record as LE16(share) || script_len || script) no longer decodes as a
	// claimed record: a sub-bundle of one with a P2PKH record written inline, with no table.
	let mut old = vec![0x00, 0x01, 0x00, 0x00, 25, 0x76, 0xa9, 0x14];
	old.extend([7u8; 20]);
	old.extend([0x88, 0xac]);
	assert!(decode_tree(&old).is_err());
}
