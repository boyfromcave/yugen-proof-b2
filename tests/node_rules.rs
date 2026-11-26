//! C-4 audit G-4 (`yugen-proofs/docs/c4-audit.md`): the node circuits a host keys are the all-on
//! build. For each `bundle::Rules` field, switching it off alone changes the constraint system
//! digest of at least one node statement (sub-bundle, merge, internal); the all-on build equals
//! `NodeMain::build` and the digests pinned below (this head's, per build: the batching step
//! records the challenge field, so the category 1 build has its own). A change to a node circuit
//! changes a pin here, on purpose. Specification 0.5.1 moved every pin but the sub-bundle's
//! (whose attr is an opaque cell as before): the flat merge's attr constant, the internal node's
//! record cell, and the two Top circuits, pinned here since they open attr (BC-6).
#![cfg(feature = "recursion")]

use yugen_proof_b2::{
	bundle::Rules,
	node::{GroupKind, GroupSpec, LeafLayout, NodeMain, SlotKind, Statement, Uniform},
	prove::StatementId,
};

const LEAF: LeafLayout = LeafLayout { n_inner_vars: 9, n_r_x: 5, n_point: [4, 3, 6] };

/// The internal node has uniform slots, which need the 256-bit challenge field (cat1 builds).
fn kinds() -> Vec<(Statement, &'static str, usize, SlotKind)> {
	let mut kinds = vec![
		(Statement::SubBundle, "sub-bundle", 2, SlotKind::Leaf(LEAF)),
		(Statement::Merge, "merge", 2, SlotKind::Node { carried: SlotKind::Leaf(LEAF).groups(), own: GroupSpec { kind: GroupKind::Wiring, n_vars: 11 } }),
	];
	if cfg!(feature = "cat1") {
		kinds.push((Statement::Internal, "internal", 2, SlotKind::Uniform(Uniform { leaf: LEAF, n_wiring: 64 })));
		// The two Top circuits (specification 0.5.1: they open attr, BC-6).
		kinds.push((Statement::Top, "top", 2, SlotKind::Uniform(Uniform { leaf: LEAF, n_wiring: 64 })));
		kinds.push((Statement::Top0, "top-0", 2, SlotKind::Uniform(Uniform { leaf: LEAF, n_wiring: 64 })));
	}
	kinds
}

fn digest(statement: Statement, capacity: usize, kind: &SlotKind, rules: Option<Rules>) -> String {
	let main = match rules {
		Some(rules) => NodeMain::build_with(statement, 0, capacity, kind.clone(), rules),
		None => NodeMain::build(statement, 0, capacity, kind.clone()),
	};
	hex::encode(StatementId::new("node", main.recorded.circuit.constraint_system(), 1, false).cs_digest)
}

/// The all-on digests at this head (specification 0.5.1): 4/4/5 (the default) and 16/16/3 under
/// `shape16`; in cat1 builds the internal node and the two Top circuits too. The sub-bundle key
/// is 0.5.0's in every build (its attr is an opaque cell); every other key is new at 0.5.1.
#[cfg(all(not(feature = "cat1"), not(feature = "shape16")))]
const PINNED: &[&str] = &["f81325916def3fc863921e95abfb598ea45d8a69c5c7461712790bb9cdbf9d5c", "6881aec330755313a4808a9807a9910a7c563a5f5bebc0379c2ec44ab2f8f455"];
#[cfg(all(feature = "cat1", not(feature = "shape16")))]
const PINNED: &[&str] = &[
	"5b2de3f08b13ac49b2d0c025c94bfcdfa58bb0bfc2a5bd2a3be6999c5dbe76d2",
	"19ed046b64ef5b77370ac83e11f1d01fa552590832f5ea397f7d3985000b2124",
	"044d6c15b1dbe81d3bc0495a06c1698f342139265b7a614fd7e08bedddb77909",
	"5df7a6970d4008f81b7bb3193aa61c10f028a23648cdce91aaf76549ad0bf0fb",
	"f6778fa99ad6bc2329d4c34aeb326151e4f1e7dd83fec3a12d65d047e8cf5022",
];
#[cfg(all(not(feature = "cat1"), feature = "shape16"))]
const PINNED: &[&str] = &["f81325916def3fc863921e95abfb598ea45d8a69c5c7461712790bb9cdbf9d5c", "bbefc3449c4e83e282d957090aae3786eefeb5c028c5ea7eb3aa349c5a2b868d"];
#[cfg(all(feature = "cat1", feature = "shape16"))]
const PINNED: &[&str] = &[
	"5b2de3f08b13ac49b2d0c025c94bfcdfa58bb0bfc2a5bd2a3be6999c5dbe76d2",
	"e22015aafaaf6d7cffef9e948e789a7afadfa06e1f4057d94370907b0095e8df",
	"2d81b8f56979497aead5b3e4824c21aabda3c67aff964d2ba63cbf57a84667a1",
	"cb5e9bf6ac364c2eb98f88e47550f4c97014d48b6c4505dc587e32e0c788110e",
	"f6778fa99ad6bc2329d4c34aeb326151e4f1e7dd83fec3a12d65d047e8cf5022",
];

#[test]
fn each_rule_off_changes_a_node_key_and_the_all_on_build_is_pinned() {
	let mut off: Vec<(&str, fn(&mut Rules))> = vec![
		("pc1", |r| r.pc1 = false),
		("pc2", |r| r.pc2 = false),
		("count_range", |r| r.count_range = false),
		("occupancy", |r| r.occupancy = false),
		("depth_bound", |r| r.depth_bound = false),
		("depth_max", |r| r.depth_max = false),
		("proofs_bound", |r| r.proofs_bound = false),
		("proofs_sum", |r| r.proofs_sum = false),
		("count_bits", |r| r.count_bits = false),
		("child_binding", |r| r.child_binding = false),
		("lift", |r| r.lift = false),
	];
	// BC-6's two rules live in the Top circuits, which are built with uniform slots (cat1).
	if cfg!(feature = "cat1") {
		off.push(("rec_binding", |r| r.rec_binding = false));
		off.push(("absent_zero", |r| r.absent_zero = false));
	}
	let n_rules = off.len();
	let kinds = kinds();
	let all_on = kinds.iter().map(|(s, _, c, k)| digest(*s, *c, k, Some(Rules::default()))).collect::<Vec<_>>();
	for (i, (s, name, c, k)) in kinds.iter().enumerate() {
		assert_eq!(digest(*s, *c, k, None), all_on[i], "{name}: build() is build_with(all on)");
		println!("PIN {name} {}", all_on[i]);
	}
	let mut changed = Vec::new();
	for (field, switch) in off {
		let mut rules = Rules::default();
		switch(&mut rules);
		let which = kinds
			.iter()
			.enumerate()
			.filter(|(i, (s, _, c, k))| digest(*s, *c, k, Some(rules)) != all_on[*i])
			.map(|(_, (_, name, _, _))| *name)
			.collect::<Vec<_>>();
		println!("RULE {field} off changes: {which:?}");
		assert!(!which.is_empty(), "{field}: no node key changes with it off");
		changed.push(field);
	}
	assert_eq!(changed.len(), n_rules);
	assert_eq!(n_rules, if cfg!(feature = "cat1") { 13 } else { 11 });
	assert_eq!(all_on, PINNED, "the all-on node keys are the pinned ones");
}
