//! Parameters section 21: B's virtual binary tree, conditions P1 to P4 of the aggregation
//! referee (`yugen-proofs/docs/b-aggregation-referee.md` section 1 and condition 3), on the
//! statement parts of the internal and top nodes (the slots' verifiers are not in these
//! circuits; what a slot binds is modelled by the public words the gadgets compare).
#![cfg(feature = "recursion")]

use binius_core::word::Word;
use binius_frontend::{Circuit, CircuitBuilder, Wire};
use yugen_proof_b2::{
	bundle::{ChildCells, digest_of_words, native, words_of_digest},
	bvirt::{self, Accept},
	node::Cells,
};

type H32 = [u8; 32];

/// The commitments of Internal provers that claim no record (a zero record cell). BC-6 with
/// claimed cells is `tests/bc6.rs`.
fn cc(k: u16, cells: &[Cells]) -> H32 {
	bvirt::native::commit_cells(k, cells, &[0u8; 32])
}

fn cl(n: u16, lpis: &[H32]) -> H32 {
	bvirt::native::commit_leaves(n, lpis, &[0u8; 32])
}

fn cells_wires(b: &CircuitBuilder) -> ChildCells {
	ChildCells {
		depth: b.add_witness(),
		count: b.add_witness(),
		content: std::array::from_fn(|_| b.add_witness()),
		attr: std::array::from_fn(|_| b.add_witness()),
		proofs: b.add_witness(),
	}
}

fn fill_cells(w: &mut binius_frontend::WitnessFiller<'_>, wires: &ChildCells, c: &Cells) {
	w[wires.depth] = Word::from_u64(c.depth.into());
	w[wires.count] = Word::from_u64(c.count.into());
	for (&x, v) in wires.content.iter().zip(words_of_digest(&c.content)) {
		w[x] = v;
	}
	for (&x, v) in wires.attr.iter().zip(words_of_digest(&c.attr)) {
		w[x] = v;
	}
	w[wires.proofs] = Word::from_u64(c.proofs.into());
}

fn fill4(w: &mut binius_frontend::WitnessFiller<'_>, wires: &[Wire; 4], d: &H32) {
	for (&x, v) in wires.iter().zip(words_of_digest(d)) {
		w[x] = v;
	}
}

fn child(i: u8, depth: u8) -> Cells {
	let sub = depth == 0;
	Cells {
		depth,
		count: 2 + u16::from(i % 3),
		content: [i.wrapping_mul(37).wrapping_add(1); 32],
		attr: if sub { [i ^ 0x5a; 32] } else { native::unclaimed_attr() },
		proofs: 3 + 5 * u32::from(i),
	}
}

/// The internal node: its two children's cells, the count, the digest words of its two
/// slots (what each child proof states), and the public commitment.
struct Internal {
	circuit: Circuit,
	cells: [ChildCells; 2],
	k: Wire,
	slot_d: [[Wire; 4]; 2],
	e: [Wire; 4],
}

fn internal() -> Internal {
	let b = CircuitBuilder::new();
	let cells = [cells_wires(&b), cells_wires(&b)];
	let k = b.add_witness();
	let slot_d: [[Wire; 4]; 2] = std::array::from_fn(|_| std::array::from_fn(|_| b.add_witness()));
	let e: [Wire; 4] = std::array::from_fn(|_| b.add_inout());
	let zero = b.add_constant_64(0);
	let (computed, digests) = bvirt::internal_statement(&b, 0, &cells, k, &[zero; 4]);
	for j in 0..2 {
		for i in 0..4 {
			// P1: the proof in slot j is a proof for the digest recomputed from the cells.
			b.assert_eq(format!("slot[{j}].D[{i}]"), slot_d[j][i], digests[j][i]);
		}
	}
	for i in 0..4 {
		b.assert_eq(format!("E[{i}]"), e[i], computed[i]);
	}
	Internal { circuit: b.build(), cells, k, slot_d, e }
}

impl Internal {
	/// `slot_d[j]`: the digest the proof in slot j is for. Returns the stated commitment.
	fn run(&self, cells: &[Cells; 2], k: u64, slot_d: &[H32; 2], e: Option<H32>) -> Option<H32> {
		let mut w = self.circuit.new_witness_filler();
		for j in 0..2 {
			fill_cells(&mut w, &self.cells[j], &cells[j]);
			fill4(&mut w, &self.slot_d[j], &slot_d[j]);
		}
		w[self.k] = Word::from_u64(k);
		let e = e.unwrap_or_else(|| cc(k as u16, cells));
		fill4(&mut w, &self.e, &e);
		self.circuit.populate_wire_witness(&mut w).ok()?;
		Some(digest_of_words(&w.into_value_vec().inout()[..4]))
	}
}

struct Top {
	circuit: Circuit,
	halves: [[ChildCells; 2]; 2],
	k_half: [Wire; 2],
	k: Wire,
	slot_e: [[Wire; 4]; 2],
	d: [Wire; 4],
}

fn top() -> Top {
	let b = CircuitBuilder::new();
	let halves = std::array::from_fn(|_| [cells_wires(&b), cells_wires(&b)]);
	let k_half = [b.add_witness(), b.add_witness()];
	let k = b.add_witness();
	let slot_e: [[Wire; 4]; 2] = std::array::from_fn(|_| std::array::from_fn(|_| b.add_witness()));
	let d: [Wire; 4] = std::array::from_fn(|_| b.add_inout());
	let computed = bvirt::top_statement(&b, 0, &halves, k_half, k, &slot_e);
	for i in 0..4 {
		b.assert_eq(format!("D[{i}]"), d[i], computed[i]);
	}
	Top { circuit: b.build(), halves, k_half, k, slot_e, d }
}

impl Top {
	fn run(&self, cells: &[[Cells; 2]; 2], k_half: [u64; 2], k: u64, slot_e: &[H32; 2], d: &H32) -> bool {
		let mut w = self.circuit.new_witness_filler();
		for h in 0..2 {
			for j in 0..2 {
				fill_cells(&mut w, &self.halves[h][j], &cells[h][j]);
			}
			fill4(&mut w, &self.slot_e[h], &slot_e[h]);
			w[self.k_half[h]] = Word::from_u64(k_half[h]);
		}
		w[self.k] = Word::from_u64(k);
		fill4(&mut w, &self.d, d);
		self.circuit.populate_wire_witness(&mut w).is_ok()
	}
}

/// A published merge of `k` children through the virtual tree: the four positions (the
/// unused repeat child 0), the canonical split, the commitments the internal proofs state,
/// and the published digest.
fn honest(children: &[Cells]) -> ([[Cells; 2]; 2], [u64; 2], [H32; 2], H32) {
	let k = children.len();
	let (l, r) = bvirt::native::split(k);
	let at = |i: usize| if i < k { children[i] } else { children[0] };
	let cells = [[at(0), at(1)], [at(2), at(3)]];
	let left = &children[..l];
	let right = &children[l..];
	let e = [cc(l as u16, left), cc(r as u16, right)];
	let digests = children.iter().map(|c| c.digest(0)).collect::<Vec<_>>();
	let proofs = 1 + children.iter().map(|c| c.proofs).sum::<u32>();
	let depth = 1 + children.iter().map(|c| c.depth).max().unwrap();
	(cells, [l as u64, r as u64], e, native::merge_digest(depth, 0, &digests, proofs))
}

#[test]
fn the_virtual_tree_states_the_published_digest_for_every_k() {
	let (int, top) = (internal(), top());
	println!(
		"COUNT internal statement: AND {} ZERO {} BMUL {}; top statement: AND {} ZERO {} BMUL {}",
		int.circuit.constraint_system().and_constraints.len(),
		int.circuit.constraint_system().zero_constraints.len(),
		int.circuit.constraint_system().bmul_constraints.len(),
		top.circuit.constraint_system().and_constraints.len(),
		top.circuit.constraint_system().zero_constraints.len(),
		top.circuit.constraint_system().bmul_constraints.len(),
	);
	let kids = [child(1, 0), child(2, 1), child(3, 2), child(4, 0)];
	for k in 1..=4 {
		let (cells, kh, e, d) = honest(&kids[..k]);
		assert!(top.run(&cells, kh, k as u64, &e, &d), "k = {k}");
		// The internal nodes state exactly those commitments, on slots holding the children's proofs.
		for h in 0..2 {
			if kh[h] == 0 {
				continue;
			}
			let slot_d = [cells[h][0].digest(0), cells[h][1].digest(0)];
			assert_eq!(int.run(&cells[h], kh[h], &slot_d, None), Some(e[h]), "k = {k}, half {h}");
		}
	}
}

#[test]
fn p1_internal_node_binds_each_slot_to_the_digest_of_its_cells() {
	let int = internal();
	let cells = [child(1, 0), child(2, 1)];
	let slot_d = [cells[0].digest(0), cells[1].digest(0)];
	assert!(int.run(&cells, 2, &slot_d, None).is_some());
	// A proof for another digest in slot 1, the cells unchanged.
	let mut wrong = slot_d;
	wrong[1][0] ^= 1;
	assert!(int.run(&cells, 2, &wrong, None).is_none());
	// The cells changed (a false proofs cell, a false depth cell), the slot's digest not.
	for change in [|c: &mut Cells| c.proofs += 1, |c: &mut Cells| c.depth = 2] {
		let mut false_cells = cells;
		change(&mut false_cells[0]);
		assert!(int.run(&false_cells, 2, &slot_d, None).is_none());
	}
	// The commitment of other cells.
	let other = cc(2, &[child(9, 0), cells[1]]);
	assert!(int.run(&cells, 2, &slot_d, Some(other)).is_none());
}

#[test]
fn p1_top_refuses_passed_cells_inconsistent_with_the_internal_proof() {
	let top = top();
	let kids = [child(1, 0), child(2, 1), child(3, 1), child(4, 0)];
	let (cells, kh, e, d) = honest(&kids);
	// The top fed a false proofs cell (MAX_TREE_PROOFS bypass) or depth cell: the internal
	// commitments no longer match, whatever digest it states.
	for change in [|c: &mut Cells| c.proofs += 1000, |c: &mut Cells| c.depth = 0, |c: &mut Cells| c.count += 1] {
		let mut bad = cells;
		change(&mut bad[1][0]);
		let kids_bad = [bad[0][0], bad[0][1], bad[1][0], bad[1][1]];
		let (_, _, _, d_bad) = honest(&kids_bad);
		assert!(!top.run(&bad, kh, 4, &e, &d_bad));
		assert!(!top.run(&bad, kh, 4, &e, &d));
	}
}

#[test]
fn p2_top_hash_input_is_the_slot_public_input() {
	let top = top();
	let kids = [child(1, 0), child(2, 1), child(3, 2), child(4, 0)];
	let (cells, kh, e, d) = honest(&kids);
	assert!(top.run(&cells, kh, 4, &e, &d));
	// The internal proofs swapped across the slots.
	assert!(!top.run(&cells, kh, 4, &[e[1], e[0]], &d));
	// The children reordered in the hash but not in the slots, and the reverse.
	let swapped = [[cells[0][1], cells[0][0]], cells[1]];
	let (_, _, _, d_swapped) = honest(&[swapped[0][0], swapped[0][1], swapped[1][0], swapped[1][1]]);
	assert!(!top.run(&swapped, kh, 4, &e, &d_swapped));
	// One word of a slot's commitment.
	let mut bad = e;
	bad[1][31] ^= 0x80;
	assert!(!top.run(&cells, kh, 4, &bad, &d));
}

#[test]
fn p3_a_slot_accepts_its_own_kinds_only() {
	for accept in [Accept::Published, Accept::Internal] {
		let b = CircuitBuilder::new();
		let f = b.add_witness();
		let keys: [[Wire; 4]; 5] = std::array::from_fn(|_| std::array::from_fn(|_| b.add_witness()));
		bvirt::slot_kind(&b, f, &keys[0], &keys[1], &keys[2], &keys[4], &keys[3], accept);
		let circuit = b.build();
		let (k0, km, ki) = ([1u8; 32], [2u8; 32], [3u8; 32]);
		let run = |flag: u64, id_key: &H32| {
			let mut w = circuit.new_witness_filler();
			w[f] = Word::from_u64(flag);
			for (keys, key) in keys.iter().zip([&k0, &km, &ki, id_key]) {
				fill4(&mut w, keys, key);
			}
			circuit.populate_wire_witness(&mut w).is_ok()
		};
		match accept {
			Accept::Internal0 => unreachable!("tests/uroot.rs, the_internal0_slot_kind_takes_ki0_only"),
			Accept::Published => {
				assert!(run(0, &k0) && run(1, &km));
				// An internal proof (kind 2 under KI, or claimed as kind 0 or 1 under KI).
				assert!(!run(2, &ki) && !run(0, &ki) && !run(1, &ki) && !run(3, &km));
			}
			Accept::Internal => {
				assert!(run(2, &ki));
				// A published proof in a top node's slot.
				assert!(!run(0, &k0) && !run(1, &km) && !run(2, &km) && !run(2, &k0) && !run(1, &ki));
			}
		}
	}
}

#[test]
fn p4_counts_below_four_and_the_canonical_split() {
	let (int, top) = (internal(), top());
	let kids = [child(1, 0), child(2, 1), child(3, 2)];
	// k = 3: only the split (2, 1).
	let (cells, kh, e, d) = honest(&kids);
	assert_eq!(kh, [2, 1]);
	assert!(top.run(&cells, kh, 3, &e, &d));
	let e12 = [cc(1, &kids[..1]), cc(2, &kids[1..])];
	let cells12 = [[kids[0], kids[0]], [kids[1], kids[2]]];
	assert!(!top.run(&cells12, [1, 2], 3, &e12, &d));
	assert!(!top.run(&cells, [3, 0], 3, &e, &d));
	assert!(!top.run(&cells, [2, 1], 4, &e, &d));
	// The digest a top states carries LE16(k) of the real children: k = 3 as 4 is refused.
	let (_, _, _, d4) = honest(&[kids[0], kids[1], kids[2], kids[0]]);
	assert!(!top.run(&cells, kh, 3, &e, &d4));
	// k = 0 and k = 5.
	assert!(!top.run(&cells, [0, 0], 0, &e, &d));
	assert!(!top.run(&cells, [2, 3], 5, &e, &d));
	// k = 1: the right slot is not read (whatever it holds), the left internal node has one child.
	let (cells1, kh1, e1, d1) = honest(&kids[..1]);
	assert_eq!(kh1, [1, 0]);
	assert!(top.run(&cells1, kh1, 1, &[e1[0], [7u8; 32]], &d1));
	// An internal node of no child, or of three.
	let slot_d = [kids[0].digest(0), kids[0].digest(0)];
	assert!(int.run(&[kids[0], kids[0]], 0, &slot_d, None).is_none());
	assert!(int.run(&[kids[0], kids[0]], 3, &slot_d, None).is_none());
	// One child: the unused position's cells are not in the commitment.
	let e_one = int.run(&[kids[0], kids[0]], 1, &slot_d, None).unwrap();
	assert_eq!(e_one, cc(1, &kids[..1]));
}

/// Internal-node referee condition 2: a count cell at or over 2^16 is refused by the internal
/// node (the hash reads its low 16 bits, so only the range check can refuse it).
#[test]
fn c2_a_count_cell_over_16_bits_is_refused() {
	let int = internal();
	let cells = [child(1, 0), child(2, 1)];
	let slot_d = [cells[0].digest(0), cells[1].digest(0)];
	let run = |extra: u64| {
		let mut w = int.circuit.new_witness_filler();
		for j in 0..2 {
			fill_cells(&mut w, &int.cells[j], &cells[j]);
			fill4(&mut w, &int.slot_d[j], &slot_d[j]);
		}
		w[int.cells[1].count] = Word::from_u64(u64::from(cells[1].count) | extra);
		w[int.k] = Word::from_u64(2);
		fill4(&mut w, &int.e, &cc(2, &cells));
		int.circuit.populate_wire_witness(&mut w).is_ok()
	};
	assert!(run(0));
	assert!(!run(1 << 16));
	assert!(!run(1 << 40));
	// The same bound in the published merge statement.
	let b = CircuitBuilder::new();
	let wires = [cells_wires(&b), cells_wires(&b)];
	let k = b.add_witness();
	let d: [Wire; 4] = std::array::from_fn(|_| b.add_inout());
	let (computed, _) = yugen_proof_b2::bundle::merge_statement(&b, 0, &wires, k);
	for i in 0..4 {
		b.assert_eq(format!("D[{i}]"), d[i], computed[i]);
	}
	let circuit = b.build();
	let digests = cells.iter().map(|c| c.digest(0)).collect::<Vec<_>>();
	let honest_d = native::merge_digest(2, 0, &digests, 1 + cells[0].proofs + cells[1].proofs);
	let run = |extra: u64| {
		let mut w = circuit.new_witness_filler();
		for j in 0..2 {
			fill_cells(&mut w, &wires[j], &cells[j]);
		}
		w[wires[0].count] = Word::from_u64(u64::from(cells[0].count) | extra);
		w[k] = Word::from_u64(2);
		fill4(&mut w, &d, &honest_d);
		circuit.populate_wire_witness(&mut w).is_ok()
	};
	assert!(run(0));
	assert!(!run(1 << 16));
}

/// The level-0 pair (referee condition 6): leaf words, the internal-0 node, the top-0 node.
mod level0 {
	use super::*;
	use yugen_proof_b2::node::pi_of_words;

	fn leaf(i: u64) -> Vec<Word> {
		let mut w = (0..44u64).map(|j| Word::from_u64((i + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ (j << 3))).collect::<Vec<_>>();
		w[37] = Word::from_u64(0);
		w
	}

	fn lpi(words: &[Word]) -> H32 {
		native::leaf_pi(&pi_of_words(words))
	}

	struct Int0 {
		circuit: Circuit,
		leaves: [Vec<Wire>; 2],
		n: Wire,
		e: [Wire; 4],
	}

	fn int0() -> Int0 {
		let b = CircuitBuilder::new();
		let leaves: [Vec<Wire>; 2] = std::array::from_fn(|_| (0..44).map(|_| b.add_witness()).collect());
		let n = b.add_witness();
		let e: [Wire; 4] = std::array::from_fn(|_| b.add_inout());
		let zero = b.add_constant_64(0);
		let computed = bvirt::internal0_statement(&b, 0, &leaves, n, &[zero; 4]);
		for i in 0..4 {
			b.assert_eq(format!("E[{i}]"), e[i], computed[i]);
		}
		Int0 { circuit: b.build(), leaves, n, e }
	}

	impl Int0 {
		fn run(&self, leaves: &[Vec<Word>; 2], n: u64, e: &H32) -> bool {
			let mut w = self.circuit.new_witness_filler();
			for j in 0..2 {
				for (&x, &v) in self.leaves[j].iter().zip(&leaves[j]) {
					w[x] = v;
				}
			}
			w[self.n] = Word::from_u64(n);
			fill4(&mut w, &self.e, e);
			self.circuit.populate_wire_witness(&mut w).is_ok()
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

	fn top0() -> Top0 {
		let b = CircuitBuilder::new();
		let w4 = |b: &CircuitBuilder| -> [Wire; 4] { std::array::from_fn(|_| b.add_witness()) };
		let halves = [[w4(&b), w4(&b)], [w4(&b), w4(&b)]];
		let n_half = [b.add_witness(), b.add_witness()];
		let n = b.add_witness();
		let recs = [w4(&b), w4(&b), w4(&b), w4(&b)];
		let slot_e = [w4(&b), w4(&b)];
		let d: [Wire; 4] = std::array::from_fn(|_| b.add_inout());
		let computed = bvirt::top0_statement(&b, 0, &halves, n_half, n, &recs, &slot_e);
		for i in 0..4 {
			b.assert_eq(format!("D[{i}]"), d[i], computed[i]);
		}
		Top0 { circuit: b.build(), halves, n_half, n, recs, slot_e, d }
	}

	impl Top0 {
		/// `host`: the cells of slots `A` and `T` (the Internal provers of this file claim none).
		fn run(&self, lpis: &[[H32; 2]; 2], nh: [u64; 2], n: u64, host: &H32, e: &[H32; 2], d: &H32) -> bool {
			let mut w = self.circuit.new_witness_filler();
			for h in 0..2 {
				for j in 0..2 {
					fill4(&mut w, &self.halves[h][j], &lpis[h][j]);
				}
				fill4(&mut w, &self.slot_e[h], &e[h]);
				w[self.n_half[h]] = Word::from_u64(nh[h]);
			}
			w[self.n] = Word::from_u64(n);
			for (wires, cell) in self.recs.iter().zip(recs_of(host)) {
				fill4(&mut w, wires, &cell);
			}
			fill4(&mut w, &self.d, d);
			self.circuit.populate_wire_witness(&mut w).is_ok()
		}
	}

	/// The record cells of a sub-bundle whose A and Top provers claim `host` and whose Internal
	/// provers claim nothing.
	fn recs_of(host: &H32) -> [H32; 4] {
		[*host, [0u8; 32], [0u8; 32], *host]
	}

	fn honest0(lpis: &[H32], host: &H32) -> ([[H32; 2]; 2], [u64; 2], [H32; 2], H32) {
		let n = lpis.len();
		let (l, r) = bvirt::native::split(n);
		let at = |i: usize| if i < n { lpis[i] } else { lpis[0] };
		let e = [cl(l as u16, &lpis[..l]), cl(r as u16, &lpis[l..])];
		([[at(0), at(1)], [at(2), at(3)]], [l as u64, r as u64], e, native::sub_bundle_digest_of_lpis(0, lpis, &native::node_attr(&recs_of(host))))
	}

	#[test]
	fn the_level0_pair_states_the_published_digest_and_refuses() {
		let (int, top) = (int0(), top0());
		let leaves = (0..4).map(leaf).collect::<Vec<_>>();
		let lpis = leaves.iter().map(|w| lpi(w)).collect::<Vec<_>>();
		let host = native::rec_cell(&[0xa9, 0x14, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 0x87]);
		for n in 1..=4 {
			let (h, nh, e, d) = honest0(&lpis[..n], &host);
			assert!(top.run(&h, nh, n as u64, &host, &e, &d), "n = {n}");
			// The internal-0 nodes state those commitments.
			for half in 0..2 {
				if nh[half] == 0 {
					continue;
				}
				let a = 2 * half;
				let pair = [leaves[a].clone(), leaves[if nh[half] == 2 { a + 1 } else { a }].clone()];
				assert!(int.run(&pair, nh[half], &e[half]), "n = {n}, half {half}");
			}
		}
		let (h, nh, e, d) = honest0(&lpis, &host);
		// P2: swapped commitments, a foreign leaf digest, a foreign host record, a false count.
		assert!(!top.run(&h, nh, 4, &host, &[e[1], e[0]], &d));
		let mut bad = h;
		bad[1][0][0] ^= 1;
		assert!(!top.run(&bad, nh, 4, &host, &e, &d));
		assert!(!top.run(&h, nh, 4, &[9u8; 32], &e, &d));
		assert!(!top.run(&h, nh, 3, &host, &e, &d));
		// P4: the canonical split only; n = 0 and 5 refused.
		let (h3, _, _, d3) = honest0(&lpis[..3], &host);
		let e12 = [cl(1, &lpis[..1]), cl(2, &lpis[1..3])];
		assert!(!top.run(&[[lpis[0], lpis[0]], [lpis[1], lpis[2]]], [1, 2], 3, &host, &e12, &d3));
		assert!(!top.run(&h3, [3, 0], 3, &host, &e12, &d3));
		assert!(!top.run(&h, [0, 0], 0, &host, &e, &d));
		assert!(!top.run(&h, [2, 3], 5, &host, &e, &d));
		// Internal-0: PC-1 (another mode), PC-2 (equal nullifier words), n = 0 and 3, a false E.
		let pair = [leaves[0].clone(), leaves[1].clone()];
		assert!(int.run(&pair, 2, &e[0]));
		let mut pc1 = pair.clone();
		pc1[1][37] = Word::from_u64(1);
		assert!(!int.run(&pc1, 2, &cl(2, &[lpis[0], lpi(&pc1[1])])));
		let mut pc2 = pair.clone();
		for i in 0..4 {
			pc2[0][10 + i] = pc2[0][6 + i];
		}
		assert!(!int.run(&pc2, 2, &cl(2, &[lpi(&pc2[0]), lpis[1]])));
		assert!(!int.run(&pair, 0, &e[0]));
		assert!(!int.run(&pair, 3, &e[0]));
		assert!(!int.run(&pair, 2, &e[1]));
		// One leaf: the unused position is not in the commitment.
		assert!(int.run(&[leaves[0].clone(), leaves[0].clone()], 1, &cl(1, &lpis[..1])));
	}
}
