//! B's virtual binary tree (parameters section 21): a published merge of up to four children,
//! and a sub-bundle of up to four leaves, proven as two **internal** nodes of arity 2 and one
//! **top** node, the published statement (`bstmt`, specification 0.5.1 section 15.3) unchanged.
//!
//! The statements here are the main circuits' statement parts, without the slots (the
//! verifiers of the children's proofs), as `crate::bundle` gives the published ones:
//!
//! - [`internal_statement`]: BC-3's binding for each of its two children (the child's proof is
//!   a proof for the digest recomputed from the child's six cells, P1) and the node's public
//!   commitment `E = H_int(1 || LE16(k_I) || cells_1 || cells_2 || c)` over the cells themselves
//!   and its own prover's 32-byte record cell `c` (BC-6 (a), since 0.5.1).
//! - [`top_statement_rec`]: recomputes both internal commitments from the **same** cell wires
//!   that enter the published merge's hash (P2) and the **same** record-cell wires that enter
//!   `attr` (BC-6 (b)), compares them with its slots' public words, and states the published
//!   digest with `LE16(k)` of the real children (P4) and `attr = H_node-recs(c_A || c_1 || c_2
//!   || c_T)`.
//! - [`slot_kind`]: the third node kind (P3): a slot of a published node accepts kinds 0
//!   (level 0) and 1 (merge) under `K0` / `KM`; a slot of a top node accepts kind 2 only, under
//!   `KI`.
//! - The level-0 pair, [`internal0_statement`] and [`top0_statement`], over leaf `pi` digests.
//!
//! **BC-6 (specification 0.5.1 §15.3, SPEC-208).** A record node is proved by two or three of
//! B's proofs, each paid at its own prover's script. (a) An Internal statement commits to a
//! record cell `c`, a free witness of its prover (the cell of its payout script, or zero): the
//! proof verifies under `E` only, and `E` fixes `c`. (b) A Top circuit takes four record cells
//! `c_A`, `c_1`, `c_2`, `c_T`; `c_1` and `c_2` are the cells inside the commitments it compares
//! with its left and right slot, `c_2` is asserted zero when the node has no right Internal
//! proof (`k_R = 0`), and `c_A`, `c_T` are free. (c) Nothing else of the published statement
//! moves: the public words of every node kind are as before.
//!
//! Provenance: Original (the Ycash developers, 2026), the design of `yugen-proofs/docs/
//! design-b-aggregation.md` option (d) under its referee's conditions P1 to P4. BC-6 is
//! Published (the specification's rule, SPEC-208); its realisation here (the cell as the last
//! 32 bytes of the `H_int` body, the Top recomputing `E` on the wires `H_node-recs` reads) is
//! Adapted from P2's construction for the child cells.

use binius_frontend::{CircuitBuilder, Wire};

use crate::{
	bundle::{self, ChildCells, Count, Rules, SLOT_I1, SLOT_I2, id, node_digest},
	sponge::{self, Stream},
};

/// The framing identifier of an internal commitment. B-private: it never enters a published
/// statement. Registry reservation is a specification edit (referee condition 4).
pub const INTERNAL: u8 = 0xbf;
/// The first body byte of a commitment: over child cells (a merge's) or over leaf digests.
pub const OVER_CELLS: u8 = 1;
pub const OVER_LEAVES: u8 = 0;

/// The three node kinds of B's tree as slot flags.
pub const KIND_LEVEL0: u64 = 0;
pub const KIND_MERGE: u64 = 1;
pub const KIND_INTERNAL: u64 = 2;
pub const KIND_INTERNAL0: u64 = 3;

/// What a slot verifies.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Accept {
	/// A slot of an internal node, or of any published node: a published child (kind 0 or 1).
	Published,
	/// A slot of a top node: an internal node's proof (kind 2).
	Internal,
	/// A slot of a top-0 node: an internal-0 node's proof (kind 3, under `KI0`).
	Internal0,
}

fn mask(b: &CircuitBuilder, cond: Wire) -> Wire {
	b.select(cond, b.add_constant_64(u64::MAX), b.add_constant_64(0))
}

/// P3: the slot's kind flag `f` and the key digest of the child's statement identifier. With
/// `Published`, `f` is 0 or 1 and the identifier's key is `K0` or `KM`; with `Internal`, `f` is
/// 2 and the key is `KI`. Every other flag has no satisfying assignment.
pub fn slot_kind(b: &CircuitBuilder, f: Wire, k0: &[Wire; 4], km: &[Wire; 4], ki: &[Wire; 4], ki0: &[Wire; 4], id_key: &[Wire; 4], accept: Accept) {
	let (zero, one, two) = (b.add_constant_64(0), b.add_constant_64(1), b.add_constant_64(2));
	match accept {
		Accept::Published => {
			b.assert_eq("f is 0 or 1", b.band(f, b.add_constant_64(!1)), zero);
			let merge = mask(b, b.icmp_eq(f, one));
			for i in 0..4 {
				let chosen = b.bxor(b.band(km[i], merge), b.band(k0[i], b.bnot(merge)));
				b.assert_eq(format!("id.key[{i}]"), id_key[i], chosen);
			}
		}
		Accept::Internal => {
			b.assert_eq("f is 2", f, two);
			for i in 0..4 {
				b.assert_eq(format!("id.key[{i}]"), id_key[i], ki[i]);
			}
		}
		Accept::Internal0 => {
			b.assert_eq("f is 3", f, b.add_constant_64(3));
			for i in 0..4 {
				b.assert_eq(format!("id.key[{i}]"), id_key[i], ki0[i]);
			}
		}
	}
}

/// `H_int(OVER_CELLS || LE16(k_I) || cells_1 || cells_2 || c)`, each child's cells as
/// `depth (1) || count (2) || content (32) || attr (32) || LE32(proofs)`, a position past `k_I`
/// as zeros (so one set of children has one commitment), then the prover's record cell `c`.
/// Body 177 bytes, 181 absorbed: two Keccak-f, as the 145-byte body before 0.5.1.
fn commit_cells(b: &CircuitBuilder, k_i: Wire, cells: &[ChildCells; 2], occupied: &[Wire], c: &[Wire; 4]) -> [Wire; 4] {
	sponge::framed(b, INTERNAL, |s: &mut Stream| {
		s.bytes(&[OVER_CELLS]);
		s.piece(b, k_i, 2);
		for (c, &occ) in cells.iter().zip(occupied) {
			s.piece(b, b.band(c.depth, occ), 1);
			s.piece(b, b.band(c.count, occ), 2);
			s.words(b, &c.content.map(|w| b.band(w, occ)));
			s.words(b, &c.attr.map(|w| b.band(w, occ)));
			s.piece(b, b.band(c.proofs, occ), 4);
		}
		s.words(b, c);
	})
}

/// `H_int(OVER_LEAVES || LE16(n_I) || lpi_1 || lpi_2 || c)`: body 99 bytes, 103 absorbed, one
/// Keccak-f, as the 67-byte body before 0.5.1.
fn commit_leaves(b: &CircuitBuilder, n_i: Wire, lpis: &[[Wire; 4]; 2], occupied: &[Wire], c: &[Wire; 4]) -> [Wire; 4] {
	sponge::framed(b, INTERNAL, |s: &mut Stream| {
		s.bytes(&[OVER_LEAVES]);
		s.piece(b, n_i, 2);
		for (d, &occ) in lpis.iter().zip(occupied) {
			s.words(b, &d.map(|w| b.band(w, occ)));
		}
		s.words(b, c);
	})
}

/// The four record cells of a node as a Top circuit holds them, in slot order `A`, `I1`, `I2`,
/// `T` (`bundle::SLOT_A` ..): `[SLOT_I1]` and `[SLOT_I2]` are the cells of the left and right
/// Internal proof, the other two are free.
pub type RecCells = [[Wire; 4]; 4];

/// BC-6 (b) in a Top circuit: the cell each half's commitment is recomputed with (the wires
/// `attr` reads; zero under the `rec_binding` mutant), and `c_2 = 0` when there is no right
/// Internal proof. Returns the commitment cells of the two halves.
fn bc6_cells(b: &CircuitBuilder, recs: &RecCells, right: Wire, rules: Rules) -> [[Wire; 4]; 2] {
	let zero = b.add_constant_64(0);
	if rules.absent_zero {
		for i in 0..4 {
			b.assert_eq(format!("BC-6: c_2[{i}] is zero without a right proof"), b.band(recs[SLOT_I2][i], b.bnot(right)), zero);
		}
	}
	if rules.rec_binding { [recs[SLOT_I1], recs[SLOT_I2]] } else { [[zero; 4]; 2] }
}

/// An internal node over two published children: BC-3's bounds on each child's cells (depth
/// at most `CHILD_DEPTH_MAX`, proofs below 2^17), each child's digest recomputed from its cells (the caller
/// asserts it equal to the digest words of slot `j`: P1), and the commitment the node states.
/// `k_i` is 1 or 2 (no satisfying assignment otherwise: a node of no child is refused, P4).
/// `c` is the prover's record cell (BC-6 (a)): four free witness words, committed in `E`.
/// Returns `(E, [D_1, D_2])`.
pub fn internal_statement(b: &CircuitBuilder, auth_mode: u8, cells: &[ChildCells; 2], k_i: Wire, c: &[Wire; 4]) -> ([Wire; 4], [[Wire; 4]; 2]) {
	internal_statement_with(b, auth_mode, cells, k_i, c, Rules::default())
}

/// [`internal_statement`] with a choice of rules (mutation tests only): `depth_bound`,
/// `proofs_bound`, `count_bits`.
pub fn internal_statement_with(b: &CircuitBuilder, auth_mode: u8, cells: &[ChildCells; 2], k_i: Wire, c: &[Wire; 4], rules: Rules) -> ([Wire; 4], [[Wire; 4]; 2]) {
	let count = Count::new(b, k_i, 2);
	let zero = b.add_constant_64(0);
	let digests = std::array::from_fn(|j| {
		let c = &cells[j];
		let b = b.subcircuit(format!("internal.child[{j}]"));
		let _ = bundle::child_depth(&b, c.depth, rules);
		if rules.proofs_bound {
			b.assert_eq("proofs_c < 2^17", b.shr(c.proofs, 17), zero);
		}
		if rules.count_bits {
			b.assert_eq("count_c < 2^16", b.shr(c.count, 16), zero);
		}
		node_digest(&b, c.depth, auth_mode, c.count, &c.content, &c.attr, c.proofs)
	});
	(commit_cells(b, k_i, cells, &count.occupied, c), digests)
}

/// The canonical split of a published count `k` (1 to 4) over two internal nodes:
/// `k_L = min(k, 2)`, `k_R = k - k_L`; asserted, so no other split proves the same node (P4).
/// Returns the mask "the right internal node is occupied".
fn split(b: &CircuitBuilder, k: Wire, k_l: Wire, k_r: Wire) -> Wire {
	let zero = b.add_constant_64(0);
	let _ = Count::new(b, k, 4);
	// k_L is 1 or 2.
	let _ = Count::new(b, k_l, 2);
	b.assert_eq("k = k_L + k_R", b.iadd(k_l, k_r).0, k);
	// k_R is 0, 1 or 2.
	b.assert_eq("k_R < 4", b.band(k_r, b.add_constant_64(!3)), zero);
	b.assert_eq("k_R != 3", mask(b, b.icmp_eq(k_r, b.add_constant_64(3))), zero);
	let right = mask(b, b.bnot(b.icmp_eq(k_r, zero)));
	// k_R != 0 forces k_L = 2.
	b.assert_eq("left full before right", b.band(b.bxor(k_l, b.add_constant_64(2)), right), zero);
	right
}

/// The top node of an **unclaimed** published merge: [`top_statement_rec`] with four zero
/// record cells (the Internal proofs in its slots state zero cells too).
pub fn top_statement(b: &CircuitBuilder, auth_mode: u8, halves: &[[ChildCells; 2]; 2], k_half: [Wire; 2], k: Wire, slot_e: &[[Wire; 4]; 2]) -> [Wire; 4] {
	let zero = b.add_constant_64(0);
	top_statement_rec(b, auth_mode, halves, k_half, k, &[[zero; 4]; 4], slot_e)
}

/// The top node of a published merge: the four children's cells (`halves[h]` the two of
/// internal node `h`), the internal nodes' counts, the published count and the node's four
/// record cells `recs`. Recomputes each internal commitment from the same cell wires the
/// published hash reads and the record cell `attr` reads for that half, and asserts it equal to
/// the public words `slot_e[h]` of slot `h` (P2, BC-6 (b); the right slot only when `k_R > 0`,
/// and then `c_2 = 0` is asserted instead). Returns the published digest `D` (BC-3, BC-4 over
/// the first `k` children) with `attr = H_node-recs(c_A || c_1 || c_2 || c_T)`.
pub fn top_statement_rec(b: &CircuitBuilder, auth_mode: u8, halves: &[[ChildCells; 2]; 2], k_half: [Wire; 2], k: Wire, recs: &RecCells, slot_e: &[[Wire; 4]; 2]) -> [Wire; 4] {
	top_statement_with(b, auth_mode, halves, k_half, k, recs, slot_e, Rules::default())
}

/// [`top_statement_rec`] with a choice of rules (mutation tests only): `rec_binding`,
/// `absent_zero`.
#[allow(clippy::too_many_arguments)]
pub fn top_statement_with(b: &CircuitBuilder, auth_mode: u8, halves: &[[ChildCells; 2]; 2], k_half: [Wire; 2], k: Wire, recs: &RecCells, slot_e: &[[Wire; 4]; 2], rules: Rules) -> [Wire; 4] {
	let right = split(b, k, k_half[0], k_half[1]);
	let ones = b.add_constant_64(u64::MAX);
	let zero = b.add_constant_64(0);
	let committed = bc6_cells(b, recs, right, rules);
	for h in 0..2 {
		let b = b.subcircuit(format!("top.half[{h}]"));
		// The internal node's occupancy: the first k_h of its two positions. For an unoccupied
		// right half, k_R = 0 has no occupancy and the slot is not compared.
		let occupied = [mask(&b, b.bnot(b.icmp_eq(k_half[h], zero))), mask(&b, b.icmp_eq(k_half[h], b.add_constant_64(2)))];
		let e = commit_cells(&b, k_half[h], &halves[h], &occupied, &committed[h]);
		let used = if h == 0 { ones } else { right };
		for i in 0..4 {
			b.assert_eq(format!("E[{i}]"), b.band(b.bxor(e[i], slot_e[h][i]), used), zero);
		}
	}
	let children = [halves[0][0], halves[0][1], halves[1][0], halves[1][1]];
	let attr = bundle::node_recs(b, recs);
	bundle::merge_statement_attr(b, auth_mode, &children, k, rules, &attr).0
}

/// An internal node over two leaves: PC-1 and PC-2 on each leaf's 44 public words, each leaf's
/// `pi` digest, and the commitment over the two digests and the prover's record cell `c`
/// (BC-6 (a): four free witness words). `n_i` is 1 or 2.
pub fn internal0_statement(b: &CircuitBuilder, auth_mode: u8, leaves: &[Vec<Wire>; 2], n_i: Wire, c: &[Wire; 4]) -> [Wire; 4] {
	let count = Count::new(b, n_i, 2);
	let mode = b.add_constant_64(u64::from(auth_mode));
	let lpis: [[Wire; 4]; 2] = std::array::from_fn(|j| {
		let b = b.subcircuit(format!("internal0.leaf[{j}]"));
		let words = &leaves[j];
		b.assert_eq("PC-1", words[bundle::AUTH_MODE_WORD], mode);
		let differs = (0..4).map(|i| b.bxor(words[bundle::NF_WORD + i], words[bundle::NF_WORD + 4 + i])).reduce(|x, y| b.bor(x, y)).expect("four words");
		b.assert_non_zero("PC-2", differs);
		bundle::leaf_pi_digest(&b, words)
	});
	commit_leaves(b, n_i, &lpis, &count.occupied, c)
}

/// The top node of a sub-bundle of up to four leaves: the four `pi` digests (`halves[h]`
/// internal node `h`'s), the counts, the node's four record cells `recs` (BC-6 (b), as
/// [`top_statement_rec`]). Returns the published level-0 digest (BC-2: `proofs = 1 + n`) with
/// `attr = H_node-recs(c_A || c_1 || c_2 || c_T)`.
pub fn top0_statement(b: &CircuitBuilder, auth_mode: u8, halves: &[[[Wire; 4]; 2]; 2], n_half: [Wire; 2], n: Wire, recs: &RecCells, slot_e: &[[Wire; 4]; 2]) -> [Wire; 4] {
	top0_statement_with(b, auth_mode, halves, n_half, n, recs, slot_e, Rules::default())
}

/// [`top0_statement`] with a choice of rules (mutation tests only): `rec_binding`,
/// `absent_zero`.
#[allow(clippy::too_many_arguments)]
pub fn top0_statement_with(b: &CircuitBuilder, auth_mode: u8, halves: &[[[Wire; 4]; 2]; 2], n_half: [Wire; 2], n: Wire, recs: &RecCells, slot_e: &[[Wire; 4]; 2], rules: Rules) -> [Wire; 4] {
	let right = split(b, n, n_half[0], n_half[1]);
	let (ones, zero) = (b.add_constant_64(u64::MAX), b.add_constant_64(0));
	let committed = bc6_cells(b, recs, right, rules);
	for h in 0..2 {
		let b = b.subcircuit(format!("top0.half[{h}]"));
		let occupied = [mask(&b, b.bnot(b.icmp_eq(n_half[h], zero))), mask(&b, b.icmp_eq(n_half[h], b.add_constant_64(2)))];
		let e = commit_leaves(&b, n_half[h], &halves[h], &occupied, &committed[h]);
		let used = if h == 0 { ones } else { right };
		for i in 0..4 {
			b.assert_eq(format!("E[{i}]"), b.band(b.bxor(e[i], slot_e[h][i]), used), zero);
		}
	}
	let count = Count::new(b, n, 4);
	let lpis = [halves[0][0], halves[0][1], halves[1][0], halves[1][1]];
	let content = bundle::list_digest(b, id::BUNDLE_LIST, &lpis, &count);
	let proofs = count.is.iter().enumerate().map(|(j, &is)| b.band(is, b.add_constant_64(j as u64 + 2))).reduce(|x, y| b.bxor(x, y)).expect("four");
	let attr = bundle::node_recs(b, recs);
	node_digest(b, b.add_constant_64(0), auth_mode, n, &content, &attr, proofs)
}

/// Out of circuit.
pub mod native {
	use super::{INTERNAL, OVER_CELLS, OVER_LEAVES};
	use crate::{native::{H32, framed}, node::Cells};

	/// `c`: the Internal prover's record cell (BC-6 (a)).
	pub fn commit_cells(k_i: u16, cells: &[Cells], c: &H32) -> H32 {
		let mut body = vec![OVER_CELLS];
		body.extend_from_slice(&k_i.to_le_bytes());
		for j in 0..2 {
			match cells.get(j).filter(|_| j < k_i as usize) {
				Some(c) => {
					body.push(c.depth);
					body.extend_from_slice(&c.count.to_le_bytes());
					body.extend_from_slice(&c.content);
					body.extend_from_slice(&c.attr);
					body.extend_from_slice(&c.proofs.to_le_bytes());
				}
				None => body.extend_from_slice(&[0u8; 71]),
			}
		}
		body.extend_from_slice(c);
		framed(INTERNAL, &body)
	}

	pub fn commit_leaves(n_i: u16, lpis: &[H32], c: &H32) -> H32 {
		let mut body = vec![OVER_LEAVES];
		body.extend_from_slice(&n_i.to_le_bytes());
		for j in 0..2 {
			body.extend_from_slice(lpis.get(j).filter(|_| j < n_i as usize).unwrap_or(&[0u8; 32]));
		}
		body.extend_from_slice(c);
		framed(INTERNAL, &body)
	}

	/// The canonical split of a count over two internal nodes (P4).
	pub fn split(k: usize) -> (usize, usize) {
		let l = k.min(2);
		(l, k - l)
	}
}
