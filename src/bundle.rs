//! The bundle statement of specification 0.5.1 section 15.3 (the 345-byte leaf `pi`, BC-1 on the
//! 0.4 leaf; since 0.5.1 the `attr` cell of every node is `H_node-recs` of four record cells,
//! SPEC-208) and the sub-bundle circuit.
//!
//! * [`native`]: the statement hashes out of circuit, written from the specification text and
//!   tested against `vectors/bundle.json`.
//! * [`leaf_pi_digest`], [`list_digest`], [`node_digest`], [`sub_bundle_statement`],
//!   [`merge_statement`]: the same hashes and the rules BC-1 to BC-4 as gadgets, without the
//!   proof verifiers. `tests/bundle_statement.rs` runs them on every vector.
//! * [`SubMain`], [`StampedSub`]: the stamped sub-bundle without claim batching (kept for the
//!   `stamped` and `sverify` measurements). The node circuits in use are `crate::node`'s.
//!
//! **Count.** A circuit has a capacity `K` and proves any count `n`, `1 <= n <= K`: every
//! slot verifies a leaf proof, and only the first `n` leaf digests enter `Hvar_bundle-list`.
//! A host with fewer than `K` leaves repeats one of its leaf proofs in the unused slots.
//! Nothing but the first `n` digests, `n`, the mode and `attr` reaches the public input.
//!
//! **Records (0.5.1).** [`node_recs`] is `H_node-recs(c_A || c_I1 || c_I2 || c_T)` in circuit;
//! only the Top circuits of `crate::bvirt` call it (BC-6). The gadgets of this file take `attr`
//! as an opaque cell (BC-2, BC-4). `crate::tree` (also `native::tree`) decodes the tree field with its payee table
//! (SPEC-213); no circuit reads the table.

use binius_core::{constraint_system::ValueVec, word::Word};
use binius_frontend::{Circuit, CircuitBuilder, Wire};
use binius_recursion::Error;

use crate::sponge::{self, RATE_LANES, SHAKE_PAD, Stream};

/// Registry identifiers of section 3.2 used by the bundle statement.
pub mod id {
	pub const LEAF_PI: u8 = 0x80;
	pub const BUNDLE_LIST: u8 = 0x81;
	pub const HOST_SCRIPT: u8 = 0x82;
	pub const HOST_REC: u8 = 0x83;
	pub const BUNDLE_KIDS: u8 = 0x84;
	pub const BUNDLE_NODE: u8 = 0x85;
	/// `node-recs` (0.5.1, SPEC-208): fixed, 128 bytes in, 32 out.
	pub const NODE_RECS: u8 = 0x8a;
}

/// The record slots of a node in cell order (0.5.1 §15.2): System A's proof, System B's left and
/// right Internal proofs, System B's Top proof.
pub const SLOT_A: usize = 0;
pub const SLOT_I1: usize = 1;
pub const SLOT_I2: usize = 2;
pub const SLOT_T: usize = 3;

/// `pi` of 0.4 section 15.3 (0.3.2: 281 bytes).
pub const PI_BYTES: usize = 345;
/// The 0.4 leaf's public words (`statement04::N_PUBLIC`; 0.3.2: 36).
pub const N_PUBLIC_WORDS: usize = 44;
/// Position of `auth_mode` (P8) among the 44 public words (0.3.2: 31).
pub const AUTH_MODE_WORD: usize = 37;
/// Offset of `auth_mode` in `pi` (0.3.2: 248).
pub const AUTH_MODE_BYTE: usize = 8 * AUTH_MODE_WORD;
/// First word of `nf_1` among the public words (after the six of `anchor_root`; 0.3.2: 4);
/// `nf_2` follows at `NF_WORD + 4`.
pub const NF_WORD: usize = 6;
/// The tree shape: 4/4/5 (spec 0.4.9, SPEC-201); `shape16` is 0.4.8's 16/16/3, kept for its vectors.
#[cfg(feature = "shape16")]
pub const BUNDLE_LEAVES_MAX: usize = 16;
#[cfg(feature = "shape16")]
pub const BUNDLE_ARITY_MAX: usize = 16;
#[cfg(feature = "shape16")]
pub const BUNDLE_DEPTH_MAX: u8 = 3;
#[cfg(not(feature = "shape16"))]
pub const BUNDLE_LEAVES_MAX: usize = 4;
#[cfg(not(feature = "shape16"))]
pub const BUNDLE_ARITY_MAX: usize = 4;
#[cfg(not(feature = "shape16"))]
pub const BUNDLE_DEPTH_MAX: u8 = 5;
/// BC-3: a child's depth is at most `BUNDLE_DEPTH_MAX - 1` (2 at 0.4.8, 4 under 4/4/5).
pub const CHILD_DEPTH_MAX: u64 = BUNDLE_DEPTH_MAX as u64 - 1;

/// The statement hashes out of circuit.
pub mod native {
	use super::{AUTH_MODE_BYTE, PI_BYTES, id};
	use crate::{
		native::{H32, framed},
		witness04::Public,
	};

	/// `pi` of section 15.3: the 345 bytes `H_leaf-pi` absorbs.
	pub fn pi_bytes(p: &Public) -> [u8; PI_BYTES] {
		let mut pi = Vec::with_capacity(PI_BYTES);
		pi.extend_from_slice(&p.anchor_root);
		pi.extend_from_slice(&p.nf[0]);
		pi.extend_from_slice(&p.nf[1]);
		pi.extend_from_slice(&p.cm[0]);
		pi.extend_from_slice(&p.cm[1]);
		pi.extend_from_slice(&p.fee.to_le_bytes());
		pi.extend_from_slice(&p.vb_in.to_le_bytes());
		pi.extend_from_slice(&p.vb_out.to_le_bytes());
		pi.extend_from_slice(&p.m);
		pi.push(p.auth_mode as u8);
		pi.extend_from_slice(&p.reg_root);
		pi.try_into().expect("345 bytes")
	}

	/// The 44 public words of the leaf circuit for a `pi`: the inverse of [`pi_bytes`].
	pub fn pi_words(pi: &[u8; PI_BYTES]) -> Vec<u64> {
		let le = |bytes: &[u8]| {
			bytes
				.chunks(8)
				.map(|c| u64::from_le_bytes(c.try_into().expect("8 bytes")))
				.collect::<Vec<_>>()
		};
		let mut words = le(&pi[..AUTH_MODE_BYTE]);
		words.push(u64::from(pi[AUTH_MODE_BYTE]));
		words.extend(le(&pi[AUTH_MODE_BYTE + 1..]));
		words
	}

	pub fn leaf_pi(pi: &[u8; PI_BYTES]) -> H32 {
		framed(id::LEAF_PI, pi)
	}

	/// `Hvar_id(x)`: the body is `LE64(len(x)) || x`.
	pub fn hvar(id: u8, x: &[u8]) -> H32 {
		let mut body = (x.len() as u64).to_le_bytes().to_vec();
		body.extend_from_slice(x);
		framed(id, &body)
	}

	/// `H_host-rec(Hvar_host-script(script) || LE16(share))`. Since 0.5.1 the only caller with
	/// a meaning is [`rec_cell`] (share 0: the `share` field is dropped, SPEC-207).
	pub fn host_rec(host_script: &[u8], share: u16) -> H32 {
		let mut body = hvar(id::HOST_SCRIPT, host_script).to_vec();
		body.extend_from_slice(&share.to_le_bytes());
		framed(id::HOST_REC, &body)
	}

	/// The record cell of one slot (0.5.1 §15.3, SPEC-208): 32 zero bytes when the slot is
	/// unclaimed (empty script) or absent, else `H_host-rec(Hvar_host-script(script) || LE16(0))`
	/// over the script bytes (never over a payee index, SPEC-213). The template rule is the
	/// decoder's ([`tree::decode_tree`]); this function hashes what it is given.
	pub fn rec_cell(script: &[u8]) -> H32 {
		if script.is_empty() { [0u8; 32] } else { host_rec(script, 0) }
	}

	/// The number of records of a record node of `inputs` leaves or children (SPEC-207): `A`,
	/// `I1`, `T` for 1 or 2 inputs, and `I2` too for 3 or 4 (the split of `bvirt::native::split`).
	pub fn record_slots(inputs: usize) -> usize {
		if inputs <= 2 { 3 } else { 4 }
	}

	/// The four record cells of a node in slot order `A`, `I1`, `I2`, `T` from its record list
	/// (0, 3 or 4 scripts): a list of three is `A`, `I1`, `T`; an absent slot is zero.
	pub fn node_cells<S: AsRef<[u8]>>(recs: &[S]) -> [H32; 4] {
		assert!(matches!(recs.len(), 0 | 3 | 4), "a record list has 0, 3 or 4 entries");
		let mut cells = [[0u8; 32]; 4];
		for (i, script) in recs.iter().enumerate() {
			let slot = if recs.len() == 3 && i == 2 { super::SLOT_T } else { i };
			cells[slot] = rec_cell(script.as_ref());
		}
		cells
	}

	/// The `attr` cell of every node (0.5.1 §15.3, SPEC-208):
	/// `H_node-recs(c_A || c_I1 || c_I2 || c_T)`, 132 absorbed bytes, one Keccak-f.
	pub fn node_attr(cells: &[H32; 4]) -> H32 {
		framed(id::NODE_RECS, &cells.concat())
	}

	/// `attr` of a node whose four cells are zero: every unclaimed node and every merge of one.
	pub fn unclaimed_attr() -> H32 {
		node_attr(&[[0u8; 32]; 4])
	}

	/// The exact templates of a record script (SPEC-203): script_len in {0, 23, 25, 35}.
	pub fn script_template_ok(s: &[u8]) -> bool {
		match s.len() {
			0 => true,
			// OP_HASH160 <20> OP_EQUAL
			23 => s[0] == 0xa9 && s[1] == 0x14 && s[22] == 0x87,
			// OP_DUP OP_HASH160 <20> OP_EQUALVERIFY OP_CHECKSIG
			25 => s[..3] == [0x76, 0xa9, 0x14] && s[23..] == [0x88, 0xac],
			// TX_PQPKH: <32> OP_1|OP_2 OP_CHECKPQSIG (0xc2; quantum plan §4.3)
			35 => s[0] == 0x20 && (s[33] == 0x51 || s[33] == 0x52) && s[34] == 0xc2,
			_ => false,
		}
	}

	/// `H_bundle-node(depth || auth_mode || LE16(count) || content || attr || LE32(proofs))`
	/// (specification 0.3.2, SPEC-109: the 72-byte body).
	pub fn node(depth: u8, auth_mode: u8, count: u16, content: &H32, attr: &H32, proofs: u32) -> H32 {
		let mut body = vec![depth, auth_mode];
		body.extend_from_slice(&count.to_le_bytes());
		body.extend_from_slice(content);
		body.extend_from_slice(attr);
		body.extend_from_slice(&proofs.to_le_bytes());
		framed(id::BUNDLE_NODE, &body)
	}

	/// `attr` is the node's attr cell ([`node_attr`] of its four record cells).
	pub fn sub_bundle_digest_of_lpis(auth_mode: u8, lpis: &[H32], attr: &H32) -> H32 {
		let content = hvar(id::BUNDLE_LIST, &lpis.concat());
		// BC-2: proofs = 1 + n.
		node(0, auth_mode, lpis.len() as u16, &content, attr, 1 + lpis.len() as u32)
	}

	pub fn sub_bundle_digest(auth_mode: u8, pis: &[[u8; PI_BYTES]], attr: &H32) -> H32 {
		let lpis = pis.iter().map(leaf_pi).collect::<Vec<_>>();
		sub_bundle_digest_of_lpis(auth_mode, &lpis, attr)
	}

	/// An unclaimed merge (four zero record cells, [`unclaimed_attr`]). `proofs` is the merge's
	/// own cell: BC-4, `1 + sum of the children's`.
	pub fn merge_digest(depth: u8, auth_mode: u8, children: &[H32], proofs: u32) -> H32 {
		merge_digest_attr(depth, auth_mode, children, proofs, &unclaimed_attr())
	}

	/// A merge with its `attr` cell ([`node_attr`] of its four record cells).
	pub fn merge_digest_attr(depth: u8, auth_mode: u8, children: &[H32], proofs: u32, attr: &H32) -> H32 {
		let content = hvar(id::BUNDLE_KIDS, &children.concat());
		node(depth, auth_mode, children.len() as u16, &content, attr, proofs)
	}

	/// The tree field's decoder (`src/tree.rs`), under the name the statement code uses.
	pub use crate::tree;
}

/// The 32 bytes of a digest held in four public words.
pub fn digest_of_words(words: &[Word]) -> [u8; 32] {
	let mut out = [0u8; 32];
	for (chunk, word) in out.chunks_mut(8).zip(words) {
		chunk.copy_from_slice(&word.as_u64().to_le_bytes());
	}
	out
}

/// The four words of a digest.
pub fn words_of_digest(digest: &[u8; 32]) -> [Word; 4] {
	std::array::from_fn(|i| Word::from_u64(u64::from_le_bytes(digest[8 * i..8 * i + 8].try_into().expect("8 bytes"))))
}

/// `H_leaf-pi(pi)` from the 44 public words of the leaf circuit, in circuit order.
///
/// Precondition: word 37 (`auth_mode`) is below 256; [`sub_bundle_statement`] pins it to the
/// mode (PC-1).
pub fn leaf_pi_digest(b: &CircuitBuilder, words: &[Wire]) -> [Wire; 4] {
	assert_eq!(words.len(), N_PUBLIC_WORDS);
	sponge::framed(b, id::LEAF_PI, |s| {
		s.words(b, &words[..AUTH_MODE_WORD]);
		s.piece(b, words[AUTH_MODE_WORD], 1);
		s.words(b, &words[AUTH_MODE_WORD + 1..]);
	})
}

/// An all-ones word when the MSB-boolean `cond` is true, zero otherwise.
fn mask(b: &CircuitBuilder, cond: Wire) -> Wire {
	b.select(cond, b.add_constant_64(u64::MAX), b.add_constant_64(0))
}

/// The rules a statement gadget enforces. Every field is `true` in a circuit; the mutation pass
/// of `tests/bundle_statement.rs` switches one off at a time and shows that a vector tells the
/// mutant from the circuit.
#[derive(Clone, Copy, Debug)]
pub struct Rules {
	/// PC-1: a leaf's `auth_mode` word is the circuit's mode.
	pub pc1: bool,
	/// PC-2: `nf_1 != nf_2`.
	pub pc2: bool,
	/// The count is between 1 and the capacity.
	pub count_range: bool,
	/// Only the first `n` digests enter the list hash.
	pub occupancy: bool,
	/// BC-3: `depth_c <= CHILD_DEPTH_MAX` (2, or 4 under 4/4/5).
	pub depth_bound: bool,
	/// BC-3: the merge's depth is `1 + max depth_c` (off: always 1).
	pub depth_max: bool,
	/// BC-3: `proofs_c < 2^17`.
	pub proofs_bound: bool,
	/// BC-4: the merge's `proofs` is `1 + sum of proofs_c` over its children (off: always 1).
	pub proofs_sum: bool,
	/// A child's `count` cell is below 2^16 (it is `LE16` in the hash; internal-node referee
	/// condition 2, c4-audit G-3).
	pub count_bits: bool,
	/// BC-3: the proof in a slot is a proof for the digest recomputed from the child's cells
	/// (`node::NodeMain` only).
	pub child_binding: bool,
	/// The lift mode exists (`node::NodeMain` only; off: a level circuit only merges).
	pub lift: bool,
	/// BC-6 (b): the record cells `c_1`, `c_2` a Top circuit hashes into `attr` are the cells
	/// inside the Internal commitments it compares with its slots (off: the commitments are
	/// recomputed with zero cells, so `attr` names cells no Internal proof states).
	pub rec_binding: bool,
	/// BC-6 (b): `c_2` is zero when the node has no right Internal proof (off: free).
	pub absent_zero: bool,
}

impl Default for Rules {
	fn default() -> Self {
		Self {
			pc1: true,
			pc2: true,
			count_range: true,
			occupancy: true,
			depth_bound: true,
			depth_max: true,
			proofs_bound: true,
			proofs_sum: true,
			count_bits: true,
			child_binding: true,
			lift: true,
			rec_binding: true,
			absent_zero: true,
		}
	}
}

/// A count `n` with `1 <= n <= capacity` as masks: `is[j]` is all ones exactly when
/// `n = j + 1`, `occupied[i]` exactly when `i < n`. The count has no satisfying value outside
/// the range.
pub struct Count {
	pub n: Wire,
	pub is: Vec<Wire>,
	pub occupied: Vec<Wire>,
}

impl Count {
	pub fn new(b: &CircuitBuilder, n: Wire, capacity: usize) -> Self {
		Self::with_rules(b, n, capacity, Rules::default())
	}

	pub fn with_rules(b: &CircuitBuilder, n: Wire, capacity: usize, rules: Rules) -> Self {
		assert!((1..=16).contains(&capacity));
		let is = (1..=capacity as u64)
			.map(|j| mask(b, b.icmp_eq(n, b.add_constant_64(j))))
			.collect::<Vec<_>>();
		// Exactly one holds when any holds, since the constants differ.
		let any = is.iter().copied().reduce(|x, y| b.bor(x, y)).expect("capacity >= 1");
		if rules.count_range {
			b.assert_eq("count in range", any, b.add_constant_64(u64::MAX));
		}
		let mut occupied = vec![b.add_constant_64(0); capacity];
		let mut above = b.add_constant_64(0);
		for i in (0..capacity).rev() {
			above = b.bor(above, is[i]);
			occupied[i] = if rules.occupancy { above } else { b.add_constant_64(u64::MAX) };
		}
		Self { n, is, occupied }
	}
}

/// `Hvar_id(d_0 || ... || d_{n-1})` for the first `n` of `digests`, `n` given by `count`.
///
/// The sponge runs over as many blocks as the capacity needs; the bytes past the list are
/// the padding of a list of exactly `n` digests, and the digest is read after the block that
/// padding closes.
pub fn list_digest(b: &CircuitBuilder, id: u8, digests: &[[Wire; 4]], count: &Count) -> [Wire; 4] {
	let capacity = digests.len();
	assert_eq!(count.occupied.len(), capacity);
	let n_bytes = |n: usize| 4 + 8 + 32 * n;
	let n_blocks = |n: usize| n_bytes(n) / (8 * RATE_LANES) + 1;
	let max_blocks = n_blocks(capacity);
	let mut lanes: Vec<Vec<Wire>> = vec![Vec::new(); max_blocks * RATE_LANES];

	// Prefix and LE64(32 n): n is at most 16, so the length is n << 5 in the low word.
	lanes[0].push(b.add_constant_64(u64::from_le_bytes([0x59, 0x67, 0x00, id, 0, 0, 0, 0])));
	lanes[0].push(b.shl(count.n, 32 + 5));
	// Digest i occupies bytes 12 + 32 i onward: each word straddles two lanes.
	for (i, digest) in digests.iter().enumerate() {
		for (j, &word) in digest.iter().enumerate() {
			let kept = b.band(word, count.occupied[i]);
			let lane = 1 + 4 * i + j;
			lanes[lane].push(b.shl(kept, 32));
			lanes[lane + 1].push(b.shr(kept, 32));
		}
	}
	// The padding of a list of n digests: 0x1f after the last byte, 0x80 closing its block.
	for n in 1..=capacity {
		let at = n_bytes(n);
		let pad = b.add_constant_64(u64::from(SHAKE_PAD) << (8 * (at % 8)));
		lanes[at / 8].push(b.band(pad, count.is[n - 1]));
		let last = n_blocks(n) * RATE_LANES - 1;
		lanes[last].push(b.band(b.add_constant_64(0x80 << 56), count.is[n - 1]));
	}
	let zero = b.add_constant_64(0);
	let lanes = lanes
		.into_iter()
		.map(|terms| match terms.len() {
			0 => zero,
			1 => terms[0],
			_ => b.bxor_multi(&terms),
		})
		.collect::<Vec<_>>();

	// Absorb block by block, and keep the digest after the block that closes the list.
	let mut state = None;
	let mut out = [zero; 4];
	for block in 0..max_blocks {
		let after = sponge::absorb(b, state, &lanes[block * RATE_LANES..(block + 1) * RATE_LANES]);
		let closes = (1..=capacity)
			.filter(|&n| n_blocks(n) == block + 1)
			.map(|n| count.is[n - 1])
			.reduce(|x, y| b.bor(x, y));
		if let Some(closes) = closes {
			for (word, &lane) in out.iter_mut().zip(&sponge::digest(&after)) {
				*word = b.bxor(*word, b.band(lane, closes));
			}
		}
		state = Some(after);
	}
	out
}

/// `H_bundle-node(depth || auth_mode || LE16(count) || content || attr || LE32(proofs))`;
/// `depth`, `count` and `proofs` are words below 2^8, 2^16 and 2^32.
pub fn node_digest(
	b: &CircuitBuilder,
	depth: Wire,
	auth_mode: u8,
	count: Wire,
	content: &[Wire; 4],
	attr: &[Wire; 4],
	proofs: Wire,
) -> [Wire; 4] {
	sponge::framed(b, id::BUNDLE_NODE, |s: &mut Stream| {
		s.piece(b, depth, 1);
		s.bytes(&[auth_mode]);
		s.piece(b, count, 2);
		s.words(b, content);
		s.words(b, attr);
		s.piece(b, proofs, 4);
	})
}

/// `H_node-recs(c_A || c_I1 || c_I2 || c_T)` (0.5.1 §15.3, SPEC-208): the `attr` cell from the
/// four record cells in slot order. 132 absorbed bytes, one Keccak-f; the cells sit at offsets
/// 4, 36, 68 and 100, so each word straddles two lanes. Called by the Top circuits only (BC-6).
pub fn node_recs(b: &CircuitBuilder, cells: &[[Wire; 4]; 4]) -> [Wire; 4] {
	sponge::framed(b, id::NODE_RECS, |s: &mut Stream| {
		for cell in cells {
			s.words(b, cell);
		}
	})
}

/// BC-1 without the proof verifier, and BC-2: for each slot the 44 public words of its leaf
/// with PC-1 (`auth_mode` word equals the circuit's mode) and PC-2 (`nf_1 != nf_2`), the
/// leaf digests, and the node digest of the first `n`.
pub fn sub_bundle_statement(
	b: &CircuitBuilder,
	auth_mode: u8,
	leaves: &[Vec<Wire>],
	n: Wire,
	attr: &[Wire; 4],
) -> [Wire; 4] {
	sub_bundle_statement_with(b, auth_mode, leaves, n, attr, Rules::default())
}

/// [`sub_bundle_statement`] with a choice of rules (mutation tests only).
pub fn sub_bundle_statement_with(
	b: &CircuitBuilder,
	auth_mode: u8,
	leaves: &[Vec<Wire>],
	n: Wire,
	attr: &[Wire; 4],
	rules: Rules,
) -> [Wire; 4] {
	assert!((1..=BUNDLE_LEAVES_MAX).contains(&leaves.len()));
	let count = Count::with_rules(b, n, leaves.len(), rules);
	let mode = b.add_constant_64(u64::from(auth_mode));
	let lpis = leaves
		.iter()
		.enumerate()
		.map(|(i, words)| {
			let b = b.subcircuit(format!("leaf[{i}]"));
			// PC-1: the mode is the circuit's own, never the leaf's.
			if rules.pc1 {
				b.assert_eq("PC-1", words[AUTH_MODE_WORD], mode);
			}
			// PC-2 (C0): nf_1 (words 6..10) differs from nf_2 (words 10..14).
			let differs = (0..4)
				.map(|j| b.bxor(words[NF_WORD + j], words[NF_WORD + 4 + j]))
				.reduce(|x, y| b.bor(x, y))
				.expect("four words");
			if rules.pc2 {
				b.assert_non_zero("PC-2", differs);
			}
			leaf_pi_digest(&b, words)
		})
		.collect::<Vec<_>>();
	let content = list_digest(b, id::BUNDLE_LIST, &lpis, &count);
	// BC-2: proofs = 1 + n, as the sum over j of [n = j + 1] * (j + 2); the count is one of them.
	let proofs = count
		.is
		.iter()
		.enumerate()
		.map(|(j, &is)| b.band(is, b.add_constant_64(j as u64 + 2)))
		.reduce(|x, y| b.bxor(x, y))
		.expect("capacity >= 1");
	node_digest(b, b.add_constant_64(0), auth_mode, n, &content, attr, proofs)
}

/// The six cells of a child as a merge circuit takes them; `auth_mode` is the circuit's own.
#[derive(Clone, Copy)]
pub struct ChildCells {
	pub depth: Wire,
	pub count: Wire,
	pub content: [Wire; 4],
	pub attr: [Wire; 4],
	pub proofs: Wire,
}

/// The masks `[depth = d]` for `d` in `0 ..= CHILD_DEPTH_MAX`, with BC-3's bound asserted
/// (`rules.depth_bound`): one of them holds.
pub fn child_depth(b: &CircuitBuilder, depth: Wire, rules: Rules) -> Vec<Wire> {
	let is = (0..=CHILD_DEPTH_MAX).map(|d| mask(b, b.icmp_eq(depth, b.add_constant_64(d)))).collect::<Vec<_>>();
	if rules.depth_bound {
		let any = is.iter().copied().reduce(|x, y| b.bor(x, y)).expect("depth 0");
		b.assert_eq("depth_c <= CHILD_DEPTH_MAX", any, b.add_constant_64(u64::MAX));
	}
	is
}

/// `1 + max depth_c` from `has[d]` ("an occupied child has depth d", `d >= 1`; `has[0]` unused).
pub fn one_plus_max(b: &CircuitBuilder, has: &[Wire]) -> Wire {
	let mut higher = b.add_constant_64(0);
	let mut terms = Vec::new();
	for d in (1..has.len()).rev() {
		let top = b.band(has[d], b.bnot(higher));
		terms.push(b.band(top, b.add_constant_64(d as u64 + 1)));
		higher = b.bor(higher, has[d]);
	}
	terms.push(b.band(b.bnot(higher), b.add_constant_64(1)));
	b.bxor_multi(&terms)
}

/// BC-3 without the proof verifiers, and BC-4: recomputes each child's digest from its cells
/// (returned, for the child's verifier), enforces `depth_c <= CHILD_DEPTH_MAX`, and returns the merge's own
/// digest with depth `1 + max depth_c` over the first `k` children.
pub fn merge_statement(
	b: &CircuitBuilder,
	auth_mode: u8,
	children: &[ChildCells],
	k: Wire,
) -> ([Wire; 4], Vec<[Wire; 4]>) {
	merge_statement_with(b, auth_mode, children, k, Rules::default())
}

/// [`merge_statement`] with a choice of rules (mutation tests only). The merge's own `attr` is
/// the constant [`native::unclaimed_attr`] (0.5.1: four zero record cells; 0.5.0: 32 zero bytes),
/// so this statement proves unclaimed merges only. It is the flat merge of `node::Statement::Merge`,
/// which is not a consensus key (decision D-7 of `yugen-proofs/docs/ab-statement-equivalence.md`):
/// the published merge's key is the top node's (`crate::bvirt`).
pub fn merge_statement_with(
	b: &CircuitBuilder,
	auth_mode: u8,
	children: &[ChildCells],
	k: Wire,
	rules: Rules,
) -> ([Wire; 4], Vec<[Wire; 4]>) {
	let attr = words_of_digest(&native::unclaimed_attr()).map(|w| b.add_constant_64(w.as_u64()));
	merge_statement_attr(b, auth_mode, children, k, rules, &attr)
}

/// [`merge_statement_with`] with the merge's own `attr` cell as wires, opaque here (BC-4): the
/// caller gives `H_node-recs` of the node's record cells (the Top circuit computes it, BC-6).
pub fn merge_statement_attr(
	b: &CircuitBuilder,
	auth_mode: u8,
	children: &[ChildCells],
	k: Wire,
	rules: Rules,
	attr: &[Wire; 4],
) -> ([Wire; 4], Vec<[Wire; 4]>) {
	assert!((1..=BUNDLE_ARITY_MAX).contains(&children.len()));
	let count = Count::with_rules(b, k, children.len(), rules);
	let zero = b.add_constant_64(0);
	let ones = b.add_constant_64(u64::MAX);
	let mut has = vec![zero; CHILD_DEPTH_MAX as usize + 1];
	// BC-4: 1 + the sum of the first k children's proof counts (each below 2^17: no carry).
	let mut proofs = b.add_constant_64(1);
	let digests = children
		.iter()
		.enumerate()
		.map(|(c, cells)| {
			let b = b.subcircuit(format!("child[{c}]"));
			// depth_c is 0 ..= CHILD_DEPTH_MAX: a deeper child has no satisfying assignment here.
			let is = child_depth(&b, cells.depth, rules);
			for d in 1..is.len() {
				has[d] = b.bor(has[d], b.band(is[d], count.occupied[c]));
			}
			if rules.proofs_bound {
				b.assert_eq("proofs_c < 2^17", b.shr(cells.proofs, 17), zero);
			}
			// Internal-node referee condition 2: the count cell is 16 bits (LE16 in the hash).
			if rules.count_bits {
				b.assert_eq("count_c < 2^16", b.shr(cells.count, 16), zero);
			}
			proofs = b.iadd(proofs, b.band(cells.proofs, count.occupied[c])).0;
			node_digest(&b, cells.depth, auth_mode, cells.count, &cells.content, &cells.attr, cells.proofs)
		})
		.collect::<Vec<_>>();
	let _ = ones;
	let depth = one_plus_max(b, &has);
	let depth = if rules.depth_max { depth } else { b.add_constant_64(1) };
	let content = list_digest(b, id::BUNDLE_KIDS, &digests, &count);
	let proofs = if rules.proofs_sum { proofs } else { b.add_constant_64(1) };
	(node_digest(b, depth, auth_mode, k, &content, attr, proofs), digests)
}

/// The main circuit of a stamped sub-bundle: the statement of [`sub_bundle_statement`] on
/// words linked to the slots' statement words, and each slot's deferred claims copied to
/// public words. Public input `[D | claims of slot 0 | claims of slot 1 | ...]`, as
/// before claim batching (`crate::node` batches them).
pub struct SubMain {
	pub circuit: Circuit,
	digest: [Wire; 4],
	n: Wire,
	attr: [Wire; 4],
	/// Per slot: the wires linked to the slot circuit's inout words (statement, then claims).
	linked: Vec<Vec<Wire>>,
	/// Per slot: the public wires of its claims.
	claims: Vec<Vec<Wire>>,
}

impl SubMain {
	/// `n_claim_words`: the slot circuit's inout words after the 44 statement words.
	pub fn build(auth_mode: u8, capacity: usize, n_claim_words: usize) -> Self {
		assert!((1..=BUNDLE_LEAVES_MAX).contains(&capacity));
		let b = CircuitBuilder::new();
		let digest: [Wire; 4] = std::array::from_fn(|_| b.add_inout());
		let claims = (0..capacity)
			.map(|_| (0..n_claim_words).map(|_| b.add_inout()).collect::<Vec<_>>())
			.collect::<Vec<_>>();
		let linked = (0..capacity)
			.map(|_| (0..N_PUBLIC_WORDS + n_claim_words).map(|_| b.add_witness()).collect::<Vec<_>>())
			.collect::<Vec<_>>();
		for (slot, (linked, claims)) in linked.iter().zip(&claims).enumerate() {
			let b = b.subcircuit(format!("claims[{slot}]"));
			for (i, (&private, &public)) in linked[N_PUBLIC_WORDS..].iter().zip(claims).enumerate() {
				b.assert_eq(format!("{i}"), private, public);
			}
		}
		let n = b.add_witness();
		let attr: [Wire; 4] = std::array::from_fn(|_| b.add_witness());
		let leaves = linked.iter().map(|words| words[..N_PUBLIC_WORDS].to_vec()).collect::<Vec<_>>();
		let computed = sub_bundle_statement(&b, auth_mode, &leaves, n, &attr);
		for (i, (&public, computed)) in digest.iter().zip(computed).enumerate() {
			b.assert_eq(format!("bstmt[{i}]"), public, computed);
		}
		Self { circuit: b.build(), digest, n, attr, linked, claims }
	}

	pub fn links(&self) -> Vec<crate::stamp::Link> {
		self.linked
			.iter()
			.enumerate()
			.flat_map(|(slot, wires)| {
				wires.iter().enumerate().map(move |(j, &wire)| crate::stamp::Link {
					main_private: self.circuit.witness_index(wire).index(),
					slot,
					slot_inout: j as u32,
				})
			})
			.collect()
	}
}

/// A sub-bundle circuit made of one compiled slot circuit (the verifier of a leaf proof, public
/// input `[44 statement words | claims]`) stamped `capacity` times under [`SubMain`]
/// (`src/stamp.rs`). The statement, the public input and the proof system are those of
/// the fused sub-bundle circuit this replaced; the builder never holds more than one slot.
pub struct StampedSub {
	pub main: SubMain,
	pub layout: crate::stamp::Layout,
	pub whole: binius_core::constraint_system::ConstraintSystem,
}

impl StampedSub {
	pub fn build(slot: &binius_core::constraint_system::ConstraintSystem, auth_mode: u8, capacity: usize) -> Self {
		assert!(slot.n_inout > N_PUBLIC_WORDS);
		let main = SubMain::build(auth_mode, capacity, slot.n_inout - N_PUBLIC_WORDS);
		let layout = crate::stamp::Layout::new(main.circuit.constraint_system(), slot, capacity, &main.links());
		let whole = layout.system(main.circuit.constraint_system(), slot, true);
		Self { main, layout, whole }
	}

	/// The witness for the first `n` slots' leaves; `slots` holds one `(inout, private)` pair of
	/// slot-circuit words per slot. [`Error::Unsatisfied`] when main does not hold.
	pub fn witness(&self, slots: &[(&[Word], &[Word])], n: usize, attr: &[u8; 32]) -> Result<ValueVec, Error> {
		let main = &self.main;
		assert_eq!(slots.len(), main.linked.len(), "one leaf per slot");
		let mut filler = main.circuit.new_witness_filler();
		filler[main.n] = Word::from_u64(n as u64);
		for (&wire, word) in main.attr.iter().zip(words_of_digest(attr)) {
			filler[wire] = word;
		}
		let mut lpis = Vec::new();
		for (slot, (inout, _)) in slots.iter().enumerate() {
			for (&wire, &word) in main.linked[slot].iter().zip(inout.iter()) {
				filler[wire] = word;
			}
			for (&wire, &word) in main.claims[slot].iter().zip(&inout[N_PUBLIC_WORDS..]) {
				filler[wire] = word;
			}
			if slot < n {
				// The 345 bytes of `pi` from the 44 words: word 37 is one byte.
				let mut pi = Vec::with_capacity(PI_BYTES);
				for (i, word) in inout[..N_PUBLIC_WORDS].iter().enumerate() {
					let bytes = word.as_u64().to_le_bytes();
					pi.extend_from_slice(if i == AUTH_MODE_WORD { &bytes[..1] } else { &bytes[..] });
				}
				lpis.push(native::leaf_pi(&pi.try_into().expect("345 bytes")));
			}
		}
		let auth_mode = slots[0].0[AUTH_MODE_WORD].as_u64() as u8;
		let digest = native::sub_bundle_digest_of_lpis(auth_mode, &lpis, attr);
		for (&wire, word) in main.digest.iter().zip(words_of_digest(&digest)) {
			filler[wire] = word;
		}
		main.circuit.populate_wire_witness(&mut filler).map_err(Error::Unsatisfied)?;
		Ok(self.layout.values(&self.whole, &filler.into_value_vec(), slots))
	}
}
