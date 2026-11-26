//! Native definitions of the 0.4 statement (yugen-spec 0.4.5, sections 3.1, 5, 6 and 11.3),
//! written from the specification text: the binding set at 48 bytes (SPEC-133) and the framed
//! tree node of T1 (SPEC-134). Nothing here is read from `yugen-ref`.

use crate::native::{TREE_DEPTH, id, shake256};

pub type H48 = [u8; 48];
pub type H32 = [u8; 32];

pub fn framed_n<const K: usize>(idb: u8, body: &[u8]) -> [u8; K] {
	let mut input = vec![0x59, 0x67, 0x00, idb];
	input.extend_from_slice(body);
	let mut out = [0u8; K];
	shake256(&input, &mut out);
	out
}

pub fn framed32(idb: u8, body: &[u8]) -> H32 {
	framed_n::<32>(idb, body)
}

pub fn framed48(idb: u8, body: &[u8]) -> H48 {
	framed_n::<48>(idb, body)
}

/// T1 node: `SHAKE256(59 67 00 21 || l || 0^11 || c0 || c1 || 0^24 || c2 || c3)[0..48]`.
pub fn node(level: u8, c: &[H48; 4]) -> H48 {
	let mut body = vec![level];
	body.extend_from_slice(&[0u8; 11]);
	body.extend_from_slice(&c[0]);
	body.extend_from_slice(&c[1]);
	body.extend_from_slice(&[0u8; 24]);
	body.extend_from_slice(&c[2]);
	body.extend_from_slice(&c[3]);
	assert_eq!(body.len(), 228);
	framed48(id::NODE, &body)
}

pub fn cm(v: u64, auth: &H32, nkc: &H48, rho: &H48, rcm: &H32) -> H48 {
	let mut body = Vec::with_capacity(172);
	body.extend_from_slice(&0u32.to_le_bytes()); // ASSET_YEC
	body.extend_from_slice(&v.to_le_bytes());
	body.extend_from_slice(auth);
	body.extend_from_slice(nkc);
	body.extend_from_slice(rho);
	body.extend_from_slice(rcm);
	framed48(id::CM, &body)
}

pub fn tree_children(leaf: &H48, pos: u64, path: &[[H48; 3]; TREE_DEPTH]) -> ([[H48; 4]; TREE_DEPTH], H48) {
	let mut cur = *leaf;
	let mut all = [[[0u8; 48]; 4]; TREE_DEPTH];
	for l in 1..=TREE_DEPTH {
		let g = ((pos >> (2 * (l - 1))) & 3) as usize;
		let mut ch = [[0u8; 48]; 4];
		let mut s = 0;
		for (k, slot) in ch.iter_mut().enumerate() {
			if k == g {
				*slot = cur;
			} else {
				*slot = path[l - 1][s];
				s += 1;
			}
		}
		cur = node(l as u8, &ch);
		all[l - 1] = ch;
	}
	(all, cur)
}

/// T1b (SPEC-134): binary, depth 40, `node-b` 0x2c.
pub const TREE_DEPTH_B: usize = 40;
pub const NODE_B: u8 = 0x2c;

/// T1b node: `SHAKE256(59 67 00 2c || l || 0^11 || a || b)[0..48]` (108-byte body, one block).
pub fn node_b(level: u8, a: &H48, b: &H48) -> H48 {
	let mut body = vec![level];
	body.extend_from_slice(&[0u8; 11]);
	body.extend_from_slice(a);
	body.extend_from_slice(b);
	framed48(NODE_B, &body)
}

/// The T1b children `(left, right)` of every level of a path, and the root.
pub fn tree_children_b(leaf: &H48, pos: u64, path: &[H48]) -> (Vec<[H48; 2]>, H48) {
	assert_eq!(path.len(), TREE_DEPTH_B);
	let mut cur = *leaf;
	let mut all = Vec::with_capacity(TREE_DEPTH_B);
	for l in 1..=TREE_DEPTH_B {
		let ch = if (pos >> (l - 1)) & 1 == 0 { [cur, path[l - 1]] } else { [path[l - 1], cur] };
		cur = node_b(l as u8, &ch[0], &ch[1]);
		all.push(ch);
	}
	(all, cur)
}

/// Mode 1 at 0.4 (sections 11.3 C10, C11 and 13.1.4 of 0.4.9): the range leaf is 48 bytes,
/// `H_reg-leaf(lo || hi)[0..48]`, and the registry node is the framed call
/// `SHAKE256(59 67 00 74 || l || 0^11 || a || b)[0..48]` (the T1b layout under id `reg-node`).
/// `H_rk` and `H_exit-tag` stay 32 bytes.
pub mod m1 {
	use super::{H32, H48, framed32, framed48};
	use crate::native1::{REG_DEPTH, id};

	pub fn rkh(rk: &H32) -> H32 {
		framed32(id::RK, rk)
	}

	pub fn exit_tag(nkc: &H48, rk: &H32) -> H32 {
		framed32(id::EXIT_TAG, &[&nkc[..], rk].concat())
	}

	pub fn reg_leaf(lo: &H32, hi: &H32) -> H48 {
		framed48(id::REG_LEAF, &[*lo, *hi].concat())
	}

	pub fn reg_node(level: u8, a: &H48, b: &H48) -> H48 {
		let mut body = vec![level];
		body.extend_from_slice(&[0u8; 11]);
		body.extend_from_slice(a);
		body.extend_from_slice(b);
		framed48(id::REG_NODE, &body)
	}

	pub fn reg_root(leaf: &H48, rpos: u64, rpath: &[H48]) -> H48 {
		assert_eq!(rpath.len(), REG_DEPTH);
		let mut cur = *leaf;
		for l in 1..=REG_DEPTH {
			cur = if (rpos >> (l - 1)) & 1 == 0 { reg_node(l as u8, &cur, &rpath[l - 1]) } else { reg_node(l as u8, &rpath[l - 1], &cur) };
		}
		cur
	}
}
