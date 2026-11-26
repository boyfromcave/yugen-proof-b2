//! Native definitions that only the mode-1 (recovery-key) statement uses, written from the
//! specification text (yugen-spec 0.3.2: sections 3.2, 11.3 C10 and C11, 13.1.4). Nothing here
//! is read from `yugen-ref`.

use sha3::{Sha3_256, digest::Digest};

use crate::native::{H32, framed};

/// Depth of the exit-registry tree (section 13.1.4, SPEC-63).
pub const REG_DEPTH: usize = 40;

/// Registry identifiers of section 3.2 used by mode 1 only.
pub mod id {
	pub const RK: u8 = 0x11;
	pub const EXIT_TAG: u8 = 0x72;
	pub const REG_LEAF: u8 = 0x73;
	pub const REG_NODE: u8 = 0x74;
	pub const REG_EMPTY: u8 = 0x75;
}

/// `rkh = H_rk(rk)` (C10).
pub fn rkh(rk: &H32) -> H32 {
	framed(id::RK, rk)
}

/// `t = H_exit-tag(nkc || rk)` (C11).
pub fn exit_tag(nkc: &H32, rk: &H32) -> H32 {
	framed(id::EXIT_TAG, &[*nkc, *rk].concat())
}

/// `H_reg-leaf(lo || hi)`: the range leaf.
pub fn reg_leaf(lo: &H32, hi: &H32) -> H32 {
	framed(id::REG_LEAF, &[*lo, *hi].concat())
}

/// `rnode(l, a, b) = SHA3-256(a || b || Yg 00 74 || l)`.
pub fn reg_node(level: u8, a: &H32, b: &H32) -> H32 {
	let mut h = Sha3_256::new();
	Digest::update(&mut h, a);
	Digest::update(&mut h, b);
	Digest::update(&mut h, [0x59, 0x67, 0x00, id::REG_NODE, level]);
	h.finalize().into()
}

/// `RegRoot(leaf, rpos, rpath)`: bit `l - 1` of `rpos` puts the node below on the right.
pub fn reg_root(leaf: &H32, rpos: u64, rpath: &[H32; REG_DEPTH]) -> H32 {
	let mut cur = *leaf;
	for l in 1..=REG_DEPTH {
		cur = if (rpos >> (l - 1)) & 1 == 0 {
			reg_node(l as u8, &cur, &rpath[l - 1])
		} else {
			reg_node(l as u8, &rpath[l - 1], &cur)
		};
	}
	cur
}

/// `x < y` as 256-bit big-endian integers.
pub fn lt_be(x: &H32, y: &H32) -> bool {
	x < y
}

/// The empty subtree roots `RE_0 ..= RE_40` of section 13.1.4.
pub fn reg_empty() -> [H32; REG_DEPTH + 1] {
	let mut e = [[0u8; 32]; REG_DEPTH + 1];
	e[0] = framed(id::REG_EMPTY, &[]);
	for l in 1..=REG_DEPTH {
		e[l] = reg_node(l as u8, &e[l - 1], &e[l - 1]);
	}
	e
}
