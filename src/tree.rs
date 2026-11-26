//! The tree field of a bundle (specification 0.5.1 §15.2, SPEC-207, SPEC-213): the payee table,
//! then the nodes, each record a 2-byte index into the table.
//!
//! ```text
//! tree    = payees || node
//! payees  = LE16(P) || P x (script_len(1) || script)        0 <= P <= RECORD_RUN_MAX
//! record  = LE16(i)                                         0 unclaimed, else payee i
//! node    = 0x00 || count(1) || records                     a sub-bundle
//!         | 0x01 || k(1) || records || node_1 .. node_k     a merge of k >= 2
//!         | 0x01 || 0x01 || node_1                          a merge of one: no records
//! ```
//!
//! A node of 1 or 2 inputs has the records `A`, `I1`, `T`; one of 3 or 4 has `A`, `I1`, `I2`,
//! `T`. The decoder resolves every index to its script, so everything after it (the record
//! cells, `attr`, every digest) is computed from script bytes; no circuit reads the table.
//!
//! Provenance: Published (the specification's §15.2; the order of the checks is the reference
//! crate's, `yugen-spec/yugen-ref/src/bundle.rs` `read_payees`, `read_record`, `Node::decode`,
//! `check_tree` at tag `spec-0.5.1`). This decoder holds the tree field only: the rest of a
//! bundle's encoding (anchors, transfers, proof hashes) is the node crate's
//! (`yugen-proofs/docs/ab-statement-equivalence.md` D-11).

use crate::{
	bundle::{
		BUNDLE_ARITY_MAX, BUNDLE_DEPTH_MAX, BUNDLE_LEAVES_MAX, id,
		native::{hvar, node, node_attr, node_cells, record_slots, script_template_ok},
	},
	native::H32,
};

/// The most entries of a payee table and of a block's record run (§13.3.1, SPEC-211).
pub const RECORD_RUN_MAX: usize = 5_460;
pub const BUNDLE_TRANSFERS_MAX: usize = 16_384;
pub const MAX_TREE_PROOFS: u32 = 20_000;

/// A node with its record list as scripts (empty = unclaimed), in slot order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tree {
	Sub { count: usize, recs: Vec<Vec<u8>> },
	/// `recs` is empty for a merge of one.
	Merge { kids: Vec<Tree>, recs: Vec<Vec<u8>> },
}

/// The refusals of the tree field, named as the specification's vectors name them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TreeError {
	Truncated,
	TrailingBytes,
	TreeKind,
	Count,
	Arity,
	Depth,
	Transfers,
	Proofs,
	HostScript,
	PayeeCount,
	PayeeDuplicate,
	PayeeIndex,
	PayeeOrder,
}

struct Reader<'a> {
	bytes: &'a [u8],
	at: usize,
}

impl<'a> Reader<'a> {
	fn take(&mut self, n: usize) -> Result<&'a [u8], TreeError> {
		let end = self.at.checked_add(n).filter(|&end| end <= self.bytes.len()).ok_or(TreeError::Truncated)?;
		let out = &self.bytes[self.at..end];
		self.at = end;
		Ok(out)
	}

	fn u8(&mut self) -> Result<u8, TreeError> {
		Ok(self.take(1)?[0])
	}

	fn le16(&mut self) -> Result<usize, TreeError> {
		let b = self.take(2)?;
		Ok(usize::from(u16::from_le_bytes([b[0], b[1]])))
	}
}

fn payees(r: &mut Reader<'_>) -> Result<Vec<Vec<u8>>, TreeError> {
	let n = r.le16()?;
	if n > RECORD_RUN_MAX {
		return Err(TreeError::PayeeCount);
	}
	let mut table: Vec<Vec<u8>> = Vec::with_capacity(n);
	for _ in 0..n {
		let len = usize::from(r.u8()?);
		if !matches!(len, 23 | 25 | 35) {
			return Err(TreeError::HostScript);
		}
		let script = r.take(len)?.to_vec();
		if !script_template_ok(&script) {
			return Err(TreeError::HostScript);
		}
		if table.contains(&script) {
			return Err(TreeError::PayeeDuplicate);
		}
		table.push(script);
	}
	Ok(table)
}

/// One record: an index of at most `seen + 1` (first-use order).
fn record(r: &mut Reader<'_>, table: &[Vec<u8>], seen: &mut usize) -> Result<Vec<u8>, TreeError> {
	let i = r.le16()?;
	if i == 0 {
		return Ok(Vec::new());
	}
	if i > table.len() {
		return Err(TreeError::PayeeIndex);
	}
	if i > *seen + 1 {
		return Err(TreeError::PayeeOrder);
	}
	*seen = (*seen).max(i);
	Ok(table[i - 1].clone())
}

/// `budget`: the merge levels still allowed at and below this node.
fn node_of(r: &mut Reader<'_>, budget: u8, table: &[Vec<u8>], seen: &mut usize) -> Result<Tree, TreeError> {
	match r.u8()? {
		0x00 => {
			let count = usize::from(r.u8()?);
			if count == 0 || count > BUNDLE_LEAVES_MAX {
				return Err(TreeError::Count);
			}
			let recs = (0..record_slots(count)).map(|_| record(r, table, seen)).collect::<Result<_, _>>()?;
			Ok(Tree::Sub { count, recs })
		}
		0x01 => {
			if budget == 0 {
				return Err(TreeError::Depth);
			}
			let k = usize::from(r.u8()?);
			if k == 0 || k > BUNDLE_ARITY_MAX {
				return Err(TreeError::Arity);
			}
			let n_recs = if k >= 2 { record_slots(k) } else { 0 };
			let recs = (0..n_recs).map(|_| record(r, table, seen)).collect::<Result<_, _>>()?;
			let kids = (0..k).map(|_| node_of(r, budget - 1, table, seen)).collect::<Result<_, _>>()?;
			Ok(Tree::Merge { kids, recs })
		}
		_ => Err(TreeError::TreeKind),
	}
}

/// Decodes the tree field at the start of `bytes` with every check of §15.2 (shape, payee table,
/// transfer total, proof count). Returns the tree and the number of bytes it occupies; what
/// follows (a bundle's transfers) is the caller's.
pub fn decode_tree_prefix(bytes: &[u8]) -> Result<(Tree, usize), TreeError> {
	let mut r = Reader { bytes, at: 0 };
	let table = payees(&mut r)?;
	let mut seen = 0;
	let tree = node_of(&mut r, BUNDLE_DEPTH_MAX, &table, &mut seen)?;
	if seen != table.len() {
		return Err(TreeError::PayeeOrder);
	}
	if tree.transfers() > BUNDLE_TRANSFERS_MAX {
		return Err(TreeError::Transfers);
	}
	if tree.proofs() > MAX_TREE_PROOFS {
		return Err(TreeError::Proofs);
	}
	Ok((tree, r.at))
}

/// The tree field alone: [`decode_tree_prefix`] with nothing after it.
pub fn decode_tree(bytes: &[u8]) -> Result<Tree, TreeError> {
	let (tree, used) = decode_tree_prefix(bytes)?;
	if used != bytes.len() {
		return Err(TreeError::TrailingBytes);
	}
	Ok(tree)
}

impl Tree {
	pub fn depth(&self) -> u8 {
		match self {
			Tree::Sub { .. } => 0,
			Tree::Merge { kids, .. } => 1 + kids.iter().map(Tree::depth).max().unwrap_or(0),
		}
	}

	/// The number of leaves (a sub-bundle) or children (a merge).
	pub fn inputs(&self) -> usize {
		match self {
			Tree::Sub { count, .. } => *count,
			Tree::Merge { kids, .. } => kids.len(),
		}
	}

	pub fn transfers(&self) -> usize {
		match self {
			Tree::Sub { count, .. } => *count,
			Tree::Merge { kids, .. } => kids.iter().map(Tree::transfers).sum(),
		}
	}

	/// The proof-count cell: a sub-bundle's leaves and itself, a merge's children's and itself.
	pub fn proofs(&self) -> u32 {
		match self {
			Tree::Sub { count, .. } => 1 + *count as u32,
			Tree::Merge { kids, .. } => 1 + kids.iter().map(Tree::proofs).sum::<u32>(),
		}
	}

	pub fn recs(&self) -> &[Vec<u8>] {
		match self {
			Tree::Sub { recs, .. } | Tree::Merge { recs, .. } => recs,
		}
	}

	/// The four record cells in slot order `A`, `I1`, `I2`, `T` (zero for an absent slot).
	pub fn cells(&self) -> [H32; 4] {
		node_cells(self.recs())
	}

	pub fn attr(&self) -> H32 {
		node_attr(&self.cells())
	}

	/// The node's digest over the leaf digests it covers (`lpis` starts at its first leaf), and
	/// the number of leaves consumed.
	pub fn digest(&self, auth_mode: u8, lpis: &[H32]) -> (H32, usize) {
		match self {
			Tree::Sub { count, .. } => {
				let content = hvar(id::BUNDLE_LIST, &lpis[..*count].concat());
				(node(0, auth_mode, *count as u16, &content, &self.attr(), self.proofs()), *count)
			}
			Tree::Merge { kids, .. } => {
				let (mut at, mut digests) = (0, Vec::new());
				for kid in kids {
					let (d, n) = kid.digest(auth_mode, &lpis[at..]);
					digests.extend_from_slice(&d);
					at += n;
				}
				let content = hvar(id::BUNDLE_KIDS, &digests);
				(node(self.depth(), auth_mode, kids.len() as u16, &content, &self.attr(), self.proofs()), at)
			}
		}
	}
}
