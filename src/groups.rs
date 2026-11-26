//! Query groups (parameters section 14): a verifier slot as a *residue* and `q` copies of one
//! *group* circuit.
//!
//! A circuit that verifies a proof spends most of its rows on the FRI query phase, the same
//! work once a query. Recorded with query groups (`binius_recursion::QueryGroups`, VENDOR.md
//! change 41), the verifier is two circuits: the residue (transcript, sumchecks, the cap
//! layers folded to their roots, the terminal codeword) and a group that verifies
//! `unit` queries (two unless the recording names another count) on words the residue holds: its own index words, and the *shared*
//! words every group reads (cap layers, fold challenges, the terminal codeword's first coset).
//! The slot is the residue with the group stamped `q` times (`stamp::Layout::with_shared`): an
//! ordinary constraint system, satisfied exactly when the residue and every group are on the
//! same words, so the pinned prover and verifier run on it unchanged. What changes is what a
//! reader of the wiring polynomial has to read: one group and the residue
//! ([`GroupedSlot::pieces`]) in place of every query's rows.
//!
//! Provenance: Original (the Ycash developers, 2026; parameters sections 7.4 and 14). The
//! design relates to the stamping of `src/stamp.rs` (one level up) and to the uniform-circuit
//! idea of data-parallel provers; no source in the reference directory describes it and none
//! was used.

use binius_core::{
	constraint_system::{ConstraintSystem, ValueSegment, ValueVec},
	word::Word,
};
use binius_frontend::{Circuit, WitnessFiller};
use binius_recursion::{Error, GroupFill, QueryGroups};

use crate::stamp::{Layout, Link, Piece, plain_pieces};

/// Queries a group of a slot verifies (the group unit), by what the slot verifies and under
/// which row. A slot with unit `u` verifies `u * ceil(q / u)` query places; the places past `q`
/// repeat the last query (parameters 16.9).
///
/// * A slot that verifies a zero-knowledge leaf proof: two (the group of three no longer fits
///   its 2^15 block; parameters 15.4).
/// * A slot that verifies a node proof: **five** at every row (lead decision of 2026-11-20 on
///   parameters 16.11 item 1: with groups of two the whole node passes 2^22 AND rows at level 3,
///   16.3; five at 192 queries is 39 groups and 195 places, three repeated), except the
///   candidate row at rate 1/16 (82 queries), which is counted in groups of four (15.5).
///
/// Provenance: Original (the Ycash developers, 2026): a parameter choice by count; no
/// soundness term moves (a repeated place opens the same index again).
pub fn default_unit(row: &crate::params::Row, verifies_leaf: bool) -> usize {
	if verifies_leaf {
		binius_recursion::GROUP_QUERIES
	} else if row.proximity_m != 0 && row.log_inv_rate == 4 {
		4
	} else {
		5
	}
}

/// A slot made of a residue and its query groups.
pub struct GroupedSlot {
	pub groups: QueryGroups,
	/// The residue as main, the group as the slot, `n_groups` copies.
	pub layout: Layout,
	/// The slot's constraint system: its inout words are the residue's.
	pub cs: ConstraintSystem,
	/// The residue's private words that are the groups' own public words, and the words every
	/// group reads: what [`Parts`] keeps to make the layout again.
	pub links: Vec<Link>,
	pub shared: Vec<u32>,
}

/// What a reader of a grouped slot's wiring needs, without the recording: the two constraint
/// systems and where the groups' public words sit among the residue's private words. A host
/// keeps these beside the slot's system; [`Parts::pieces`] is [`GroupedSlot::pieces`].
pub struct Parts {
	pub residue: ConstraintSystem,
	pub group: ConstraintSystem,
	pub n_groups: usize,
	pub links: Vec<Link>,
	pub shared: Vec<u32>,
}

impl Parts {
	pub fn layout(&self) -> Layout {
		Layout::with_shared(&self.residue, &self.group, self.n_groups, &self.links, &self.shared, false)
	}

	/// The slot's terms as pieces: the group's with `n_groups` copies, the residue's.
	pub fn pieces(&self) -> Vec<Piece> {
		self.layout().pieces(&self.residue, plain_pieces(&self.group))
	}

	/// The slot's constraint system (what [`GroupedSlot::cs`] is).
	pub fn system(&self) -> ConstraintSystem {
		self.layout().system(&self.residue, &self.group, true)
	}

	/// The words of the layout: `n_groups`, the number of links, `(residue private word, group,
	/// group public word)` a link, the shared words.
	pub fn layout_words(n_groups: usize, links: &[Link], shared: &[u32]) -> Vec<u64> {
		let mut out = vec![n_groups as u64, links.len() as u64];
		out.extend(links.iter().flat_map(|link| [u64::from(link.main_private), link.slot as u64, u64::from(link.slot_inout)]));
		out.extend(shared.iter().map(|&word| u64::from(word)));
		out
	}

	pub fn from_layout_words(residue: ConstraintSystem, group: ConstraintSystem, words: &[u64]) -> Self {
		let (n_groups, n_links) = (words[0] as usize, words[1] as usize);
		let links = words[2..2 + 3 * n_links].chunks(3).map(|w| Link { main_private: w[0] as u32, slot: w[1] as usize, slot_inout: w[2] as u32 }).collect();
		let shared = words[2 + 3 * n_links..].iter().map(|&word| word as u32).collect();
		Self { residue, group, n_groups, links, shared }
	}
}

impl GroupedSlot {
	/// `residue` is the compiled circuit of the recording `groups` was taken from.
	pub fn new(residue: &Circuit, groups: QueryGroups) -> Self {
		let private = |wire| {
			let index = residue.witness_index(wire);
			assert!(index.segment() == ValueSegment::Private, "a word a group reads is a private word of the residue");
			index.index()
		};
		let group = &groups.recorded.circuit;
		for (i, &wire) in groups.group_inout.iter().enumerate() {
			let index = group.witness_index(wire);
			assert!(index.segment() == ValueSegment::InOut && index.index() as usize == i, "the group's public words are in the order they were made");
		}
		let unit = groups.unit;
		let links = (0..groups.n_groups())
			.flat_map(|g| (0..unit).map(move |j| (g, j)))
			.map(|(g, j)| Link { main_private: private(groups.index_wires[unit * g + j]), slot: g, slot_inout: j as u32 })
			.collect::<Vec<_>>();
		{
			let mut seen = links.iter().map(|link| link.main_private).collect::<Vec<_>>();
			seen.sort_unstable();
			seen.dedup();
			assert_eq!(seen.len(), links.len(), "every index word of the residue is a word of its own");
		}
		let shared = groups.shared_wires.iter().map(|&wire| private(wire)).collect::<Vec<_>>();
		assert_eq!(unit + shared.len(), group.constraint_system().n_inout);
		let layout = Layout::with_shared(residue.constraint_system(), group.constraint_system(), groups.n_groups(), &links, &shared, false);
		let cs = layout.system(residue.constraint_system(), group.constraint_system(), true);
		Self { groups, layout, cs, links, shared }
	}

	/// The slot's value vector from the residue's populated witness and the openings its
	/// replay kept. [`Error::Unsatisfied`] when a group does not hold (a wrong opening).
	pub fn values(&self, residue: WitnessFiller<'_>, fill: &GroupFill) -> Result<ValueVec, Error> {
		let groups = (0..self.groups.n_groups()).map(|g| self.groups.witness(g, &residue, fill)).collect::<Result<Vec<_>, _>>()?;
		let residue = residue.into_value_vec();
		Ok(self.layout.values(&self.cs, &residue, &groups.iter().map(|v| (v.inout(), v.non_public())).collect::<Vec<(&[Word], &[Word])>>()))
	}

	/// The slot's terms as pieces: the group's with `n_groups` copies, the residue's. Give
	/// them to the `pieces` of a node's layout made with `private_first`.
	pub fn pieces(&self, residue: &ConstraintSystem) -> Vec<Piece> {
		self.layout.pieces(residue, plain_pieces(self.groups.recorded.circuit.constraint_system()))
	}
}
