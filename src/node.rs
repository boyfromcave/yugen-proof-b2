//! The main circuit of a bundle node: the statement of specification 0.3.2 section 15.3 and the
//! batching of the claims its slots defer (parameters tasks C-1, C-2), over one compiled slot
//! circuit stamped `capacity` times (`src/stamp.rs`).
//!
//! **Levels.** Level 0 is the sub-bundle: its slots verify zero-knowledge leaf proofs. Level
//! `d` (1, 2, 3) is a merge whose slots verify level `d - 1` proofs. One circuit, and so one
//! verifying key, per level and mode; the key of the level below is a constant of the slot
//! circuit.
//!
//! **Public input of every level:** `[D | one claim per shape below]`: the four words of the
//! node digest, then the batched claims in a fixed order. Level 0 carries four (the leaf
//! circuit's wiring and the three segments of the leaf's wrapper), each level above one more
//! (the wiring of the level below). The number does not depend on how many leaves or children
//! the node or anything under it has.
//!
//! **Children of differing depth.** A level-`d` slot verifies a level-`d - 1` proof and nothing
//! else. A child whose own tree is shallower is first *lifted*: a level circuit run in lift mode
//! proves the same digest `D` one level up (its public digest is the digest of the child in slot
//! 0, recomputed from the child's five cells, unchanged). The depth a merge states is taken from
//! its children's depth cells (BC-3), never from the level a proof was made at, so a lifted
//! node keeps its depth cell and the tree's digests are those of section 15.3.

use std::rc::Rc;

use binius_core::{constraint_system::ValueVec, word::Word};
use binius_field::Field;
use binius_frontend::Wire;
use binius_hash::StdHashSuite;
use binius_ip::channel::IPVerifierChannel;
use binius_recursion::{Binius64BuilderChannel, Error, Recorded, Shared, SymbolicElem, WitnessFillerChannel, build_shared};
use binius_transcript::VerifierTranscript;
use binius_verifier::config::{B128, StdChallenger};

use crate::{
	batch::{self, Claim, Family, powers},
	bundle::{self, ChildCells, N_PUBLIC_WORDS, Rules, native, words_of_digest},
	stamp::Link,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GroupKind {
	/// A Binius64 wiring claim: one bit vector.
	Wiring,
	/// A wrapper segment claim: three bit matrices weighted `[1, mu, mu^2]`.
	Wrapper,
}

/// One shape of deferred claim. Carried form, in field elements: `point | value` for a wiring
/// claim, `point | mu | value` for a wrapper claim.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GroupSpec {
	pub kind: GroupKind,
	pub n_vars: usize,
}

impl GroupSpec {
	pub const fn n_sets(&self) -> usize {
		match self.kind {
			GroupKind::Wiring => 1,
			GroupKind::Wrapper => 3,
		}
	}

	pub fn n_elems(&self) -> usize {
		self.n_vars + self.n_sets().min(2)
	}

	pub fn decode<E: Clone + std::ops::Mul<Output = E> + From<B128>>(&self, elems: &[E]) -> Claim<E> {
		assert_eq!(elems.len(), self.n_elems());
		let point = elems[..self.n_vars].to_vec();
		let value = elems[self.n_elems() - 1].clone();
		let weights = match self.kind {
			GroupKind::Wiring => vec![E::from(B128::ONE)],
			GroupKind::Wrapper => powers(&elems[self.n_vars], 3),
		};
		Claim { point, weights, value }
	}

	pub fn encode<E: Clone>(&self, claim: &Claim<E>) -> Vec<E> {
		let mut elems = claim.point.clone();
		if self.kind == GroupKind::Wrapper {
			elems.push(claim.weights[1].clone());
		}
		elems.push(claim.value.clone());
		elems
	}
}

/// Where the four claims of a recorded zero-knowledge leaf verification sit among its public
/// elements: `inner inputs | inner value | r_x | lambda | per segment: point, value`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LeafLayout {
	pub n_inner_vars: usize,
	pub n_r_x: usize,
	pub n_point: [usize; 3],
}

/// What a slot circuit verifies, and so how its public input is laid out.
#[derive(Clone, Debug)]
pub enum SlotKind {
	/// `[44 statement words | the leaf's claims]`.
	Leaf(LeafLayout),
	/// `[D | carried claims | the child proof's wiring claim]`.
	Node { carried: Vec<GroupSpec>, own: GroupSpec },
	/// The slot of the one merge shape (parameters section 17): it verifies a proof of either
	/// kind of node in the uniform public layout.
	/// `[the child's public words (Uniform) | the child proof's wiring claim | f]`, `f` the
	/// child's kind: 0 a level-0 node, 1 a merge.
	Uniform(Uniform),
}

/// The one public layout of every node, level 0 and merge alike (parameters section 17.1):
///
/// ```text
/// [ D (4 words) | K0 (4) | KM (4) | f0 | fM | four leaf claims | level-0 wiring claim | merge wiring claim ]
/// ```
///
/// `K0` and `KM` are the verifying-key digests of the level-0 circuit and of the merge
/// circuit, as words of the public input: a slot binds the proof it verifies to the statement
/// identifier that carries `K0` (a level-0 child) or `KM` (a merge child) of that proof's own
/// public input, a merge asserts that its children state its own `K0` (every child) and `KM`
/// (merge children), and the final verifier compares the root's two with the real keys. They
/// are words and not constants because the merge key is a function of the merge circuit, and
/// the level-0 key of the constant table it shares with the merge circuit (`stamp::Pad`). A
/// level-0 node states `KM` as zeros. `f0` and
/// `fM` say whether the two wiring places hold a claim (a place with flag 0 asserts nothing
/// and its words are free). The two wiring shapes have the same variables (`n_wiring`): the
/// level-0 system and the merge system are padded to the same sizes (`stamp::Pad`).
///
/// Provenance: Original (the Ycash developers, 2026; design of parameters 16.5, built in 17).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Uniform {
	pub leaf: LeafLayout,
	pub n_wiring: usize,
}

/// Words before the claims in the uniform layout: `D` (or `E`), `K0`, `KM`, `KI`, `KI0`, `fW`
/// (parameters 21.1, 22, 23 and 24.1: the internal kinds' keys and the one carried flag of the
/// folded wiring place).
pub const UNIFORM_HEAD: usize = 21;
/// Places of `K0`, `KM`, `KI`, `KI0` and `fW` among a node's public words.
pub const UNIFORM_K0: usize = 4;
pub const UNIFORM_KM: usize = 8;
pub const UNIFORM_KI: usize = 12;
pub const UNIFORM_KI0: usize = 16;
/// `fW`: the folded wiring place holds a claim (parameters 24.1). The kind rules fix it: 1 at a
/// node with uniform slots (top-0, top, internal, a merge), 0 at a node with leaf slots
/// (internal-0, the level-0 node).
pub const UNIFORM_FW: usize = 20;
/// Wiring places among a node's claims: one, the stacked polynomial `W*` of the four node
/// circuits' wiring (option (c), `src/fold.rs`).
pub const N_WIRING_PLACES: usize = 1;

/// A node's head and claims as read by [`Uniform::read`].
#[derive(Clone, Debug)]
pub struct Read {
	pub k0: [Word; 4],
	pub km: [Word; 4],
	pub ki: [Word; 4],
	pub ki0: [Word; 4],
	pub fw: bool,
	pub claims: Vec<Claim<B128>>,
}

impl Uniform {
	/// The shape of one node circuit's own wiring claim (`n_wiring` variables).
	pub fn wiring(&self) -> GroupSpec {
		GroupSpec { kind: GroupKind::Wiring, n_vars: self.n_wiring }
	}

	/// The shape of the folded place: `W*` over `n_wiring + 2` variables (parameters 24.1).
	pub fn folded(&self) -> GroupSpec {
		GroupSpec { kind: GroupKind::Wiring, n_vars: self.n_wiring + crate::fold::SEL }
	}

	/// The five shapes a node carries: the leaf's four and the folded wiring place.
	pub fn groups(&self) -> Vec<GroupSpec> {
		let mut groups = SlotKind::Leaf(self.leaf).groups();
		groups.push(self.folded());
		groups
	}

	pub fn n_claim_elems(&self) -> usize {
		self.groups().iter().map(GroupSpec::n_elems).sum()
	}

	/// Public words of a node.
	pub fn n_public(&self) -> usize {
		UNIFORM_HEAD + EW * self.n_claim_elems()
	}

	/// Public words of the merge slot: the child's, the child proof's wiring claim, `f`.
	pub fn n_slot_inout(&self) -> usize {
		self.n_public() + EW * self.wiring().n_elems() + 1
	}

	/// A node's public words read: `(K0, KM, KI, KI0, fW, the five claims)`. The claims of places
	/// whose flag is 0 are returned as they stand; they assert nothing. A flag word other than
	/// 0 or 1 is refused (guest-equivalence review G-2): the circuit uses the word as a field
	/// weight, so a native reader must not read it as "not 1".
	pub fn read(&self, inout: &[Word]) -> Result<Read, &'static str> {
		if inout.len() != self.n_public() {
			return Err("the count of public words");
		}
		let flag = |w: Word| match w.as_u64() {
			0 => Ok(false),
			1 => Ok(true),
			_ => Err("a flag word outside 0 and 1"),
		};
		let fw = flag(inout[UNIFORM_FW])?;
		let mut rest = &inout[UNIFORM_HEAD..];
		let claims = self
			.groups()
			.iter()
			.map(|group| {
				let (head, tail) = rest.split_at(EW * group.n_elems());
				rest = tail;
				group.decode(&head.chunks(EW).map(elem_of_words).collect::<Vec<_>>())
			})
			.collect();
		let key = |at: usize| std::array::from_fn(|i| inout[at + i]);
		Ok(Read { k0: key(UNIFORM_K0), km: key(UNIFORM_KM), ki: key(UNIFORM_KI), ki0: key(UNIFORM_KI0), fw, claims })
	}
}

/// A claim under a flag: weights `flag * u`, value `flag * v`. With flag 0 it is the claim
/// `0 = 0` at its point, whatever the value stated.
fn flagged<E: Clone + std::ops::Mul<Output = E>>(claim: &Claim<E>, flag: &E) -> Claim<E> {
	Claim {
		point: claim.point.clone(),
		weights: claim.weights.iter().map(|u| flag.clone() * u.clone()).collect(),
		value: flag.clone() * claim.value.clone(),
	}
}

impl SlotKind {
	pub fn n_statement_words(&self) -> usize {
		match self {
			Self::Leaf(_) => N_PUBLIC_WORDS,
			Self::Node { .. } => 4,
			Self::Uniform(_) => UNIFORM_HEAD,
		}
	}

	/// The shapes this slot's claims have, in the order the node carries them.
	pub fn groups(&self) -> Vec<GroupSpec> {
		match self {
			Self::Leaf(leaf) => {
				let mut groups = vec![GroupSpec { kind: GroupKind::Wiring, n_vars: leaf.n_inner_vars }];
				groups.extend(leaf.n_point.map(|n| GroupSpec { kind: GroupKind::Wrapper, n_vars: n + leaf.n_r_x }));
				groups
			}
			Self::Node { carried, own } => carried.iter().copied().chain([*own]).collect(),
			Self::Uniform(uniform) => uniform.groups(),
		}
	}

	/// The claim elements of the slot's public input, after its statement words.
	pub fn n_claim_elems(&self) -> usize {
		match self {
			Self::Uniform(uniform) => uniform.n_claim_elems() + uniform.wiring().n_elems(),
			Self::Leaf(leaf) => leaf.n_inner_vars + 1 + leaf.n_r_x + 1 + leaf.n_point.iter().map(|n| n + 1).sum::<usize>(),
			Self::Node { .. } => self.groups().iter().map(GroupSpec::n_elems).sum(),
		}
	}

	pub fn n_inout(&self) -> usize {
		self.n_statement_words() + EW * self.n_claim_elems() + usize::from(matches!(self, Self::Uniform(_)))
	}

	/// The lists of claims the node reduces, one list a group, from each slot's claim
	/// elements and flags (`[fW, f == 0, f == 1, f == 2, f == 3]` as elements; empty for the
	/// kinds without flags).
	///
	/// The uniform kind (parameters 17.1, 24.1): a leaf group takes each slot's carried claim;
	/// the folded wiring group takes each slot's carried `W*` claim under the child's `fW` and
	/// the child proof's own wiring claim lifted to `W*` by its kind (`fold::lift`: the
	/// selector bits made from the indicators). A claim under flag 0 has weight 0 and value 0.
	pub fn group_claims<E: Clone + std::ops::Mul<Output = E> + std::ops::Add<Output = E> + From<B128>>(&self, slots: &[(Vec<E>, Vec<E>)]) -> Vec<Vec<Claim<E>>> {
		let n_groups = self.groups().len();
		let mut lists = vec![Vec::new(); n_groups];
		for (elems, flags) in slots {
			match self {
				Self::Uniform(uniform) => {
					let n = uniform.n_claim_elems();
					let mut rest = &elems[..n];
					let mut carried = Vec::new();
					for group in uniform.groups() {
						let (head, tail) = rest.split_at(group.n_elems());
						rest = tail;
						carried.push(group.decode(head));
					}
					let own = uniform.wiring().decode(&elems[n..]);
					for g in 0..4 {
						lists[g].push(carried[g].clone());
					}
					let indicators: [E; crate::fold::KINDS] = std::array::from_fn(|k| flags[1 + k].clone());
					lists[4].push(flagged(&carried[4], &flags[0]));
					lists[4].push(crate::fold::lift(&own, &indicators));
				}
				_ => {
					for (g, claim) in self.decode(elems).into_iter().enumerate() {
						lists[g].push(claim);
					}
				}
			}
		}
		lists
	}

	/// The slot's claims, one per group, from the elements after its statement words.
	pub fn decode<E: Clone + std::ops::Mul<Output = E> + From<B128>>(&self, elems: &[E]) -> Vec<Claim<E>> {
		assert_eq!(elems.len(), self.n_claim_elems());
		match self {
			Self::Leaf(leaf) => {
				let (inner, rest) = elems.split_at(leaf.n_inner_vars + 1);
				let (r_x, rest) = rest.split_at(leaf.n_r_x);
				let (lambda, mut rest) = rest.split_first().expect("layout");
				let mut claims = vec![Claim {
					point: inner[..leaf.n_inner_vars].to_vec(),
					weights: vec![E::from(B128::ONE)],
					value: inner[leaf.n_inner_vars].clone(),
				}];
				for n in leaf.n_point {
					let (point, tail) = rest.split_at(n);
					claims.push(Claim {
						point: point.iter().chain(r_x).cloned().collect(),
						weights: powers(lambda, 3),
						value: tail[0].clone(),
					});
					rest = &tail[1..];
				}
				claims
			}
			Self::Uniform(_) => panic!("the uniform kind is read by `group_claims`"),
			Self::Node { .. } => {
				let mut rest = elems;
				self.groups()
					.iter()
					.map(|group| {
						let (head, tail) = rest.split_at(group.n_elems());
						rest = tail;
						group.decode(head)
					})
					.collect()
			}
		}
	}
}

/// The level's statement.
#[derive(Clone, Copy, Debug)]
pub enum Statement {
	/// Level 0, BC-1 (without the verifier, which is the slot) and BC-2.
	SubBundle,
	/// Levels 1 to 3, BC-3 and BC-4, and the lift mode.
	Merge,
	/// An internal node of B's virtual tree (parameters 21.1, P1, P4): two published children,
	/// public word block `E`. Uniform slots accepting kinds 0 and 1.
	Internal,
	/// The top node of a published merge (P2 to P4): two internal children, public word block
	/// the published digest `D`. Uniform slots accepting kind 2 only.
	Top,
	/// The internal-0 node of a virtual sub-bundle (parameters 21.1, level 0): two leaf slots,
	/// PC-1 and PC-2, public word block `E0`. Proven under `KI0`.
	Internal0,
	/// The top-0 node of a virtual sub-bundle: two uniform slots accepting kind 3 (internal-0)
	/// only, public word block the published level-0 digest `D`. Proven under `K0`.
	Top0,
}

enum StatementWires {
	Sub { n: Wire, attr: [Wire; 4] },
	Merge { k: Wire, lift: Wire, cells: Vec<ChildCells> },
	/// `c`: the prover's record cell (BC-6 (a), specification 0.5.1).
	Internal { k: Wire, cells: [ChildCells; 2], c: [Wire; 4] },
	/// `recs`: the node's four record cells in slot order `A`, `I1`, `I2`, `T` (BC-6 (b)).
	Top { k: Wire, k_half: [Wire; 2], halves: [[ChildCells; 2]; 2], recs: crate::bvirt::RecCells },
	Internal0 { n: Wire, c: [Wire; 4] },
	Top0 { n: Wire, n_half: [Wire; 2], halves: [[[Wire; 4]; 2]; 2], recs: crate::bvirt::RecCells },
}

/// What a node's prover supplies besides its slots.
pub enum Inputs<'a> {
	/// The first `n` slots hold the sub-bundle's leaves; `attr` is the node's attr cell, opaque
	/// to this circuit (BC-2; `bundle::native::node_attr` of its record cells).
	SubBundle { n: usize, attr: [u8; 32] },
	/// The first `k` slots hold the merge's children, with these cells.
	Merge { k: usize, children: &'a [Cells] },
	/// The node in slot 0 (with these cells) is proven again at this level, digest unchanged.
	Lift { child: Cells },
	/// An internal node over its `k` (1 or 2) children, with these cells (slot 1 repeats slot 0
	/// when `k = 1`), and its prover's record cell `cell` (BC-6 (a): `bundle::native::rec_cell`
	/// of the prover's payout script, or zero).
	Internal { k: usize, children: &'a [Cells], cell: [u8; 32] },
	/// A top node over the published merge's `k` (1 to 4) children, with these cells; slot `h`
	/// holds internal node `h`'s proof (the canonical split, `bvirt::native::split`). `recs`:
	/// the node's four record cells in slot order `A`, `I1`, `I2`, `T`; `recs[1]` and `recs[2]`
	/// must be the cells the Internal proofs in slots 0 and 1 state (BC-6 (b); `recs[2]` zero
	/// when `k <= 2`), or the witness does not hold.
	Top { k: usize, children: &'a [Cells], recs: [[u8; 32]; 4] },
	/// An internal-0 node over its `n` (1 or 2) leaves in the first slots (slot 1 repeats slot
	/// 0 when `n = 1`), and its prover's record cell.
	Internal0 { n: usize, cell: [u8; 32] },
	/// A top-0 node over the sub-bundle's `n` (1 to 4) leaf `pi` digests and its four record
	/// cells (as [`Inputs::Top`]); slot `h` holds internal-0 node `h`'s proof (the canonical
	/// split).
	Top0 { n: usize, lpis: &'a [[u8; 32]], recs: [[u8; 32]; 4] },
}

/// The cells of a child besides the mode.
#[derive(Clone, Copy, Debug)]
pub struct Cells {
	pub depth: u8,
	pub count: u16,
	pub content: [u8; 32],
	pub attr: [u8; 32],
	pub proofs: u32,
}

impl Cells {
	pub fn digest(&self, auth_mode: u8) -> [u8; 32] {
		native::node(self.depth, auth_mode, self.count, &self.content, &self.attr, self.proofs)
	}
}

pub struct NodeMain {
	pub recorded: Recorded,
	pub kind: SlotKind,
	pub auth_mode: u8,
	capacity: usize,
	digest: [Wire; 4],
	/// Per slot: the wires linked to the slot circuit's public words.
	linked: Vec<Vec<Wire>>,
	statement: StatementWires,
	/// The public wires of the batched claims, two per element.
	exports: Vec<Wire>,
	/// The uniform public layout, if the node has it (parameters section 17).
	pub uniform: Option<Uniform>,
	/// Uniform layout: the public wires `K0` (4), `KM` (4), `f0`, `fM`, and (level 0) the wires
	/// of the two wiring places, which a level-0 node states as zeros.
	head: Vec<Wire>,
	zero_places: Vec<Wire>,
	/// Uniform layout: the verifying-key digests of the level-0 circuit and of the merge
	/// circuit, set by the caller before [`Self::witness`] (each is a function of circuits
	/// this main is part of or shares a constant table with).
	pub level0_key: [u8; 32],
	pub merge_key: [u8; 32],
	/// The internal circuit's key digest (`KI`, parameters 21.1).
	pub internal_key: [u8; 32],
	/// The internal-0 circuit's key digest (`KI0`, parameters 23; internal-node referee
	/// condition 4). Stated by every uniform node, as `K0`: it depends on no node circuit.
	pub internal0_key: [u8; 32],
	/// The batching step is the sequential one ([`Self::build_sequential`]; tests and counts).
	sequential: bool,
}

/// The node's batching step: the slots' claim elements (and flags) are bound into the
/// transcript and every group is reduced to one claim, by **parallel-round batching**
/// (`pbatch::run`, protocol P-sh: one verifier message a round for all groups). The whole
/// protocol, and where each of the referee's conditions C-1 to C-8 is enforced, is
/// `src/pbatch.rs`; this function only lists what is bound and what the groups are.
fn batch_parallel<C: IPVerifierChannel<B128>>(
	channel: &mut C,
	kind: &SlotKind,
	slots: &[(Vec<C::Elem>, Vec<C::Elem>)],
	native: impl Fn(&C::Elem) -> B128,
	message: impl FnMut(crate::pbatch::Ask<'_, C::Elem>) -> [B128; 2],
	finals: impl FnMut(usize, &C::Elem, Option<&C::Elem>) -> Vec<B128>,
) -> Result<Vec<Claim<C::Elem>>, binius_ip::channel::Error>
where
	C::Elem: From<B128>,
{
	let bind = slots.iter().flat_map(|(elems, flags)| elems.iter().chain(flags)).map(|elem| (elem.clone(), native(elem))).collect::<Vec<_>>();
	let lists = kind.group_claims(slots);
	let groups = group_inputs(kind, &lists);
	crate::pbatch::run(channel, &bind, &groups, crate::pbatch::Rules::default(), message, finals)
}

fn group_inputs<'a, E>(kind: &SlotKind, lists: &'a [Vec<Claim<E>>]) -> Vec<crate::pbatch::Group<'a, E>> {
	kind.groups()
		.iter()
		.zip(lists)
		.map(|(spec, claims)| crate::pbatch::Group { shape: crate::pbatch::GroupShape { n_vars: spec.n_vars, n_sets: spec.n_sets() }, claims })
		.collect()
}

/// The sequential step the parallel one replaced (one sumcheck a group, one after the other):
/// kept for the differential tests and the counts of `tests/pbatch.rs` (PB-T4, PB-T7); no
/// node is built with it unless [`NodeMain::build_sequential`] is called.
fn batch_all<C: IPVerifierChannel<B128>>(
	channel: &mut C,
	kind: &SlotKind,
	slots: &[(Vec<C::Elem>, Vec<C::Elem>)],
	native: impl Fn(&C::Elem) -> B128,
	mut reduce: impl FnMut(&mut C, usize, &GroupSpec, &[Claim<C::Elem>]) -> Result<Claim<C::Elem>, binius_ip::channel::Error>,
) -> Result<Vec<Claim<C::Elem>>, binius_ip::channel::Error>
where
	C::Elem: From<B128>,
{
	// Every claim element of every slot, then the slot's flags (the uniform kind): all of it is
	// in the transcript before the first challenge is drawn.
	for (elems, flags) in slots {
		for elem in elems.iter().chain(flags) {
			let bound = channel.observe_one(native(elem));
			channel.assert_zero(bound - elem.clone())?;
		}
	}
	let lists = kind.group_claims(slots);
	kind.groups()
		.iter()
		.zip(&lists)
		.enumerate()
		.map(|(g, (group, of_group))| reduce(channel, g, group, of_group))
		.collect()
}

/// Words of one claim element on public wires (`binius_recursion::symbolic::ELEM_WIRES`: two in
/// the pin's field, four in the 256-bit challenge field).
pub const EW: usize = binius_recursion::symbolic::ELEM_WIRES;

fn elem_of_words(words: &[Word]) -> B128 {
	binius_recursion::symbolic::elem_of_words(words)
}

fn words_of_elem(elem: B128) -> [Word; EW] {
	binius_recursion::symbolic::elem_words(elem).map(Word::from_u64)
}

/// The claims a node carries, read off its public words after the digest.
pub fn carried_claims(kind: &SlotKind, inout: &[Word]) -> Vec<Claim<B128>> {
	let mut rest = &inout[4..];
	kind.groups()
		.iter()
		.map(|group| {
			let (head, tail) = rest.split_at(EW * group.n_elems());
			rest = tail;
			group.decode(&head.chunks(EW).map(elem_of_words).collect::<Vec<_>>())
		})
		.collect()
}

impl NodeMain {
	pub fn build(statement: Statement, auth_mode: u8, capacity: usize, kind: SlotKind) -> Self {
		Self::build_with(statement, auth_mode, capacity, kind, Rules::default())
	}

	/// [`Self::build`] with a choice of rules (mutation tests only).
	pub fn build_with(statement: Statement, auth_mode: u8, capacity: usize, kind: SlotKind, rules: Rules) -> Self {
		let uniform = match &kind {
			SlotKind::Uniform(uniform) => Some(*uniform),
			_ => None,
		};
		Self::build_uniform(statement, auth_mode, capacity, kind, rules, uniform, false)
	}

	/// A node whose batching step is the sequential one (`batch::reduce` a group, in order):
	/// the form before parallel-round batching. For the differential tests and the counts
	/// only; its circuit, key digest and statement identifier are another node's. Compiled only
	/// with the `differential` feature (code referee MINOR-1), so no production build can make
	/// a node key with the sequential step.
	#[cfg(feature = "differential")]
	pub fn build_sequential(statement: Statement, auth_mode: u8, capacity: usize, kind: SlotKind, level0_uniform: Option<Uniform>) -> Self {
		let uniform = match &kind {
			SlotKind::Uniform(uniform) => Some(*uniform),
			_ => level0_uniform,
		};
		Self::build_uniform(statement, auth_mode, capacity, kind, Rules::default(), uniform, true)
	}

	/// The level-0 node in the uniform public layout (parameters section 17.1): its slots
	/// verify leaf proofs as before; its public input has the places `K`, `f0`, `fM` and the
	/// two wiring claims, all stated as zeros.
	pub fn build_level0_uniform(auth_mode: u8, capacity: usize, uniform: Uniform) -> Self {
		Self::build_uniform(Statement::SubBundle, auth_mode, capacity, SlotKind::Leaf(uniform.leaf), Rules::default(), Some(uniform), false)
	}

	/// The internal-0 node (parameters 23): two leaf slots in the uniform public layout.
	pub fn build_internal0(auth_mode: u8, uniform: Uniform) -> Self {
		Self::build_uniform(Statement::Internal0, auth_mode, 2, SlotKind::Leaf(uniform.leaf), Rules::default(), Some(uniform), false)
	}

	fn build_uniform(statement: Statement, auth_mode: u8, capacity: usize, kind: SlotKind, rules: Rules, uniform: Option<Uniform>, sequential: bool) -> Self {
		assert!((1..=bundle::BUNDLE_LEAVES_MAX).contains(&capacity));
		if uniform.is_some() {
			if let Err(e) = crate::fold::require_challenge256() { panic!("{e}"); }
		}
		let shared = Rc::new(Shared::new());
		let n_statement = kind.n_statement_words();
		let n_claim_words = EW * kind.n_claim_elems();
		let (digest, head, linked) = {
			let b = shared.builder();
			let digest: [Wire; 4] = std::array::from_fn(|_| b.add_inout());
			let head = (0..if uniform.is_some() { UNIFORM_HEAD - 4 } else { 0 }).map(|_| b.add_inout()).collect::<Vec<_>>();
			let linked = (0..capacity)
				.map(|_| (0..kind.n_inout()).map(|_| b.add_witness()).collect::<Vec<_>>())
				.collect::<Vec<_>>();
			(digest, head, linked)
		};
		let zero_word = shared.builder().add_constant_64(0);
		let slots = linked
			.iter()
			.map(|wires| {
				let elems = wires[n_statement..n_statement + n_claim_words].chunks(EW).map(|group| SymbolicElem::from_wire_slice(&shared, group)).collect::<Vec<_>>();
				// The uniform slot's flags as field elements: the child's `fW`, and its kind `f`
				// as four 0/1 indicators (the slot's kind rule admits one or two of them).
				let flags = match &kind {
					SlotKind::Uniform(_) => {
						let b = shared.builder();
						let f = wires[wires.len() - 1];
						let is = [0u64, 1, 2, 3].map(|k| b.select(b.icmp_eq(f, b.add_constant_64(k)), b.add_constant_64(1), zero_word));
						[wires[UNIFORM_FW], is[0], is[1], is[2], is[3]]
							.map(|flag| {
								let mut words = [zero_word; EW];
								words[0] = flag;
								SymbolicElem::from_wire_slice(&shared, &words)
							})
							.to_vec()
					}
					_ => Vec::new(),
				};
				(elems, flags)
			})
			.collect::<Vec<_>>();
		let mut channel = Binius64BuilderChannel::over(Rc::clone(&shared));
		let specs = kind.groups();
		let reduced = if sequential {
			batch_all(&mut channel, &kind, &slots, |_| B128::ZERO, |channel, _, group, claims| {
				batch::reduce(channel, group.n_vars, group.n_sets(), claims, |_| [B128::ZERO; 2], |_| vec![B128::ZERO; group.n_sets()])
			})
		} else {
			batch_parallel(&mut channel, &kind, &slots, |_| B128::ZERO, |_| [B128::ZERO; 2], |g, _, _| vec![B128::ZERO; specs[g].n_sets()])
		}
		.expect("a difference of wires is recorded as a constraint");
		let elems = kind.groups().iter().zip(&reduced).flat_map(|(group, claim)| group.encode(claim)).collect::<Vec<_>>();
		let exports = channel.bind_public_elems(&elems);
		drop((slots, reduced, elems));
		drop(shared);
		let shared = channel.into_shared();
		let mut zero_places = Vec::new();
		let mut return_wires = None;
		let wires = {
			let b = shared.builder();
			let zero = b.add_constant_64(0);
			match statement {
				Statement::Internal0 => {
					assert!(matches!(kind, SlotKind::Leaf(_)) && capacity == 2, "an internal-0 node has two leaf slots");
					let uniform = uniform.as_ref().expect("the virtual tree's nodes have the uniform layout");
					// As a level-0 node: `KM`, `KI`, the flags and the wiring places are zeros;
					// `K0` and `KI0` are free words (the proof verifies only under `KI0`, and its
					// parent compares both with its own).
					zero_places = (0..EW * uniform.folded().n_elems()).map(|_| b.add_inout()).collect();
					for (i, &wire) in head[4..12].iter().chain(&head[16..]).chain(&zero_places).enumerate() {
						b.assert_eq(format!("uniform.zero[{i}]"), wire, zero);
					}
					let n = b.add_witness();
					// BC-6 (a): the prover's record cell, four free witness words inside `E`.
					let c: [Wire; 4] = std::array::from_fn(|_| b.add_witness());
					let leaves = [linked[0][..N_PUBLIC_WORDS].to_vec(), linked[1][..N_PUBLIC_WORDS].to_vec()];
					let e = crate::bvirt::internal0_statement(b, auth_mode, &leaves, n, &c);
					for i in 0..4 {
						b.assert_eq(format!("E[{i}]"), digest[i], e[i]);
					}
					StatementWires::Internal0 { n, c }
				}
				Statement::Top0 => {
					assert!(matches!(kind, SlotKind::Uniform(_)) && capacity == 2, "a top-0 node has two uniform slots");
					uniform_head(b, &head, &linked, statement);
					let n = b.add_witness();
					let n_half = [b.add_witness(), b.add_witness()];
					let halves: [[[Wire; 4]; 2]; 2] = std::array::from_fn(|_| std::array::from_fn(|_| std::array::from_fn(|_| b.add_witness())));
					// BC-6 (b): the node's four record cells; attr is computed from them.
					let recs: crate::bvirt::RecCells = std::array::from_fn(|_| std::array::from_fn(|_| b.add_witness()));
					let slot_e: [[Wire; 4]; 2] = std::array::from_fn(|h| std::array::from_fn(|i| linked[h][i]));
					let d = crate::bvirt::top0_statement_with(b, auth_mode, &halves, n_half, n, &recs, &slot_e, rules);
					for i in 0..4 {
						b.assert_eq(format!("bstmt[{i}]"), digest[i], d[i]);
					}
					StatementWires::Top0 { n, n_half, halves, recs }
				}
				Statement::SubBundle => {
					assert!(matches!(kind, SlotKind::Leaf(_)));
					if let Some(uniform) = &uniform {
						// A level-0 node has no merge key and no wiring claim to carry: `KM`,
						// both flags and both wiring places are zeros. `K0` is a free word:
						// the proof verifies only under the identifier that carries it.
						zero_places = (0..EW * uniform.folded().n_elems()).map(|_| b.add_inout()).collect();
						for (i, &wire) in head[4..12].iter().chain(&head[16..]).chain(&zero_places).enumerate() {
							b.assert_eq(format!("uniform.zero[{i}]"), wire, zero);
						}
					}
					let n = b.add_witness();
					let attr: [Wire; 4] = std::array::from_fn(|_| b.add_witness());
					let leaves = linked.iter().map(|words| words[..N_PUBLIC_WORDS].to_vec()).collect::<Vec<_>>();
					let computed = bundle::sub_bundle_statement_with(b, auth_mode, &leaves, n, &attr, rules);
					for (i, (&public, computed)) in digest.iter().zip(computed).enumerate() {
						b.assert_eq(format!("bstmt[{i}]"), public, computed);
					}
					StatementWires::Sub { n, attr }
				}
				Statement::Merge | Statement::Internal | Statement::Top => {
					assert!(matches!(kind, SlotKind::Node { .. } | SlotKind::Uniform(_)));
					if matches!(kind, SlotKind::Uniform(_)) {
						uniform_head(b, &head, &linked, statement);
					} else {
						assert!(matches!(statement, Statement::Merge), "the virtual tree's nodes have the uniform layout");
					}
					match statement {
						Statement::Internal => {
							assert_eq!(capacity, 2, "an internal node has two slots");
							let k = b.add_witness();
							let cells = [child_cells(b), child_cells(b)];
							// BC-6 (a): the prover's record cell, four free witness words inside `E`.
							let c: [Wire; 4] = std::array::from_fn(|_| b.add_witness());
							let (e, digests) = crate::bvirt::internal_statement_with(b, auth_mode, &cells, k, &c, rules);
							for (j, (d, linked)) in digests.iter().zip(&linked).enumerate() {
								// P1: the proof in slot j is a proof for the digest of the cells.
								for i in 0..4 {
									b.assert_eq(format!("child[{j}].D[{i}]"), linked[i], d[i]);
								}
							}
							for i in 0..4 {
								b.assert_eq(format!("E[{i}]"), digest[i], e[i]);
							}
							return_wires = Some(StatementWires::Internal { k, cells, c });
						}
						Statement::Top => {
							assert_eq!(capacity, 2, "a top node has two slots");
							let k = b.add_witness();
							let k_half = [b.add_witness(), b.add_witness()];
							let halves = [[child_cells(b), child_cells(b)], [child_cells(b), child_cells(b)]];
							let slot_e: [[Wire; 4]; 2] = std::array::from_fn(|h| std::array::from_fn(|i| linked[h][i]));
							// Specification 0.5.1 (SPEC-208, BC-6 (b)): the published merge's four record
							// cells, sixteen witness wires; attr is `H_node-recs` of them, and the
							// two Internal cells are the ones inside the slots' commitments.
							let recs: crate::bvirt::RecCells = std::array::from_fn(|_| std::array::from_fn(|_| b.add_witness()));
							let d = crate::bvirt::top_statement_with(b, auth_mode, &halves, k_half, k, &recs, &slot_e, rules);
							for i in 0..4 {
								b.assert_eq(format!("bstmt[{i}]"), digest[i], d[i]);
							}
							return_wires = Some(StatementWires::Top { k, k_half, halves, recs });
						}
						_ => {}
					}
					if let Some(wires) = return_wires.take() {
						wires
					} else {
					let k = b.add_witness();
					let lift = b.add_witness();
					let cells = (0..capacity).map(|_| child_cells(b)).collect::<Vec<_>>();
					let (merged, child_digests) = bundle::merge_statement_with(b, auth_mode, &cells, k, rules);
					if rules.child_binding {
						for (c, (child_digest, linked)) in child_digests.iter().zip(&linked).enumerate() {
							// The proof in slot c is a proof for the digest recomputed from the cells.
							for i in 0..4 {
								b.assert_eq(format!("child[{c}].D[{i}]"), linked[i], child_digest[i]);
							}
						}
					}
					// Lift mode: the public digest is the digest of the child in slot 0.
					let lifting = b.select(b.icmp_eq(lift, b.add_constant_64(1)), b.add_constant_64(u64::MAX), b.add_constant_64(0));
					let lifting = if rules.lift { lifting } else { b.add_constant_64(0) };
					for i in 0..4 {
						let chosen = b.bxor(b.band(child_digests[0][i], lifting), b.band(merged[i], b.bnot(lifting)));
						b.assert_eq(format!("bstmt[{i}]"), digest[i], chosen);
					}
					StatementWires::Merge { k, lift, cells }
					}
				}
			}
		};
		Self { recorded: build_shared(shared), kind, auth_mode, capacity, digest, linked, statement: wires, exports, uniform, head, zero_places, level0_key: [0u8; 32], merge_key: [0u8; 32], internal_key: [0u8; 32], internal0_key: [0u8; 32], sequential }
	}

	pub fn links(&self) -> Vec<Link> {
		let circuit = &self.recorded.circuit;
		self.linked
			.iter()
			.enumerate()
			.flat_map(|(slot, wires)| {
				wires.iter().enumerate().map(move |(j, &wire)| Link {
					main_private: circuit.witness_index(wire).index(),
					slot,
					slot_inout: j as u32,
				})
			})
			.collect()
	}

	/// The shapes of the claims this node carries, in public-input order.
	pub fn groups(&self) -> Vec<GroupSpec> {
		self.kind.groups()
	}

	/// Main's value vector: `slots` are the slot circuits' public words (one per slot; unused
	/// slots repeat a used one), `families` the bit vectors of each group, in order. Returns the
	/// node's digest as well. [`Error::Unsatisfied`] when the statement does not hold.
	pub fn witness(&self, slots: &[&[Word]], families: &[&Family], inputs: &Inputs<'_>) -> Result<(ValueVec, [u8; 32]), Error> {
		assert_eq!(slots.len(), self.capacity, "one proof per slot");
		assert_eq!(families.len(), self.kind.groups().len());
		let n_statement = self.kind.n_statement_words();
		let mut filler = self.recorded.circuit.new_witness_filler();
		for (wires, words) in self.linked.iter().zip(slots) {
			assert_eq!(words.len(), wires.len());
			for (&wire, &word) in wires.iter().zip(words.iter()) {
				filler[wire] = word;
			}
		}
		let n_claim_words = EW * self.kind.n_claim_elems();
		let flag_elem = |word: Word| {
			let mut words = [Word::ZERO; EW];
			words[0] = word;
			elem_of_words(&words)
		};
		let elems = slots
			.iter()
			.map(|words| {
				let flags = match &self.kind {
					SlotKind::Uniform(_) => {
						let f = words[words.len() - 1].as_u64();
						let mut flags = vec![flag_elem(words[UNIFORM_FW])];
						flags.extend((0..crate::fold::KINDS as u64).map(|k| flag_elem(Word::from_u64(u64::from(f == k)))));
						flags
					}
					_ => Vec::new(),
				};
				(words[n_statement..n_statement + n_claim_words].chunks(EW).map(elem_of_words).collect::<Vec<_>>(), flags)
			})
			.collect::<Vec<_>>();
		// The uniform head: `K` and the flags of a merge (zeros at level 0).
		if self.uniform.is_some() {
			for &wire in self.head.iter().chain(&self.zero_places) {
				filler[wire] = Word::ZERO;
			}
			for (&wire, word) in self.head[..4].iter().zip(words_of_digest(&self.level0_key)) {
				filler[wire] = word;
			}
			for (&wire, word) in self.head[12..16].iter().zip(words_of_digest(&self.internal0_key)) {
				filler[wire] = word;
			}
		}
		if let SlotKind::Uniform(_) = &self.kind {
			for (&wire, word) in self.head[4..8].iter().zip(words_of_digest(&self.merge_key)) {
				filler[wire] = word;
			}
			for (&wire, word) in self.head[8..12].iter().zip(words_of_digest(&self.internal_key)) {
				filler[wire] = word;
			}
			// `fW`: every child's own claim enters the folded place.
			filler[self.head[16]] = Word::from_u64(1);
		}
		let span = batch::profile::span();
		let reduced = {
			let mut transcript = VerifierTranscript::new(StdChallenger::default(), Vec::new());
			let mut channel = WitnessFillerChannel::<_, StdChallenger, StdHashSuite>::new(
				&mut transcript,
				&mut filler,
				self.recorded.inputs.clone(),
			);
			let reduced = if self.sequential {
				batch_all(&mut channel, &self.kind, &elems, |elem| *elem, |channel, g, group, claims| {
					if claims.iter().all(|claim| claim.weights.iter().all(|&u| u == B128::ZERO)) {
						// A group whose every claim is under flag 0 (a wiring place no slot
						// uses): the sum is the zero polynomial's; every message is zero and the
						// family is not read.
						batch::reduce(channel, group.n_vars, group.n_sets(), claims, |_| [B128::ZERO; 2], |_| vec![B128::ZERO; group.n_sets()])
					} else {
						batch::reduce_native(channel, families[g], claims)
					}
				})
			} else {
				// Parallel rounds: every group's prover is live at once (`pbatch::run_native`).
				let bind = elems.iter().flat_map(|(claims, flags)| claims.iter().chain(flags)).copied().collect::<Vec<_>>();
				let lists = self.kind.group_claims(&elems);
				crate::pbatch::run_native(&mut channel, &bind, families, &group_inputs(&self.kind, &lists))
			}
			.map_err(|error| Error::Outer(error.to_string()))?;
			channel.finish();
			reduced
		};
		span.end(|| "main: binding the claims and every reduction (replay included)".to_string());
		let exported = self.kind.groups().iter().zip(&reduced).flat_map(|(group, claim)| group.encode(claim)).collect::<Vec<_>>();
		for (pair, &elem) in self.exports.chunks(EW).zip(&exported) {
			for (&wire, word) in pair.iter().zip(words_of_elem(elem)) {
				filler[wire] = word;
			}
		}
		let digest = match (&self.statement, inputs) {
			(StatementWires::Sub { n, attr }, Inputs::SubBundle { n: count, attr: record }) => {
				filler[*n] = Word::from_u64(*count as u64);
				for (&wire, word) in attr.iter().zip(words_of_digest(record)) {
					filler[wire] = word;
				}
				let lpis = slots[..(*count).min(slots.len())]
					.iter()
					.map(|words| native::leaf_pi(&pi_of_words(&words[..N_PUBLIC_WORDS])))
					.collect::<Vec<_>>();
				native::sub_bundle_digest_of_lpis(self.auth_mode, &lpis, record)
			}
			(StatementWires::Merge { k, lift, cells }, Inputs::Merge { k: count, children }) => {
				filler[*k] = Word::from_u64(*count as u64);
				filler[*lift] = Word::from_u64(0);
				fill_cells(&mut filler, cells, children);
				let digests = children[..(*count).min(children.len())].iter().map(|c| c.digest(self.auth_mode)).collect::<Vec<_>>();
				let depth = 1 + children[..(*count).min(children.len())].iter().map(|c| c.depth).max().unwrap_or(0);
				let proofs = 1 + children[..(*count).min(children.len())].iter().map(|c| c.proofs).sum::<u32>();
				native::merge_digest(depth, self.auth_mode, &digests, proofs)
			}
			(StatementWires::Merge { k, lift, cells }, Inputs::Lift { child }) => {
				filler[*k] = Word::from_u64(1);
				filler[*lift] = Word::from_u64(1);
				fill_cells(&mut filler, cells, &vec![*child; self.capacity]);
				child.digest(self.auth_mode)
			}
			(StatementWires::Internal { k, cells, c }, Inputs::Internal { k: count, children, cell }) => {
				assert!((1..=2).contains(count) && children.len() >= *count);
				filler[*k] = Word::from_u64(*count as u64);
				for (&wire, word) in c.iter().zip(words_of_digest(cell)) {
					filler[wire] = word;
				}
				// The unused position repeats child 0 (its slot repeats child 0's proof).
				let at = |j: usize| if j < *count { children[j] } else { children[0] };
				fill_cells(&mut filler, cells, &[at(0), at(1)]);
				crate::bvirt::native::commit_cells(*count as u16, &children[..*count], cell)
			}
			(StatementWires::Top { k, k_half, halves, recs }, Inputs::Top { k: count, children, recs: cells }) => {
				fill_recs(&mut filler, recs, cells);
				assert!((1..=4).contains(count) && children.len() >= *count);
				let (l, r) = crate::bvirt::native::split(*count);
				filler[*k] = Word::from_u64(*count as u64);
				filler[k_half[0]] = Word::from_u64(l as u64);
				filler[k_half[1]] = Word::from_u64(r as u64);
				let at = |j: usize| if j < *count { children[j] } else { children[0] };
				fill_cells(&mut filler, &halves[0], &[at(0), at(1)]);
				fill_cells(&mut filler, &halves[1], &[at(2), at(3)]);
				let real = &children[..*count];
				let digests = real.iter().map(|c| c.digest(self.auth_mode)).collect::<Vec<_>>();
				let depth = 1 + real.iter().map(|c| c.depth).max().unwrap_or(0);
				let proofs = 1 + real.iter().map(|c| c.proofs).sum::<u32>();
				native::merge_digest_attr(depth, self.auth_mode, &digests, proofs, &native::node_attr(cells))
			}
			(StatementWires::Internal0 { n, c }, Inputs::Internal0 { n: count, cell }) => {
				assert!((1..=2).contains(count));
				filler[*n] = Word::from_u64(*count as u64);
				for (&wire, word) in c.iter().zip(words_of_digest(cell)) {
					filler[wire] = word;
				}
				let lpis = slots[..*count].iter().map(|words| native::leaf_pi(&pi_of_words(&words[..N_PUBLIC_WORDS]))).collect::<Vec<_>>();
				crate::bvirt::native::commit_leaves(*count as u16, &lpis, cell)
			}
			(StatementWires::Top0 { n, n_half, halves, recs }, Inputs::Top0 { n: count, lpis, recs: cells }) => {
				assert!((1..=4).contains(count) && lpis.len() >= *count);
				let (l, r) = crate::bvirt::native::split(*count);
				filler[*n] = Word::from_u64(*count as u64);
				filler[n_half[0]] = Word::from_u64(l as u64);
				filler[n_half[1]] = Word::from_u64(r as u64);
				for (j, wires) in halves.iter().flatten().enumerate() {
					let lpi = if j < *count { lpis[j] } else { [0u8; 32] };
					for (&wire, word) in wires.iter().zip(words_of_digest(&lpi)) {
						filler[wire] = word;
					}
				}
				fill_recs(&mut filler, recs, cells);
				native::sub_bundle_digest_of_lpis(self.auth_mode, &lpis[..*count], &native::node_attr(cells))
			}
			_ => panic!("the inputs are not this level's"),
		};
		for (&wire, word) in self.digest.iter().zip(words_of_digest(&digest)) {
			filler[wire] = word;
		}
		let span = batch::profile::span();
		self.recorded.circuit.populate_wire_witness(&mut filler).map_err(Error::Unsatisfied)?;
		span.end(|| "main: witness population".to_string());
		Ok((filler.into_value_vec(), digest))
	}
}

fn child_cells(b: &binius_frontend::CircuitBuilder) -> ChildCells {
	ChildCells {
		depth: b.add_witness(),
		count: b.add_witness(),
		content: std::array::from_fn(|_| b.add_witness()),
		attr: std::array::from_fn(|_| b.add_witness()),
		proofs: b.add_witness(),
	}
}

/// The head rule of a node with uniform slots (parameters 17.1, 21.1): every child states this
/// node's `K0`; a child of kind 1 or 2 also its `KM` and `KI` (a level-0 child's are free: it
/// is verified under `K0`); the exported flag `fW` is 1 (every child's own claim is folded in). P3 in main: an internal node's slots verify
/// kinds 0 and 1 only, a top node's kind 2 only, a published merge's kinds 0 and 1 only.
fn uniform_head(b: &binius_frontend::CircuitBuilder, head: &[Wire], linked: &[Vec<Wire>], statement: Statement) {
	let (zero, one, two, ones) = (b.add_constant_64(0), b.add_constant_64(1), b.add_constant_64(2), b.add_constant_64(u64::MAX));
	let three = b.add_constant_64(3);
	for (c, wires) in linked.iter().enumerate() {
		let f = wires[wires.len() - 1];
		let is = [zero, one, two, three].map(|k| b.select(b.icmp_eq(f, k), one, zero));
		// The selector of the child's own claim in the folded place is made from these
		// indicators (fold referee condition 2): each is a `select` of the constants 0 and 1, so
		// Boolean by construction, and exactly one is set (the kind word is one of 0 to 3; the
		// slot's kind subcircuit binds it to the child's key).
		b.assert_eq(format!("child[{c}] kind is one-hot"), b.bor(b.bor(is[0], is[1]), b.bor(is[2], is[3])), one);
		match statement {
			Statement::Top => b.assert_eq(format!("child[{c}] is internal"), is[2], one),
			Statement::Top0 => b.assert_eq(format!("child[{c}] is internal-0"), is[3], one),
			_ => b.assert_eq(format!("child[{c}] is published"), b.bor(is[2], is[3]), zero),
		}
		// The carried flag by the kind rules (fold referee condition 2): a child carries a
		// folded claim unless it verifies leaves: an internal-0 child (kind 3) states 0, every
		// other kind of the virtual tree 1. In a published merge of the level-0 chain
		// (`Statement::Merge`) a level-0 child (kind 0, leaf slots) states 0 and a merge child 1.
		let carried = match statement {
			Statement::Merge => is[1],
			_ => b.bxor(one, is[3]),
		};
		b.assert_eq(format!("child[{c}].fW"), wires[UNIFORM_FW], carried);
		// `KM` and `KI` are stated by merge, top and internal children (f = 1, 2); level-0
		// and internal-0 children state them as zeros.
		let above0 = b.select(b.bor(b.icmp_eq(f, one), b.icmp_eq(f, two)), ones, zero);
		for i in 0..4 {
			b.assert_eq(format!("child[{c}].K0[{i}]"), wires[UNIFORM_K0 + i], head[i]);
			b.assert_eq(format!("child[{c}].KI0[{i}]"), wires[UNIFORM_KI0 + i], head[12 + i]);
			b.assert_eq(format!("child[{c}].KM[{i}]"), b.band(b.bxor(wires[UNIFORM_KM + i], head[4 + i]), above0), zero);
			b.assert_eq(format!("child[{c}].KI[{i}]"), b.band(b.bxor(wires[UNIFORM_KI + i], head[8 + i]), above0), zero);
		}
	}
	// `fW` (parameters 24.1): every child's own wiring claim enters the folded place, so a
	// node with uniform slots always carries a claim.
	b.assert_eq("uniform.fW", head[16], one);
}

/// The four record cells of a Top witness, in slot order.
fn fill_recs(filler: &mut binius_frontend::WitnessFiller<'_>, wires: &crate::bvirt::RecCells, cells: &[[u8; 32]; 4]) {
	for (wires, cell) in wires.iter().zip(cells) {
		for (&wire, word) in wires.iter().zip(words_of_digest(cell)) {
			filler[wire] = word;
		}
	}
}

fn fill_cells(filler: &mut binius_frontend::WitnessFiller<'_>, wires: &[ChildCells], children: &[Cells]) {
	assert_eq!(wires.len(), children.len(), "one child per slot");
	for (cells, child) in wires.iter().zip(children) {
		filler[cells.depth] = Word::from_u64(u64::from(child.depth));
		filler[cells.count] = Word::from_u64(u64::from(child.count));
		filler[cells.proofs] = Word::from_u64(u64::from(child.proofs));
		for (&wire, word) in cells.content.iter().zip(words_of_digest(&child.content)) {
			filler[wire] = word;
		}
		for (&wire, word) in cells.attr.iter().zip(words_of_digest(&child.attr)) {
			filler[wire] = word;
		}
	}
}

/// The 345 bytes of `pi` from the leaf's 44 public words (word 37 is one byte).
pub fn pi_of_words(words: &[Word]) -> [u8; bundle::PI_BYTES] {
	let mut pi = Vec::with_capacity(bundle::PI_BYTES);
	for (i, word) in words.iter().enumerate() {
		let bytes = word.as_u64().to_le_bytes();
		pi.extend_from_slice(if i == bundle::AUTH_MODE_WORD { &bytes[..1] } else { &bytes[..] });
	}
	pi.try_into().expect("345 bytes")
}
