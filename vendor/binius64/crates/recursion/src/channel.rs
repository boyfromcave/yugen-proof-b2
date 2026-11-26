// Copyright 2026 The Binius Developers

//! The channel that turns a verifier run into a circuit.

use std::{array, rc::Rc};

use binius_circuits::{bytes::swap_bytes_32, multiplexer::multi_wire_multiplex};
use binius_core::word::Word;
use binius_field::{Field, FieldOps, arch::ChallengeField as B128};
use binius_frontend::{Circuit, CircuitBuilder, Wire};
use binius_hash::StdHashSuite;
use binius_iop::{
	channel::grinding::GrindingVerifierChannel,
	merkle_channel::{self, MerkleIPVerifierChannel},
	merkle_tree::{BinaryMerkleTreeScheme, MerkleTreeScheme},
};
use binius_ip::channel::{IPVerifierChannel, WordIPVerifierChannel, select_word, subset_sum_word};
use binius_transcript::{Error as TranscriptError, MAX_GRINDING_BITS};

use crate::{
	challenger::Sha256Challenger,
	merkle::{self, Digest, ELEMENT_WORDS, Element},
	shared::Shared,
	symbolic::{ELEM_WIRES, ElemWires, SymbolicElem, SymbolicWord},
};

/// A Merkle commitment received by the builder channel.
///
/// The root is wires, since the prover supplies it in the proof. The shape is fixed by the
/// protocol, so it stays concrete.
#[derive(Clone)]
pub struct Commitment {
	/// The commitment root.
	pub root: Digest,
	/// Field elements in each leaf.
	pub leaf_size: usize,
	/// Salt elements hashed after each leaf's values (0 for a plain commitment).
	pub salt_size: usize,
	/// Base-2 logarithm of the number of leaves.
	pub depth: usize,
}

/// A compiled circuit and what a witness for it needs.
pub struct Recorded {
	/// The compiled circuit.
	pub circuit: Circuit,
	/// The wires the witness must supply, in the order the verifier reached them.
	pub inputs: Vec<crate::shared::Input>,
}

/// Compiles a builder that no channel, element or word holds any more.
pub fn build_shared(shared: Rc<Shared>) -> Recorded {
	let shared = Rc::try_unwrap(shared)
		.unwrap_or_else(|_| panic!("a channel or another handle still holds the builder"));
	let inputs = shared.inputs();
	Recorded {
		inputs,
		circuit: shared.into_builder().build(),
	}
}

/// A channel that records a verifier run as a Binius64 circuit.
///
/// Drive a verifier with this in place of a transcript channel and the result is a circuit rather
/// than a verdict. Wrap it in a `BaseFoldVerifierChannel` for the oracle layer, exactly as the
/// transcript channel is wrapped.
///
/// The builder is shared through an [`Rc`] because `IOPVerifierChannel` requires `SymbolicElem:
/// 'static`, so an element cannot borrow the builder it was built on. The frontend's
/// `CircuitBuilder` takes `&self` throughout, so no interior-mutability wrapper is needed around
/// it.
///
/// See the crate docs for what this does and does not constrain.
pub struct Binius64BuilderChannel {
	shared: Rc<Shared>,
	/// The Fiat-Shamir state, over wires.
	///
	/// Every observed byte the native challenger absorbs is absorbed here too, in the same order.
	/// A missed absorb desyncs it, and every challenge after that point is wrong.
	challenger: Sha256Challenger,
	/// How many assertions have been recorded, so each gets a distinct name.
	n_assertions: usize,
	/// Consulted only for the layer depth an opening decommits to, so no tree is ever built.
	scheme: BinaryMerkleTreeScheme<B128, StdHashSuite>,
	/// The deepest layer an opening takes in full (VENDOR.md change 35).
	layer_cap: usize,
	/// Merkle verifications emitted so far, used to name subcircuits.
	n_merkle_checks: usize,
	/// Words bound to public inputs so far, so each binding gets a distinct name.
	n_public: usize,
	/// Elements bound to public inputs so far, so each binding gets a distinct name.
	n_public_elems: usize,
	/// Proofs of work checked so far, so each gets a distinct name.
	n_grinds: usize,
	/// Query groups (VENDOR.md change 41): set by [`Self::record_query_groups`].
	groups: Option<GroupState>,
	/// Inside a group's own circuit: the cap layers its openings climb to, given as wires in
	/// place of read and checked (the recording that holds the roots checked them).
	layers_given: Option<std::collections::VecDeque<Vec<Digest>>>,
}

/// What a recording with query groups collects (VENDOR.md change 41).
#[derive(Default)]
struct GroupState {
	/// Each tree queries are opened against: its commitment and the wires of its cap layer.
	trees: Vec<(Commitment, Vec<Digest>)>,
	done: Option<QueryGroups>,
	/// Queries a group verifies.
	unit: usize,
}

/// Queries verified by one group circuit unless the recording names another count (VENDOR.md
/// change 41). An even count keeps the paired hash cores of [`merkle::verify_opening_2x`].
pub const GROUP_QUERIES: usize = 2;

/// The FRI query phase of one recorded verification as *query groups* (Yugen local change,
/// VENDOR.md change 41; Original, the Ycash developers, 2026: parameters section 14).
///
/// The recording that asked for groups (the *residue*) samples the indices, checks every cap
/// layer against its root, receives the terminal codeword and folds it. The work of the
/// queries themselves is this one circuit, which verifies `unit` queries and is to
/// be instantiated `n_groups()` times on the residue's words:
///
/// ```text
/// group inout:  [ unit index words | shared words ]
///     index word j of group g   is  residue wire index_wires[unit * g + j]
///     shared word i of any group is  residue wire shared_wires[i]
/// ```
///
/// The shared words are the cap layers (in opening order), every fold challenge and the first
/// coset of the terminal codeword. With an odd query count the last group verifies the last
/// query again in its unused places (the residue holds an index word for each, equal to the
/// last index).
pub struct QueryGroups {
	/// The compiled group circuit and its recorded inputs (leaves and branches, per tree and
	/// query, in tape order).
	pub recorded: Recorded,
	pub n_queries: usize,
	/// Queries a group verifies.
	pub unit: usize,
	/// Residue wires holding the query indices: `unit` a group.
	pub index_wires: Vec<Wire>,
	/// Residue wires of the shared words, in the group's inout order.
	pub shared_wires: Vec<Wire>,
	/// The group circuit's inout wires: indices, then shared words.
	pub group_inout: Vec<Wire>,
}

impl QueryGroups {
	pub const fn n_groups(&self) -> usize {
		self.n_queries.div_ceil(self.unit)
	}

	/// The query a group's slot `j` verifies.
	pub fn query_of(&self, group: usize, j: usize) -> usize {
		(self.unit * group + j).min(self.n_queries - 1)
	}

	/// The witness of group `group`: its inout words are read from the residue's filled
	/// witness, its inputs from the openings the replay kept.
	pub fn witness(
		&self,
		group: usize,
		residue: &binius_frontend::WitnessFiller<'_>,
		fill: &crate::filler::GroupFill,
	) -> Result<binius_core::constraint_system::ValueVec, crate::Error> {
		let mut filler = self.recorded.circuit.new_witness_filler();
		let (index, shared) = self.group_inout.split_at(self.unit);
		for (j, &wire) in index.iter().enumerate() {
			filler[wire] = residue[self.index_wires[self.unit * group + j]];
		}
		for (&wire, &from) in shared.iter().zip(&self.shared_wires) {
			filler[wire] = residue[from];
		}
		let mut inputs = self.recorded.inputs.iter();
		for tree in &fill.openings {
			for j in 0..self.unit {
				for &word in &tree[self.query_of(group, j)] {
					let input = inputs.next().expect("the group circuit has an input a word of its openings");
					filler[input.wire] = word;
				}
			}
		}
		assert!(inputs.next().is_none(), "the group circuit's inputs are its openings");
		self.recorded
			.circuit
			.populate_wire_witness(&mut filler)
			.map_err(crate::Error::Unsatisfied)?;
		Ok(filler.into_value_vec())
	}
}

impl Binius64BuilderChannel {
	/// Creates a channel over a fresh builder.
	pub fn new() -> Self {
		Self::over(Rc::new(Shared::new()))
	}

	/// Creates a channel, with a fresh Fiat-Shamir state, over a builder that may already hold
	/// gates (Yugen local change, VENDOR.md change 12: one circuit that verifies several proofs).
	pub fn over(shared: Rc<Shared>) -> Self {
		let challenger = Sha256Challenger::new(shared.builder());
		Self::with_challenger(shared, challenger)
	}

	/// A channel whose transcript is bound to `statement` and to a proof salt (Yugen local
	/// change, VENDOR.md change 31): the salt is the first `SALT_WIRES` recorded inputs
	/// (`proof_salt`), filled from the proof's first `SALT_BYTES` bytes
	/// (`WitnessFillerChannel::fill_proof_salt`).
	pub fn over_statement(shared: Rc<Shared>, statement: &[u8]) -> Self {
		let salt = array::from_fn(|_| shared.input_wire("proof_salt"));
		let challenger = Sha256Challenger::with_statement(shared.builder(), salt, statement);
		Self::with_challenger(shared, challenger)
	}

	/// Verifier messages opened and Keccak-f permutations emitted by the transcript so far.
	pub const fn transcript_counts(&self) -> (usize, usize) {
		self.challenger.counts()
	}

	/// [`Self::over_statement`] for a statement in parts, some on wires (VENDOR.md change 44).
	pub fn over_statement_parts(shared: Rc<Shared>, parts: &[crate::challenger::StatementPart<'_>]) -> Self {
		let salt = array::from_fn(|_| shared.input_wire("proof_salt"));
		let challenger = Sha256Challenger::with_statement_parts(shared.builder(), salt, parts);
		Self::with_challenger(shared, challenger)
	}

	fn with_challenger(shared: Rc<Shared>, challenger: Sha256Challenger) -> Self {
		Self {
			shared,
			challenger,
			n_assertions: 0,
			scheme: BinaryMerkleTreeScheme::new(),
			layer_cap: usize::MAX,
			n_merkle_checks: 0,
			n_public: 0,
			n_public_elems: 0,
			n_grinds: 0,
			groups: None,
			layers_given: None,
		}
	}

	/// From here on a FRI query phase is recorded as query groups (VENDOR.md change 41); at
	/// most one phase a recording. [`Self::take_query_groups`] returns the group circuit.
	pub fn record_query_groups(&mut self) {
		self.record_query_groups_of(GROUP_QUERIES);
	}

	/// [`Self::record_query_groups`] with `unit` queries a group.
	pub fn record_query_groups_of(&mut self, unit: usize) {
		assert!(unit >= 1);
		self.groups = Some(GroupState { unit, ..GroupState::default() });
	}

	/// The query groups of the phase recorded since [`Self::record_query_groups`].
	pub fn take_query_groups(&mut self) -> Option<QueryGroups> {
		self.groups.as_mut().and_then(|state| state.done.take())
	}

	/// Absorbs constant bytes into the Fiat-Shamir state, as the native transcript's `observe`
	/// writer does. The length must be a multiple of eight.
	///
	/// Yugen local change (VENDOR.md change 6): this is how the statement identifier's digest,
	/// which the native verifier observes before anything else (`observe_message`), opens the
	/// in-circuit transcript as a constant of the circuit.
	pub fn observe_constant_bytes(&mut self, bytes: &[u8]) {
		let (chunks, rest) = bytes.as_chunks::<8>();
		assert!(rest.is_empty(), "precondition: a whole number of 64-bit words");
		let builder = self.shared.builder();
		let wires = chunks
			.iter()
			.map(|chunk| builder.add_constant_64(u64::from_le_bytes(*chunk)))
			.collect::<Vec<_>>();
		self.challenger.observe_words(&wires);
	}

	/// Binds words to fresh public inputs, returning the inout wire allocated for each.
	///
	/// Each word keeps the witness wire the replay fills, and gains a public wire equal to it.
	/// An outer proof can then read the value rather than trust whoever filled it.
	///
	/// Which words to bind is the caller's choice, so part of a statement can stay unexposed.
	pub fn bind_public(&mut self, words: Vec<SymbolicWord>) -> Vec<Wire> {
		// Numbered across calls, so a failing binding names which word it was.
		let first = self.n_public;
		self.n_public += words.len();

		// One named subcircuit, so a broken binding is traceable to this gadget.
		let builder = self.shared.builder().subcircuit("bind_public");
		words
			.into_iter()
			.enumerate()
			.map(|(i, word)| {
				let public = builder.add_inout();
				builder.assert_eq(format!("{}", first + i), word.to_wire(&builder), public);
				public
			})
			.collect()
	}

	/// Binds elements to fresh public inputs, returning the two inout wires each occupies.
	///
	/// An element is its low and high half, so each contributes a `(lo, hi)` pair, in that order.
	/// The returned wires therefore run twice the length of `elems`.
	///
	/// Each element keeps the wires that derived it, and gains public wires equal to them.
	///
	/// The replay supplies the public half.
	/// So the equality is also a cross-check between the two runs.
	/// A desync fails here rather than silently later.
	///
	/// This is how a claim leaves the circuit unchecked but pinned.
	/// Whoever reads the outer proof sees the values the verifier derived.
	pub fn bind_public_elems(&mut self, elems: &[SymbolicElem]) -> Vec<Wire> {
		// Numbered across calls, so a failing binding names which element it was.
		let first = self.n_public_elems;
		self.n_public_elems += elems.len();

		// One named subcircuit, so a broken binding is traceable to this gadget.
		let builder = self.shared.builder().subcircuit("bind_public_elem");
		elems
			.iter()
			.enumerate()
			.flat_map(|(i, elem)| {
				let wires = elem.to_wires(&builder);
				let public: ElemWires = array::from_fn(|_| builder.add_inout());
				builder.assert_eq_v(format!("{}", first + i), wires, public);
				public
			})
			.collect()
	}

	/// The builder and inventory this channel records into.
	pub fn shared(&self) -> Rc<Shared> {
		Rc::clone(&self.shared)
	}

	/// Consumes the channel, leaving the builder for further recording or for
	/// [`build_shared`]. Every element and word derived from the channel holds only a weak
	/// handle and must not be used after the builder is built.
	pub fn into_shared(self) -> Rc<Shared> {
		let Self {
			shared, challenger, ..
		} = self;
		drop(challenger);
		shared
	}

	/// Consumes the channel and compiles what it recorded.
	///
	/// Every [`SymbolicElem`] and [`SymbolicWord`] derived from this channel must be dropped first:
	/// they hold weak handles to the builder, and using one afterwards panics.
	pub fn build(self) -> Recorded {
		// The challenger keeps its own clone of the builder alive to absorb or sample from.
		// Dropping it here is what leaves exactly one handle to the shared state below.
		let Self {
			shared, challenger, ..
		} = self;
		drop(challenger);

		let shared = Rc::try_unwrap(shared).unwrap_or_else(|_| {
			panic!("SymbolicElem and SymbolicWord values hold only weak handles")
		});
		let inputs = shared.inputs();
		Recorded {
			inputs,
			circuit: shared.into_builder().build(),
		}
	}

	/// The gates so far by kind, when `ZKREC_TRACE_MERKLE` is set (Yugen measurement aid,
	/// VENDOR.md change 10).
	fn trace_census(&self) -> Option<std::collections::BTreeMap<String, usize>> {
		std::env::var_os("ZKREC_TRACE_MERKLE").map(|_| self.shared.builder().gate_census())
	}

	/// Prints what a Merkle check added: AND-row gates (`Band`, `Iadd32`) and selects.
	fn trace_opening(
		&self,
		what: &str,
		before: Option<std::collections::BTreeMap<String, usize>>,
	) {
		let Some(before) = before else { return };
		let after = self.shared.builder().gate_census();
		let delta = |kind: &str| {
			after.get(kind).copied().unwrap_or(0) - before.get(kind).copied().unwrap_or(0)
		};
		eprintln!(
			"ZKREC-MERKLE {what}: Iadd32 {} Band {} Select {} Bmul {}",
			delta("Iadd32"),
			delta("Band"),
			delta("Select"),
			delta("Bmul")
		);
	}

	/// Allocates the `(lo, hi)` pair one field element occupies, as circuit inputs.
	fn input_element(&self, kind: &'static str) -> Element {
		array::from_fn(|_| self.shared.input_wire(kind))
	}

	/// Allocates the wires one digest occupies, as circuit inputs.
	fn input_digest(&self, kind: &'static str) -> Digest {
		array::from_fn(|_| self.shared.input_wire(kind))
	}

	/// Allocates the input wires one query's opening occupies: its leaf, then its branch.
	///
	/// The tape carries an opening in this order, so a replay fills the wires in it too.
	fn input_opening(&self, leaf_size: usize, branch_len: usize) -> (Vec<Element>, Vec<Digest>) {
		let leaf = (0..leaf_size)
			.map(|_| self.input_element("opening"))
			.collect();
		let branch = (0..branch_len)
			.map(|_| self.input_digest("merkle_branch"))
			.collect();
		(leaf, branch)
	}

	/// Lifts a wire pair to the element type the protocol sees.
	fn elem(&self, wires: ElemWires) -> SymbolicElem {
		SymbolicElem::wires(&self.shared, wires)
	}

	/// The wires of one field element read from the tape (Yugen, VENDOR.md change 30:
	/// [`ELEM_WIRES`] words; a Merkle [`Element`] stays the sixteen-byte unit a leaf is hashed
	/// in, and a field element of an opened leaf is [`UNITS`] of them).
	fn input_elem(&self, kind: &'static str) -> ElemWires {
		array::from_fn(|_| self.shared.input_wire(kind))
	}

	/// The field elements of a run of Merkle units.
	fn elems_of_units(&self, units: &[Element]) -> Vec<SymbolicElem> {
		units
			.chunks(UNITS)
			.map(|chunk| {
				let wires = chunk.iter().flatten().copied().collect::<Vec<_>>();
				SymbolicElem::from_wire_slice(&self.shared, &wires)
			})
			.collect()
	}

	/// A subcircuit named for the next Merkle verification.
	fn merkle_subcircuit(&mut self, what: &str) -> CircuitBuilder {
		// A distinct name per check keeps a failing assertion traceable to the check that broke.
		let name = format!("{what}[{}]", self.n_merkle_checks);
		self.n_merkle_checks += 1;
		self.shared.builder().subcircuit(name)
	}
}

/// Sixteen-byte Merkle units in one field element.
const UNITS: usize = ELEM_WIRES / ELEMENT_WORDS;

impl Default for Binius64BuilderChannel {
	fn default() -> Self {
		Self::new()
	}
}

impl IPVerifierChannel<B128> for Binius64BuilderChannel {
	type Elem = SymbolicElem;

	fn recv_one(&mut self) -> Result<SymbolicElem, binius_ip::channel::Error> {
		// A received element is read through the transcript's *message* reader, which observes it.
		// Its two halves are already the little-endian words the challenger absorbs.
		let element = self.input_elem("recv_one");
		self.challenger.observe_words(&element);
		Ok(self.elem(element))
	}

	fn sample(&mut self) -> SymbolicElem {
		// Sixteen bytes of sampler output, packed little-endian into an element's two halves.
		let wires = self.challenger.sample_elem();
		self.elem(wires)
	}

	fn observe_one(&mut self, _val: B128) -> SymbolicElem {
		// Absorbed as wires the replay fills, so the circuit is not tied to one value.
		let element = self.input_elem("observe_one");
		self.challenger.observe_words(&element);
		self.elem(element)
	}

	fn assert_zero(&mut self, val: SymbolicElem) -> Result<(), binius_ip::channel::Error> {
		match val {
			// A build-time constant is decided here; a non-zero one is unsatisfiable.
			SymbolicElem::Constant(c) => {
				if c == B128::ZERO {
					Ok(())
				} else {
					Err(binius_ip::channel::Error::InvalidAssert)
				}
			}
			SymbolicElem::Wires { w, .. } => {
				// Number the assertions so an unsatisfied circuit names which check failed, and
				// which word of the element it failed in.
				let n = self.n_assertions;
				self.n_assertions += 1;
				for (i, wire) in w.into_iter().enumerate() {
					self.shared
						.builder()
						.assert_zero(format!("assert_zero[{n}].{i}"), wire);
				}
				Ok(())
			}
		}
	}
}

impl WordIPVerifierChannel<B128> for Binius64BuilderChannel {
	type Word = SymbolicWord;

	fn observe_words(&mut self, words: &[Word]) -> Vec<SymbolicWord> {
		// The statement enters as wires the replay fills, not as constants.
		// Absorbing them binds every challenge below to this statement.
		let wires = words
			.iter()
			.map(|_| self.shared.input_wire("observe_words"))
			.collect::<Vec<_>>();
		self.challenger.observe_words(&wires);
		wires
			.into_iter()
			.map(|wire| SymbolicWord::wire(&self.shared, wire))
			.collect()
	}

	fn subset_sum(&mut self, elems: &[SymbolicElem], word: &SymbolicWord) -> SymbolicElem {
		assert!(elems.len() <= Word::BITS); // precondition

		// A word fixed while the circuit is built decides the selection there too, so it costs no
		// gates. `fold_coset` reaches this on every round of the terminal fold, where the coset
		// index is a constant.
		if let SymbolicWord::Constant(word) = word {
			return subset_sum_word(elems, *word);
		}

		// Each element is kept or dropped by its own bit, and the survivors are summed. The sum is
		// XOR, which the constraint system absorbs, so the cost is the keep-or-drop.
		let builder = self.shared.builder();
		let zero = SymbolicElem::zero().to_wires(builder);
		(0..elems.len())
			.map(|bit| {
				// Move the bit into the most significant position, where `select` reads it.
				let sel = (word.clone() << (Word::BITS - 1 - bit) as u32).to_wire(builder);
				let wires = elems[bit].to_wires(builder);
				SymbolicElem::wires(
					&self.shared,
					array::from_fn(|i| builder.select(sel, wires[i], zero[i])),
				)
			})
			.sum()
	}

	fn select(&mut self, elems: &[SymbolicElem], word: &SymbolicWord) -> SymbolicElem {
		assert!(!elems.is_empty() && elems.len().is_power_of_two()); // precondition

		// As in `subset_sum`, a constant index picks its element while the circuit is built.
		if let SymbolicWord::Constant(word) = word {
			return select_word(elems, *word);
		}

		// One multiplexer over the `(lo, hi)` pairs, which is the same select-gate tree per wire
		// position with the index bits read inside.
		let builder = self.shared.builder();
		let pairs = elems
			.iter()
			.map(|elem| elem.to_wires(builder))
			.collect::<Vec<_>>();
		let groups = pairs.iter().map(|pair| pair.as_slice()).collect::<Vec<_>>();
		let sel = word.to_wire(builder);
		let selected = multi_wire_multiplex(builder, &groups, sel);
		SymbolicElem::from_wire_slice(&self.shared, &selected)
	}

	fn sample_bits(&mut self, bits: usize) -> SymbolicWord {
		// The gadget masks the draw with a real gate, so the result provably lies below 2^bits.
		// The FRI code takes that bound as given rather than asserting it.
		// So deriving the index and masking it are one change, not two.
		SymbolicWord::wire(&self.shared, self.challenger.sample_bits(bits))
	}

	fn pack_words(&mut self, words: &[SymbolicWord]) -> Vec<SymbolicElem> {
		// A `SymbolicElem` *is* the low and high wire of a 128-bit element, and a word fills half
		// of it, so packing is pairing the wires up. It costs no gates, and a trailing odd word
		// takes the low half against a zero high half.
		let builder = self.shared.builder();
		words
			.chunks(binius_field::arch::CELL_WORDS)
			.map(|chunk| {
				// A cell holds `CELL_WORDS` words; the element's other wires are zero (form T,
				// VENDOR.md change 27: `binius_ip::channel::pack_words_concrete`).
				SymbolicElem::wires(
					&self.shared,
					array::from_fn(|i| {
						chunk.get(i).map_or_else(
							|| builder.add_constant_64(0),
							|word| word.to_wire(builder),
						)
					}),
				)
			})
			.collect()
	}
}

impl GrindingVerifierChannel for Binius64BuilderChannel {
	/// Records a proof of work as a nonce wire and one assertion over the draw it decides.
	///
	/// The nonce is proof data, so it enters as an input wire the replay fills.
	/// Absorbing it is what makes the draw below depend on it.
	///
	/// ```text
	///     nonce wire -> challenger -> the bits it decides -> asserted zero
	/// ```
	fn verify_grind(&mut self, bits: usize) -> Result<(), TranscriptError> {
		// Zero difficulty is not a grind, so nothing is read and nothing is checked.
		if bits == 0 {
			return Ok(());
		}
		assert!(bits <= MAX_GRINDING_BITS); // precondition

		// The nonce goes out as one little-endian `u64` message, which is one absorbed word.
		let nonce = self.shared.input_wire("grind_nonce");
		self.challenger.observe_words(&[nonce]);

		// The gadget masks the draw to `bits` with a real gate.
		// So asserting the masked wire is zero is the whole proof-of-work check.
		let sampled = self.challenger.sample_bits(bits);
		let n = self.n_grinds;
		self.n_grinds += 1;
		self.shared
			.builder()
			.assert_zero(format!("grind[{n}]"), sampled);
		Ok(())
	}
}

impl MerkleIPVerifierChannel<B128> for Binius64BuilderChannel {
	type Commitment = Commitment;

	fn recv_salted_merkle_commitment(
		&mut self,
		leaf_size: usize,
		salt_size: usize,
		depth: usize,
	) -> Result<Commitment, merkle_channel::Error> {
		let root = self.input_digest("merkle_root");

		// A root is read through the message reader, so the challenger absorbs it.
		//
		// The wires hold the digest packed big-endian, which the hashing gadgets read.
		// The challenger absorbs the tape's little-endian words, so each wire is reversed back.
		// (With `merkle-blake3` the digest wires are the tape's little-endian words already.)
		#[cfg(not(feature = "merkle-blake3"))]
		let stream = {
			let builder = self.shared.builder();
			root.map(|word| swap_bytes_32(builder, word))
		};
		#[cfg(feature = "merkle-blake3")]
		let stream = root;
		// VENDOR.md change 45 (a count; no gate depends on it): the messages opened before this
		// root, read before the root is absorbed.
		let messages = crate::count::n_messages();
		crate::count::event(|| crate::count::Event::Commit { depth, leaf_size, salt_size, messages });
		self.challenger.observe_words(&stream);

		Ok(Commitment {
			root,
			leaf_size,
			salt_size,
			depth,
		})
	}

	/// Opens the commitment at every query index, returning the elements the opened leaves hold.
	///
	/// The opened values stay circuit inputs, since they are proof data.
	/// They stop being *free*: each leaf is hashed and climbed to a layer the root fixes.
	///
	/// Queries are climbed two at a time, sharing the hash cores their levels compress in.
	/// The advice is still read one query's leaf and branch at a time, as the tape carries it.
	///
	/// Only the low index bits spanning the tree depth are ever read while climbing.
	/// A caller must therefore supply an index already bounded below the leaf count.
	///
	/// The channel's own query indices satisfy this by construction.
	/// They are drawn through a gadget that masks the raw sampled bytes with a real gate, so
	/// the drawn value provably lies below the tree's width before it is ever used as an
	/// index.
	fn recv_openings(
		&mut self,
		commitment: &Commitment,
		indices: &[SymbolicWord],
	) -> Result<Vec<SymbolicElem>, merkle_channel::Error> {
		let tree_depth = commitment.depth;
		// The same rule the native verifier applies, so both sides stop climbing at the same level.
		// The tape carries a repeated position once (VENDOR.md change 34); the circuit has a fixed
		// shape, so it verifies an opening for every query and the replay fills a repeated
		// query's wires with the first occurrence's leaf and branch.
		let census_before = self.trace_census();
		let given = self.layers_given.as_mut().map(|layers| {
			layers
				.pop_front()
				.expect("a group opens the trees the residue recorded, in order")
		});
		let (layer_depth, layer) = match given {
			// Inside a query group (VENDOR.md change 41): the layer is the residue's, already
			// folded to the root there.
			Some(layer) => (layer.len().trailing_zeros() as usize, layer),
			None => {
				let layer_depth = self
					.scheme
					.optimal_verify_layer(indices.len(), tree_depth)
					.min(self.layer_cap);
				// One internal layer, folded to the root once and then shared by every climb
				// below.
				let layer = (0..1 << layer_depth)
					.map(|_| self.input_digest("merkle_layer"))
					.collect::<Vec<_>>();
				let builder = self.merkle_subcircuit("layer");
				merkle::verify_layer(&builder, commitment.root, &layer);
				crate::count::event(|| crate::count::Event::Layer { depth: tree_depth, layer_depth });
				(layer_depth, layer)
			}
		};
		let in_group = crate::count::is_in_group();
		crate::count::event(|| crate::count::Event::Openings {
			depth: tree_depth,
			leaf_size: commitment.leaf_size,
			salt_size: commitment.salt_size,
			layer_depth,
			records: indices.len(),
			in_group,
		});

		// Every query then climbs from its own leaf up to that layer.
		// Two climbs are independent, so they share hash cores, which halves what a level costs.
		let mut values = Vec::with_capacity(indices.len() * commitment.leaf_size);
		let (pairs, remainder) = indices.as_chunks::<2>();
		for pair in pairs {
			// The tape carries a leaf and a branch per query, whatever shares a core.
			// A salted leaf is its values followed by its salt; the gadget hashes both.
			let openings = [(); 2].map(|()| {
				self.input_opening(
					(commitment.leaf_size + commitment.salt_size) * UNITS,
					tree_depth - layer_depth,
				)
			});

			// Both leaves hashed, both branches climbed, then each index picks its layer entry.
			let builder = self.merkle_subcircuit("opening");
			let indices = array::from_fn(|q| pair[q].to_wire(&builder));
			merkle::verify_opening_2x(
				&builder,
				indices,
				[&openings[0].0, &openings[1].0],
				layer_depth,
				tree_depth,
				&layer,
				[&openings[0].1, &openings[1].1],
			);
			for (leaf, _) in openings {
				values.extend(self.elems_of_units(&leaf[..commitment.leaf_size * UNITS]));
			}
		}
		// An odd query count leaves the last climb with no partner to share cores with.
		if let [index] = remainder {
			let (leaf, branch) = self.input_opening(
				(commitment.leaf_size + commitment.salt_size) * UNITS,
				tree_depth - layer_depth,
			);

			let builder = self.merkle_subcircuit("opening");
			let index = index.to_wire(&builder);
			merkle::verify_opening(
				&builder,
				index,
				&leaf,
				layer_depth,
				tree_depth,
				&layer,
				&branch,
			);
			values.extend(self.elems_of_units(&leaf[..commitment.leaf_size * UNITS]));
		}
		self.trace_opening(
			&format!(
				"opening of {} queries: leaf {} elements + {} salt, tree depth {tree_depth}, layer depth {layer_depth}",
				indices.len(),
				commitment.leaf_size,
				commitment.salt_size
			),
			census_before,
		);
		Ok(values)
	}

	/// Receives the whole committed vector, checked by rebuilding its tree.
	///
	/// The data arrives in the clear, so there is no path to climb: the tree is rebuilt over it.
	fn recv_committed_vector(
		&mut self,
		commitment: &Commitment,
	) -> Result<Vec<SymbolicElem>, merkle_channel::Error> {
		assert_eq!(commitment.salt_size, 0, "a salted commitment is never opened in full");
		// One leaf's worth of elements per leaf, across every leaf of the tree.
		let len = commitment.leaf_size << commitment.depth;
		let census_before = self.trace_census();
		let data = (0..len * UNITS)
			.map(|_| self.input_element("committed_vector"))
			.collect::<Vec<_>>();

		let builder = self.merkle_subcircuit("vector");
		merkle::verify_vector(&builder, commitment.root, &data, commitment.leaf_size * UNITS);
		crate::count::event(|| crate::count::Event::Vector { depth: commitment.depth, leaf_size: commitment.leaf_size });
		self.trace_opening(
			&format!(
				"whole vector: {len} elements, leaf {} elements, tree depth {}",
				commitment.leaf_size, commitment.depth
			),
			census_before,
		);

		Ok(self.elems_of_units(&data))
	}

	fn set_layer_cap(&mut self, cap: usize) {
		self.layer_cap = cap;
	}

	fn query_groups(&self) -> bool {
		self.groups.is_some()
	}

	/// The cap layer of one tree, read and folded to the root here; the openings are the
	/// groups' (VENDOR.md change 41).
	fn recv_openings_deferred(
		&mut self,
		commitment: &Commitment,
		indices: &[SymbolicWord],
	) -> Result<(), merkle_channel::Error> {
		let layer_depth = self
			.scheme
			.optimal_verify_layer(indices.len(), commitment.depth)
			.min(self.layer_cap);
		let layer = (0..1 << layer_depth)
			.map(|_| self.input_digest("merkle_layer"))
			.collect::<Vec<_>>();
		let builder = self.merkle_subcircuit("layer");
		merkle::verify_layer(&builder, commitment.root, &layer);
		crate::count::event(|| crate::count::Event::Layer { depth: commitment.depth, layer_depth });
		let state = self.groups.as_mut().expect("query groups are on");
		assert!(state.done.is_none(), "one query phase a recording with query groups");
		state.trees.push((commitment.clone(), layer));
		Ok(())
	}

	/// Records the group circuit and the residue's wires it reads (VENDOR.md change 41).
	fn defer_queries(
		&mut self,
		params: &binius_iop::fri::FRIParams<B128>,
		indices: &[SymbolicWord],
		challenges: &[SymbolicElem],
		first_coset: &[SymbolicElem],
	) -> Result<(), merkle_channel::Error> {
		use binius_iop::fri::verify::FRIQueryVerifier;
		let (trees, unit) = {
			let state = self.groups.as_mut().expect("query groups are on");
			assert!(state.done.is_none(), "one query phase a recording with query groups");
			(std::mem::take(&mut state.trees), state.unit)
		};

		// The residue's side: a fresh input wire, asserted equal, for every index and every
		// shared element that is derived here (a challenge is the output of the transcript's
		// gates; a word of the whole system that a group reads must be a committed word).
		let builder = self.shared.builder().subcircuit("query_groups");
		let padded = indices.len().next_multiple_of(unit);
		let index_wires = (0..padded)
			.map(|i| &indices[i.min(indices.len() - 1)])
			.enumerate()
			.map(|(i, index)| {
				let fresh = self.shared.input_wire("group_index");
				builder.assert_eq(format!("index[{i}]"), fresh, index.to_wire(&builder));
				fresh
			})
			.collect::<Vec<_>>();
		let mut shared_wires = trees
			.iter()
			.flat_map(|(_, layer)| layer.iter().flatten().copied())
			.collect::<Vec<_>>();
		for (i, elem) in challenges.iter().chain(first_coset).enumerate() {
			let fresh = self.input_elem("group_shared");
			builder.assert_eq_v(format!("shared[{i}]"), fresh, elem.to_wires(&builder));
			shared_wires.extend(fresh);
		}

		// The group circuit: its own builder, the same verifier code on `unit` queries.
		let group = Rc::new(Shared::new());
		let (group_inout, recorded) = {
			let gb = group.builder();
			let mut group_inout = Vec::with_capacity(unit + shared_wires.len());
			let mut inout = |n: usize| {
				let wires = (0..n).map(|_| gb.add_inout()).collect::<Vec<_>>();
				group_inout.extend_from_slice(&wires);
				wires
			};
			let g_index = inout(unit);
			let g_layers = trees
				.iter()
				.map(|(_, layer)| {
					inout(layer.len() * merkle::DIGEST_WORDS)
						.chunks(merkle::DIGEST_WORDS)
						.map(|chunk| -> Digest { chunk.try_into().expect("a digest's words") })
						.collect::<Vec<_>>()
				})
				.collect::<std::collections::VecDeque<_>>();
			let mut elems = |n: usize| {
				(0..n)
					.map(|_| SymbolicElem::from_wire_slice(&group, &inout(ELEM_WIRES)))
					.collect::<Vec<_>>()
			};
			let g_challenges = elems(challenges.len());
			let g_coset = elems(first_coset.len());
			let no_root: Digest = array::from_fn(|_| gb.add_constant_64(0));
			let commitments = trees
				.iter()
				.map(|(commitment, _)| Commitment { root: no_root, ..commitment.clone() })
				.collect::<Vec<_>>();
			let n_inputs = params.input_oracles().len();
			let mut rounds = commitments[n_inputs..].to_vec();
			while rounds.len() < params.n_oracles() {
				// The terminal commitment: a group never reads it.
				rounds.push(Commitment { root: no_root, leaf_size: 1, salt_size: 0, depth: 0 });
			}
			let mut channel = Self::over(Rc::clone(&group));
			channel.layers_given = Some(g_layers);
			// VENDOR.md change 45: the gadgets of the group's circuit are counted apart.
			let messages = crate::count::n_messages();
			crate::count::event(|| crate::count::Event::Groups { unit, n_queries: indices.len(), places: padded, messages });
			crate::count::in_group(true);
			let verifier = FRIQueryVerifier::new_batch(
				params,
				&commitments[..n_inputs],
				&rounds,
				&g_challenges,
			);
			let g_index = g_index
				.into_iter()
				.map(|wire| SymbolicWord::wire(&group, wire))
				.collect::<Vec<_>>();
			verifier
				.verify_queries(g_index, &g_coset, &mut channel)
				.map_err(|error| match error {
					binius_iop::fri::Error::Channel(error) => error,
					other => panic!("recording a query group: {other}"),
				})?;
			crate::count::in_group(false);
			assert!(
				channel.layers_given.as_ref().is_some_and(|layers| layers.is_empty()),
				"a group opens every tree"
			);
			drop(verifier);
			drop((g_challenges, g_coset, commitments, rounds));
			(group_inout, channel)
		};
		drop(group);
		let recorded = recorded.build();
		self.groups.as_mut().expect("query groups are on").done = Some(QueryGroups {
			recorded,
			n_queries: indices.len(),
			unit,
			index_wires,
			shared_wires,
			group_inout,
		});
		Ok(())
	}
}

#[cfg(test)]
mod tests {
	use binius_transcript::{
		Buf, ProverTranscript,
		fiat_shamir::{Challenger, SpbcsChallenger, sample_bits_reader},
	};
	use sha2::Sha256;

	use super::*;

	/// Every query index the channel hands out is the native one, and fits the width it asked for.
	///
	/// Four sampler bytes are read whatever the width, so a narrow one almost always overflows.
	/// An unmasked draw would then differ from the native value and fail the pin below.
	///
	/// The bound matters on its own.
	/// The FRI code takes it as given, so a wide index could point a query anywhere satisfiable.
	#[test]
	fn a_sampled_index_is_the_native_one_and_fits_its_width() {
		// Widths where the mask drops bits, one that needs no mask, and one that clamps to 32.
		let widths = [1usize, 3, 7, 8, 11, 16, 31, 32, 33];

		let mut native = SpbcsChallenger::default();
		let mut channel = Binius64BuilderChannel::new();

		let expected = widths
			.iter()
			.map(|&bits| sample_bits_reader(native.sampler(), bits))
			.collect::<Vec<_>>();
		let sampled = widths
			.iter()
			.map(|&bits| WordIPVerifierChannel::<B128>::sample_bits(&mut channel, bits))
			.collect::<Vec<_>>();

		// The reference values are in range, so pinning to them is what carries the bound.
		for (&bits, &want) in widths.iter().zip(&expected) {
			let width = bits.min(u32::BITS as usize);
			assert!(
				u64::from(want) < 1u64 << width,
				"the native index must fit the width it was drawn at"
			);
		}

		let pins = {
			let builder = channel.shared.builder();
			sampled
				.iter()
				.zip(&expected)
				.enumerate()
				.map(|(i, (word, &want))| {
					let claimed = builder.add_inout();
					builder.assert_eq(format!("index[{i}]"), word.to_wire(builder), claimed);
					(claimed, want)
				})
				.collect::<Vec<_>>()
		};

		// Every symbolic value must be dropped before the circuit is built.
		drop(sampled);
		let recorded = channel.build();
		assert!(
			recorded.inputs.is_empty(),
			"a derived index records nothing for a replay to fill: {:?}",
			recorded.inputs
		);

		let mut w = recorded.circuit.new_witness_filler();
		for (claimed, want) in pins {
			w[claimed] = Word(u64::from(want));
		}
		recorded.circuit.populate_wire_witness(&mut w).unwrap();
	}

	/// Draws a challenge, two query indices, then a second challenge, on both channels.
	///
	/// A bit sample reads from the same buffer a challenge reads from.
	/// A channel that skipped the gadget for one would hand the next challenge spent bytes.
	///
	/// The index itself is still unconstrained, which is why only the challenges are pinned.
	#[test]
	fn a_challenge_after_a_bit_sample_matches_the_native_challenger() {
		let mut native = SpbcsChallenger::default();
		let mut channel = Binius64BuilderChannel::new();

		// The widths are arbitrary, but 11 and 5 are not multiples of eight, so the mask is live.
		// A 128-bit challenge deserializes from sixteen little-endian sampler bytes.
		let draw = |native: &mut SpbcsChallenger| {
			let mut bytes = [0u8; 8 * ELEM_WIRES];
			native.sampler().copy_to_slice(&mut bytes);
			let words: [u64; ELEM_WIRES] = array::from_fn(|i| {
				u64::from_le_bytes(bytes[8 * i..8 * i + 8].try_into().expect("eight bytes"))
			});
			binius_field::arch::challenge_from_words(&words)
		};
		let first = draw(&mut native);
		sample_bits_reader(native.sampler(), 11);
		sample_bits_reader(native.sampler(), 5);
		let second = draw(&mut native);

		let one = IPVerifierChannel::<B128>::sample(&mut channel);
		WordIPVerifierChannel::<B128>::sample_bits(&mut channel, 11);
		WordIPVerifierChannel::<B128>::sample_bits(&mut channel, 5);
		let two = IPVerifierChannel::<B128>::sample(&mut channel);

		// Each challenge is pinned to a public wire carrying the native value.
		// A divergence then fails witness population rather than a Rust comparison.
		let pins = {
			let builder = channel.shared.builder();
			[(one, first), (two, second)]
				.iter()
				.enumerate()
				.map(|(i, (elem, want))| {
					let wires = elem.to_wires(builder);
					let claimed: ElemWires = array::from_fn(|_| builder.add_inout());
					builder.assert_eq_v(format!("challenge[{i}]"), wires, claimed);
					(claimed, *want)
				})
				.collect::<Vec<_>>()
		};

		// Every symbolic value must be dropped before the circuit is built.
		let recorded = channel.build();
		let mut w = recorded.circuit.new_witness_filler();
		for (claimed, want) in pins {
			for (wire, word) in claimed.iter().zip(crate::symbolic::elem_words(want)) {
				w[*wire] = Word(word);
			}
		}
		// The discarded index draws are the only recorded inputs, and nothing reads their values.
		for input in &recorded.inputs {
			w[input.wire] = Word::ZERO;
		}
		recorded.circuit.populate_wire_witness(&mut w).unwrap();
	}

	/// A grind moves the Fiat-Shamir state exactly as far as the native one does.
	///
	/// The nonce is absorbed, and the requested bits are then sampled.
	/// A channel that skipped either would hand the next challenge different bytes.
	/// Pinning that challenge is what catches it.
	#[test]
	fn a_challenge_after_a_grind_matches_the_native_challenger() {
		// Eight bits is a search of about 256 trials, which is instant and still a real one.
		const BITS: usize = 8;

		// The native round trip: the prover searches, the verifier checks, then both draw.
		let mut prover = ProverTranscript::new(SpbcsChallenger::default());
		let nonce = prover.grind(BITS);
		let mut native = prover.into_verifier();
		native
			.verify_grind(BITS)
			.expect("the nonce the search returned meets its own difficulty");
		let want = IPVerifierChannel::<B128>::sample(&mut native);

		// The same two steps over the builder, where the nonce is a wire rather than a value.
		let mut channel = Binius64BuilderChannel::new();
		GrindingVerifierChannel::verify_grind(&mut channel, BITS)
			.expect("recording a grind cannot fail");
		let challenge = IPVerifierChannel::<B128>::sample(&mut channel);

		// The challenge is pinned to a public wire carrying the native value.
		// A divergence then fails witness population rather than a Rust comparison.
		let claimed = {
			let builder = channel.shared.builder();
			let wires = challenge.to_wires(builder);
			let claimed: ElemWires = array::from_fn(|_| builder.add_inout());
			builder.assert_eq_v("challenge", wires, claimed);
			claimed
		};

		drop(challenge);
		let recorded = channel.build();

		// The nonce is the one thing a replay supplies here.
		let inputs = recorded
			.inputs
			.iter()
			.map(|input| input.kind)
			.collect::<Vec<_>>();
		assert_eq!(inputs, ["grind_nonce"]);

		let fill = |nonce: u64| {
			let mut w = recorded.circuit.new_witness_filler();
			w[recorded.inputs[0].wire] = Word(nonce);
			for (wire, word) in claimed.iter().zip(crate::symbolic::elem_words(want)) {
				w[*wire] = Word(word);
			}
			recorded.circuit.populate_wire_witness(&mut w)
		};

		fill(nonce).expect("the ground nonce must satisfy the assertion and reach the challenge");
		// One away from the landing nonce lands on zero once in 2^BITS, so this is the check.
		fill(nonce + 1)
			.expect_err("a nonce that met no difficulty must leave the circuit unsatisfied");
	}

	/// Zero difficulty is not a grind, so it touches neither the tape nor the challenger.
	#[test]
	fn a_zero_difficulty_grind_records_nothing() {
		let mut plain = Binius64BuilderChannel::new();
		let mut ground = Binius64BuilderChannel::new();
		GrindingVerifierChannel::verify_grind(&mut ground, 0).expect("zero difficulty cannot fail");

		// Two channels that have done the same amount of nothing must draw the same challenge.
		let plain_wires =
			IPVerifierChannel::<B128>::sample(&mut plain).to_wires(plain.shared.builder());
		let ground_wires =
			IPVerifierChannel::<B128>::sample(&mut ground).to_wires(ground.shared.builder());
		assert_eq!(plain_wires, ground_wires);

		// And no wire was allocated for a nonce that was never read.
		assert!(ground.build().inputs.is_empty());
	}
}
