// Copyright 2026 The Binius Developers

//! The circuit that verifies a Binius64 proof, built once per inner shape.
//!
//! ```text
//!   inner shape      ->  build    ->  circuit
//!   circuit + proof  ->  witness  ->  values that satisfy it
//! ```
//!
//! A shape is everything the protocol fixes before any proof exists: the constraint system, the
//! FRI parameters, the oracle specs. No length in the protocol depends on a received value, so
//! one circuit verifies every proof of that shape.
//!
//! [`RecursiveCircuit::build`] therefore reads a [`Verifier`] and never a proof.
//! A proof is needed only to fill a witness.
//!
//! # Going deeper
//!
//! What `build` returns is an ordinary circuit, so it has an ordinary [`Verifier`].
//! Building again over that verifier is one level deeper.
//!
//! ```text
//!   Verifier(inner) -> build -> circuit_1 -> Verifier(circuit_1) -> build -> circuit_2
//! ```
//!
//! What a level costs depends on how it settles the inner wiring claim.
//!
//! Evaluating the claim as constraints walks every inner constraint.
//! A level then costs about fifteen times the level below, and the tower diverges.
//!
//! Putting the claim on public wires instead leaves it unchecked.
//! The claim is logarithmic in the inner system, so the cost proportional to it disappears.
//! A level then costs under six times the level below.
//!
//! Deferring moves work rather than removing it.
//! Whoever holds the outer proof owes the check.
//! Nothing anywhere verifies the claim unless that check runs.

use std::iter;

use binius_core::{constraint_system::ValueVec, word::Word};
use binius_field::arch::ChallengeField as B128;
use binius_frontend::{Circuit, PopulateError, Wire, WitnessFiller};
use binius_hash::StdHashSuite;
use binius_ip::channel::WordIPVerifierChannel;
use binius_transcript::VerifierTranscript;
use binius_verifier::{Verifier, config::StdChallenger, protocols::shift::DeferredWiringClaim};

use crate::{Binius64BuilderChannel, Recorded, WitnessFillerChannel};

/// Why a recursive circuit could not be built, or its witness could not be filled.
#[derive(Debug, thiserror::Error)]
pub enum Error {
	/// The statement handed to [`RecursiveCircuit::witness`] is the wrong length.
	#[error("the inner statement holds {expected} words, and {actual} were supplied")]
	StatementLength {
		/// The inner constraint system's inout count.
		expected: usize,
		/// What the caller supplied.
		actual: usize,
	},

	/// Running the verifier over a recursion channel failed.
	#[error("verifier error: {0}")]
	Verifier(#[from] binius_verifier::Error),

	/// The oracle layer rejected the run.
	#[error("IOP channel error: {0}")]
	IOPChannel(#[from] binius_iop::channel::Error),

	/// The replayed values leave the recorded circuit unsatisfied.
	#[error("the recorded circuit is not satisfied by the replayed witness")]
	Unsatisfied(PopulateError),

	/// The zero-knowledge wrapper's own verifier rejected the run (Yugen local change).
	#[error("wrapper verifier error: {0}")]
	Outer(String),

	/// A claim was asked for from a circuit that checks the claim in-circuit.
	#[error("this circuit discharges the wiring claim in-circuit, so nothing is left to check")]
	NothingDeferred,
}

/// What a recursive circuit does with the inner proof's wiring claim.
///
/// The claim says the wiring multilinear evaluates to a stated value.
/// Discharging it means evaluating that multilinear.
/// That reads every operand term of the inner system.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Discharge {
	/// Evaluate the claim as constraints, inside the circuit.
	///
	/// Self-contained: an outer proof needs nothing checked beside it.
	/// The cost tracks the inner system, so a tower of these cannot close.
	#[default]
	InCircuit,

	/// Put the claim on public wires and leave it unchecked.
	///
	/// The claim is logarithmic in the inner system, so this is the cheap half of the trade.
	/// It is only sound if someone settles the claim afterwards.
	Deferred,
}

/// A Binius64 circuit that verifies Binius64 proofs of one inner shape.
///
/// The inner statement is the circuit's public interface. Whoever checks an outer proof reads
/// which statement was verified, rather than trusting whoever filled the witness.
///
/// The shape is owned rather than borrowed, so a witness cannot be filled against a verifier
/// that differs from the one the circuit was recorded from.
pub struct RecursiveCircuit {
	/// The inner shape this circuit verifies.
	///
	/// Held because filling a witness replays the same verifier that built the circuit.
	/// A different one would visit different operations and desync the wire cursor.
	verifier: Verifier<StdHashSuite>,

	/// The compiled circuit, and the wires a witness must supply.
	recorded: Recorded,

	/// One public wire per inner statement word.
	///
	/// Each is constrained to equal the word the verifier read, so the two cannot disagree.
	statement: Vec<Wire>,

	/// The wiring claim this circuit exported, when it exported one.
	///
	/// Absent when the circuit checked the claim as constraints instead.
	deferred: Option<Deferred>,
}

/// A wiring claim a recursive circuit exported rather than checked.
struct Deferred {
	/// The inout wires carrying the claim: two per element, low half then high half.
	///
	/// The claim's inputs come first, in the order the wiring multilinear reads them.
	/// The claimed evaluation is the last element.
	wires: Vec<Wire>,
}

impl RecursiveCircuit {
	/// Records `verifier`'s run as a circuit that verifies any proof of its shape.
	///
	/// The whole inner statement is bound to public inputs. A caller wanting to expose only part
	/// of it drives [`Binius64BuilderChannel`] directly and chooses what to
	/// [`bind_public`](Binius64BuilderChannel::bind_public).
	///
	/// [`Verifier`] is [`Clone`], so a caller still needing the shape elsewhere clones it here
	/// rather than paying for a clone this constructor does not need.
	///
	/// # Errors
	///
	/// Returns [`Error::Verifier`] when the shape itself is unsatisfiable, which a build-time
	/// constant assertion decides before any proof exists.
	pub fn build(verifier: Verifier<StdHashSuite>) -> Result<Self, Error> {
		Self::build_with(verifier, Discharge::InCircuit)
	}

	/// Records the verifier's run, settling the inner wiring claim the way the caller asks.
	///
	/// The two settlements differ in cost and in what they oblige.
	///
	/// # Errors
	///
	/// Returns an error when the shape itself is unsatisfiable.
	pub fn build_with(
		verifier: Verifier<StdHashSuite>,
		discharge: Discharge,
	) -> Result<Self, Error> {
		let mut channel = verifier
			.iop_compiler()
			.create_channel(Binius64BuilderChannel::new());

		// Invariant: on this channel `observe_words` reads the length and never the values.
		//
		// It allocates one witness wire per word and absorbs those wires, so the statement
		// enters as circuit input rather than as a constant. That is what keeps one circuit good
		// for every proof of this shape, and it is why a placeholder is sound here.
		let n_inout = verifier.constraint_system().n_inout;
		let statement = channel.observe_words(&vec![Word::ZERO; n_inout]);

		// The verifier's own arithmetic becomes constraints, down to every assertion along the way.
		let claim = verifier.iop_verifier().verify(&statement, &mut channel)?;

		// Invariant: the wiring claim is the only cost that tracks the inner system's size.
		//
		// So it is the only part of the replay worth a choice.
		let exported = match discharge {
			Discharge::InCircuit => {
				claim
					.check_symbolic(&mut channel)
					.map_err(binius_verifier::Error::from)?;
				None
			}
			Discharge::Deferred => Some(claim.defer()),
		};

		let mut builder_channel = channel.finish()?;

		// The inner statement is bound first.
		//
		//     outer statement:  [ inner statement | exported claim ]
		//
		// Settling the claim later reads that layout back.
		let statement = builder_channel.bind_public(statement);
		let deferred = exported.map(|claim| {
			let DeferredWiringClaim { inputs, claimed } = claim;
			let elems = inputs
				.into_iter()
				.chain(iter::once(claimed))
				.collect::<Vec<_>>();
			Deferred {
				wires: builder_channel.bind_public_elems(&elems),
			}
		});

		Ok(Self {
			verifier,
			recorded: builder_channel.build(),
			statement,
			deferred,
		})
	}

	/// The compiled circuit.
	pub const fn circuit(&self) -> &Circuit {
		&self.recorded.circuit
	}

	/// The inner shape this circuit verifies.
	pub const fn inner(&self) -> &Verifier<StdHashSuite> {
		&self.verifier
	}

	/// The public wires carrying the inner statement, in inout order.
	pub fn statement(&self) -> &[Wire] {
		&self.statement
	}

	/// The inout wires carrying the exported wiring claim.
	///
	/// Absent when the circuit checked the claim as constraints instead.
	///
	/// Two wires per element, low half then high half.
	/// The claim's inputs come first and the claimed evaluation is last.
	pub fn deferred_wires(&self) -> Option<&[Wire]> {
		self.deferred.as_ref().map(|d| d.wires.as_slice())
	}

	/// Settles the wiring claim this circuit exported, reading it off the outer statement.
	///
	/// This is the check a deferred circuit skipped.
	/// **Without it the outer proof attests to less than a verification.**
	/// The inner proof's wiring constraint is then checked nowhere, by nobody.
	///
	/// The argument is the outer proof's public values.
	/// The inner statement occupies its front, and the claim follows.
	///
	/// The cost is one native evaluation of the inner wiring multilinear.
	/// That is ordinary work outside a circuit.
	/// It is paid once, however many levels deferred into it.
	///
	/// # Errors
	///
	/// Returns an error when the circuit checked the claim in-circuit.
	///
	/// Returns an error when the values are not this circuit's statement.
	///
	/// Returns an error when the claim does not hold.
	pub fn check_deferred(&self, outer_inout: &[Word]) -> Result<(), Error> {
		let Some(deferred) = &self.deferred else {
			return Err(Error::NothingDeferred);
		};

		// The claim sits behind the inner statement, so the two lengths together fix the layout.
		//
		// A mismatch means the caller handed over some other circuit's statement.
		let expected = self.statement.len() + deferred.wires.len();
		if outer_inout.len() != expected {
			return Err(Error::StatementLength {
				expected,
				actual: outer_inout.len(),
			});
		}

		// Each element is the low-half, high-half pair the binding placed.
		//
		// They arrive in the order the wiring multilinear reads its input.
		// The claimed evaluation is the last of them.
		let (pairs, _) = outer_inout[self.statement.len()..].as_chunks::<{ crate::symbolic::ELEM_WIRES }>();
		let elems = pairs
			.iter()
			.map(|pair| crate::symbolic::elem_of_words(pair))
			.collect::<Vec<_>>();
		let (inputs, claimed) = elems
			.split_last()
			.map(|(claimed, inputs)| (inputs.to_vec(), *claimed))
			.expect("a bound claim holds at least its claimed evaluation");

		let claim = DeferredWiringClaim { inputs, claimed };
		claim
			.check(self.verifier.iop_verifier().wiring())
			.map_err(binius_verifier::Error::from)?;
		Ok(())
	}

	/// Verifies an outer proof of this circuit, settling everything it defers.
	///
	/// This is the safe way to check an outer proof.
	/// It exists because the unsafe way is otherwise shorter.
	///
	/// A deferred claim makes the proof alone attest to less than a verification.
	/// Nothing about the proof says so.
	///
	/// ```text
	///   the outer proof verifies  +  the claim holds  =  the inner statement really was proved
	/// ```
	///
	/// The verifier passed in must be one for this circuit.
	/// A different system would check a different proof.
	///
	/// # Errors
	///
	/// Returns an error when the outer proof does not verify.
	///
	/// Returns an error when the deferred claim does not hold.
	pub fn verify_outer(
		&self,
		outer: &Verifier<StdHashSuite>,
		inout: &[Word],
		proof: Vec<u8>,
	) -> Result<(), Error> {
		let mut transcript = VerifierTranscript::new(StdChallenger::default(), proof);
		outer.verify(inout, &mut transcript)?;
		transcript
			.finalize()
			.map_err(binius_verifier::Error::from)?;

		// An in-circuit discharge already checked the claim as constraints.
		//
		// So there is nothing left to settle, and nothing to complain about.
		if self.deferred.is_some() {
			self.check_deferred(inout)?;
		}
		Ok(())
	}

	/// The compiled circuit, and the inventory of wires a witness supplies.
	///
	/// The inventory names the operation that allocated each wire, so it reads as a breakdown of
	/// what the proof had to carry.
	pub const fn recorded(&self) -> &Recorded {
		&self.recorded
	}

	/// Fills the witness that satisfies this circuit for one inner proof.
	///
	/// `inout` lands twice: on the public wires an outer proof exposes, and on the wires the
	/// replay fills. The binding [`build`](Self::build) emitted constrains the two equal, so a
	/// caller cannot claim one statement while verifying a proof of another.
	///
	/// # Errors
	///
	/// Returns [`Error::StatementLength`] when `inout` is not the inner statement's length.
	///
	/// Returns [`Error::Verifier`] when the transcript does not carry a well-formed proof.
	///
	/// Returns [`Error::Unsatisfied`] when the replayed values leave the circuit unsatisfied,
	/// which is where tampered proof data lands.
	pub fn witness(&self, inout: &[Word], proof: Vec<u8>) -> Result<ValueVec, Error> {
		let mut filler = self.fill(inout, proof)?;

		self.recorded
			.circuit
			.populate_wire_witness(&mut filler)
			.map_err(Error::Unsatisfied)?;

		Ok(filler.into_value_vec())
	}

	/// Replays the proof into a filler, and hands it back before the circuit checks it.
	///
	/// Ordinary use wants [`witness`](Self::witness), which checks. This is the seam for a caller
	/// that must read or perturb what the replay wrote first — a test pinning which constraint
	/// rejects a tampered proof, say.
	///
	/// What comes back is filled, not checked. A caller owes it
	/// [`populate_wire_witness`](Circuit::populate_wire_witness) before the values mean anything:
	/// that call is what derives every internal wire and decides whether the circuit holds.
	///
	/// # Errors
	///
	/// As [`witness`](Self::witness), minus [`Error::Unsatisfied`], which only the check reaches.
	pub fn fill(&self, inout: &[Word], proof: Vec<u8>) -> Result<WitnessFiller<'_>, Error> {
		if inout.len() != self.statement.len() {
			return Err(Error::StatementLength {
				expected: self.statement.len(),
				actual: inout.len(),
			});
		}

		let mut filler = self.recorded.circuit.new_witness_filler();

		// The public half of every binding is supplied by whoever checks the outer proof.
		for (&wire, &word) in iter::zip(&self.statement, inout) {
			filler[wire] = word;
		}

		self.replay(inout, proof, &mut filler)?;

		Ok(filler)
	}

	/// Runs the verifier over the real transcript, writing what it reads into the recorded wires.
	///
	/// The build and this replay reach the same operations in the same order, so one cursor pairs
	/// what the replay saw with the wire the build allocated for it.
	fn replay(
		&self,
		inout: &[Word],
		proof: Vec<u8>,
		filler: &mut WitnessFiller<'_>,
	) -> Result<(), Error> {
		let mut transcript = VerifierTranscript::new(StdChallenger::default(), proof);
		let filler_channel = WitnessFillerChannel::<_, StdChallenger, StdHashSuite>::new(
			&mut transcript,
			filler,
			self.recorded.inputs.clone(),
		);

		let mut channel = self.verifier.iop_compiler().create_channel(filler_channel);

		let statement = channel.observe_words(inout);
		let claim = self
			.verifier
			.iop_verifier()
			.verify(&statement, &mut channel)?;

		// This channel carries values, so the same claim comes back concrete here.
		//
		// Those values are what the bound public wires need.
		// The build's equality then pins them against the wires the circuit derived.
		//
		// Asserting is a no-op on this channel, so mirroring the in-circuit check costs nothing.
		let exported = match self.deferred {
			None => {
				claim
					.check_symbolic(&mut channel)
					.map_err(binius_verifier::Error::from)?;
				None
			}
			Some(_) => Some(claim.defer()),
		};

		// Checks the replay consumed exactly the wires the build recorded, no more and no fewer.
		// This also ends the channel's borrow of the filler, so the claim can be written below.
		channel.finish()?.finish();

		if let (Some(deferred), Some(claim)) = (&self.deferred, exported) {
			let words = claim
				.inputs
				.iter()
				.chain(iter::once(&claim.claimed))
				.flat_map(|elem| crate::symbolic::elem_words(*elem));
			for (&wire, word) in iter::zip(&deferred.wires, words) {
				filler[wire] = Word(word);
			}
		}

		Ok(())
	}
}

// Yugen local addition (VENDOR.md change 12): one transparent verification as a slot of a larger
// circuit, with the message (`observe_message`) the proof was made under as a circuit constant.

/// One transparent verification recorded into a circuit under construction.
pub struct PlainRecording {
	channel: Binius64BuilderChannel,
	statement: Vec<crate::SymbolicWord>,
	claim: Vec<crate::SymbolicElem>,
	inputs: std::ops::Range<usize>,
}

/// What a witness replay needs to fill one recorded transparent verification, and the public
/// wires of its deferred wiring claim.
pub struct PlainSlot {
	inputs: std::ops::Range<usize>,
	deferred: Vec<Wire>,
}

impl PlainRecording {
	/// Records `verifier`'s run over wires of `shared`'s builder, the wiring claim deferred.
	/// `message` is bound first, as a constant: a proof under another message derives other
	/// challenges in circuit.
	pub fn record(
		shared: std::rc::Rc<crate::Shared>,
		verifier: &Verifier<StdHashSuite>,
		message: Option<&[u8]>,
	) -> Result<Self, Error> {
		Self::record_with(shared, verifier, message, None)
	}

	/// [`Self::record`]; with `groups` (queries a group) the FRI query phase is recorded as query groups
	/// (VENDOR.md change 41): [`Self::take_query_groups`] returns the group circuit, and the
	/// replay is [`PlainSlot::fill_groups`].
	pub fn record_with(
		shared: std::rc::Rc<crate::Shared>,
		verifier: &Verifier<StdHashSuite>,
		message: Option<&[u8]>,
		groups: Option<usize>,
	) -> Result<Self, Error> {
		match message {
			Some(message) => Self::record_with_parts(shared, verifier, Some(&[crate::StatementPart::Const(message)]), groups),
			None => Self::record_with_parts(shared, verifier, None, groups),
		}
	}

	/// [`Self::record_with`] with the bound message in parts, some of them on wires (VENDOR.md
	/// change 44). The replay ([`PlainSlot::fill`], [`PlainSlot::fill_groups`]) takes the
	/// message as bytes, as before: the caller fills the wires with the same bytes.
	pub fn record_with_parts(
		shared: std::rc::Rc<crate::Shared>,
		verifier: &Verifier<StdHashSuite>,
		message: Option<&[crate::StatementPart<'_>]>,
		groups: Option<usize>,
	) -> Result<Self, Error> {
		use binius_hash::HashSuite;
		use digest::Digest;
		let first_input = shared.inputs().len();
		let mut merkle_channel = match message {
			Some(parts) => Binius64BuilderChannel::over_statement_parts(shared, parts),
			None => Binius64BuilderChannel::over(shared),
		};
		if let Some(unit) = groups {
			merkle_channel.record_query_groups_of(unit);
		}
		let mut channel = verifier.iop_compiler().create_channel(merkle_channel);
		let n_inout = verifier.constraint_system().n_inout;
		let statement = channel.observe_words(&vec![Word::ZERO; n_inout]);
		let claim = verifier.iop_verifier().verify(&statement, &mut channel)?;
		let DeferredWiringClaim { inputs, claimed } = claim.defer();
		let claim = inputs.into_iter().chain(iter::once(claimed)).collect();
		let channel = channel.finish()?;
		let inputs = first_input..channel.shared().inputs().len();
		Ok(Self {
			channel,
			statement,
			claim,
			inputs,
		})
	}

	/// The query groups of a recording made with `groups` (VENDOR.md change 41).
	pub fn take_query_groups(&mut self) -> Option<crate::QueryGroups> {
		self.channel.take_query_groups()
	}

	/// The verified statement as wires, in inout order.
	pub fn statement_wires(&self) -> Vec<Wire> {
		let shared = self.channel.shared();
		self.statement
			.iter()
			.map(|word| word.clone().to_wire(shared.builder()))
			.collect()
	}

	/// Ends the recording; the wiring claim is bound to fresh public wires.
	pub fn finish(self) -> (PlainSlot, std::rc::Rc<crate::Shared>) {
		let Self {
			mut channel,
			statement,
			claim,
			inputs,
		} = self;
		drop(statement);
		let deferred = channel.bind_public_elems(&claim);
		(PlainSlot { inputs, deferred }, channel.into_shared())
	}
}

impl PlainSlot {
	pub fn n_deferred_words(&self) -> usize {
		self.deferred.len()
	}

	/// Replays one proof into `filler` (see `ZkSlot::fill`).
	pub fn fill(
		&self,
		verifier: &Verifier<StdHashSuite>,
		message: Option<&[u8]>,
		inventory: &[crate::shared::Input],
		filler: &mut WitnessFiller<'_>,
		inout: &[Word],
		proof: Vec<u8>,
	) -> Result<(), Error> {
		self.fill_with(verifier, message, inventory, filler, inout, proof, None).map(|_| ())
	}

	/// [`Self::fill`] for a recording with query groups (VENDOR.md change 41): fills the
	/// residue and returns the openings the groups' witnesses are made of
	/// (`QueryGroups::witness`, after the residue's wire witness is populated).
	pub fn fill_groups(
		&self,
		verifier: &Verifier<StdHashSuite>,
		message: Option<&[u8]>,
		inventory: &[crate::shared::Input],
		filler: &mut WitnessFiller<'_>,
		inout: &[Word],
		proof: Vec<u8>,
		unit: usize,
	) -> Result<crate::GroupFill, Error> {
		Ok(self
			.fill_with(verifier, message, inventory, filler, inout, proof, Some(unit))?
			.expect("the replay kept the groups' openings"))
	}

	#[allow(clippy::too_many_arguments)]
	fn fill_with(
		&self,
		verifier: &Verifier<StdHashSuite>,
		message: Option<&[u8]>,
		inventory: &[crate::shared::Input],
		filler: &mut WitnessFiller<'_>,
		inout: &[Word],
		proof: Vec<u8>,
		groups: Option<usize>,
	) -> Result<Option<crate::GroupFill>, Error> {
		let mut transcript = VerifierTranscript::new(StdChallenger::default(), proof);
		// Yugen (VENDOR.md change 31): the proof opens with its salt.
		let salt = match message {
			Some(message) => Some(transcript.bind_statement(message).map_err(|e| Error::Verifier(binius_verifier::Error::Transcript(e)))?),
			None => None,
		};
		let mut filler_channel = WitnessFillerChannel::<_, StdChallenger, StdHashSuite>::new(
				&mut transcript,
				&mut *filler,
				inventory[self.inputs.clone()].to_vec(),
			);
			if let Some(salt) = &salt {
				filler_channel.fill_proof_salt(salt);
			}
			if let Some(unit) = groups {
				filler_channel.fill_query_groups(unit);
			}
		let mut channel = verifier.iop_compiler().create_channel(filler_channel);
		let statement = channel.observe_words(inout);
		let claim = verifier.iop_verifier().verify(&statement, &mut channel)?.defer();
		let mut filler_channel = channel.finish()?;
		let group_fill = filler_channel.take_group_fill();
		filler_channel.finish();
		let words = claim
			.inputs
			.iter()
			.chain(iter::once(&claim.claimed))
			.flat_map(|elem| crate::symbolic::elem_words(*elem));
		for (&wire, word) in iter::zip(&self.deferred, words) {
			filler[wire] = Word(word);
		}
		Ok(group_fill)
	}

	/// Checks the deferred wiring claim, given as the words of its public wires.
	pub fn check_deferred(
		&self,
		verifier: &Verifier<StdHashSuite>,
		claim_words: &[Word],
	) -> Result<(), Error> {
		if claim_words.len() != self.deferred.len() {
			return Err(Error::StatementLength {
				expected: self.deferred.len(),
				actual: claim_words.len(),
			});
		}
		let (pairs, _) = claim_words.as_chunks::<{ crate::symbolic::ELEM_WIRES }>();
		let elems = pairs
			.iter()
			.map(|pair| crate::symbolic::elem_of_words(pair))
			.collect::<Vec<_>>();
		let (claimed, inputs) = elems.split_last().expect("a claim holds its evaluation");
		DeferredWiringClaim {
			inputs: inputs.to_vec(),
			claimed: *claimed,
		}
		.check(verifier.iop_verifier().wiring())
		.map_err(binius_verifier::Error::from)?;
		Ok(())
	}
}
