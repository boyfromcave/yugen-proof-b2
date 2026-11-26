// Copyright 2026 The Ycash developers
// Yugen local change (VENDOR.md change 31): this file replaces the pin's in-circuit
// `HasherChallenger<Sha256>` gadget by the spBCS transcript.

//! The spBCS transcript of proof system B, in circuit: the gadget that reproduces
//! `binius_transcript::fiat_shamir::SpbcsChallenger` bit for bit (that module states the
//! transcript; `yugen-proofs/docs/qrom-compilation.md` section 2 specifies it).
//!
//! - One running SHA-256 absorbs `0x20 || label || s || BE32(len) || statement || items`.
//!   Completed blocks are compressed in pairs on one two-lane core.
//! - At a verifier message the running state is copied, padded and compressed (one or two
//!   compressions on the copy; the running state goes on): the key `u`.
//! - The stream is `SHAKE256(0x23 || u || s)`, one Keccak-f for the first 136 bytes and one
//!   for every further 136, or, with the cargo feature `stream-sha256-ctr`, 32 bytes a block
//!   from `SHA-256(0x23 || u || s || ctr)` (two compressions a block).
//! - The stream's first 32 bytes are absorbed back as the item of the verifier message.
//! - Challenges are read from the stream from byte 0: a field element as eight bytes a wire,
//!   an index as four bytes cut to its width. Reading is shifts and exclusive-ors only.

use std::{array, mem};

use binius_circuits::{
	bytes::swap_bytes_32,
	keccak::permutation::keccak_f1600,
	sha256::{State, sha256_compress, sha256_compress_2x_seq},
	util::clear_high_bits,
};
use binius_core::word::Word;
use binius_frontend::{CircuitBuilder, Wire};
use binius_transcript::fiat_shamir::{
	StreamKind,
	spbcs::{LABEL, TAG_KEY, TAG_STREAM},
};

/// Bytes in one SHA-256 block.
const BLOCK_BYTES: usize = 64;
/// 32-bit message words in one SHA-256 block.
const BLOCK_WORDS: usize = BLOCK_BYTES / 4;
/// 64-bit wires of the proof salt.
pub const SALT_WIRES: usize = binius_transcript::fiat_shamir::spbcs::SALT_BYTES / 8;
/// Bytes of SHAKE256's rate.
const RATE_LANES: usize = 17;

/// A SHA-256 computation over bytes that arrive piecewise, big-endian in 32-bit words.
#[derive(Clone)]
struct Absorber {
	builder: CircuitBuilder,
	state: State,
	/// A completed block waiting for its partner.
	pending: Option<[Wire; BLOCK_WORDS]>,
	/// The block being filled; every word clean above bit 31.
	block: [Wire; BLOCK_WORDS],
	/// Bytes absorbed so far.
	absorbed: usize,
}

impl Absorber {
	fn new(builder: &CircuitBuilder) -> Self {
		Self {
			builder: builder.clone(),
			state: State::iv(builder),
			pending: None,
			block: [builder.add_constant(Word::ZERO); BLOCK_WORDS],
			absorbed: 0,
		}
	}

	/// Bytes already in the current 32-bit word.
	const fn offset(&self) -> usize {
		self.absorbed % 4
	}

	/// XORs a value already positioned inside the current word and advances `n` bytes.
	fn place(&mut self, placed: Wire, n: usize) {
		let slot = self.absorbed % BLOCK_BYTES / 4;
		self.block[slot] = self.builder.bxor(self.block[slot], placed);
		self.absorbed += n;
		if self.absorbed.is_multiple_of(BLOCK_BYTES) {
			let fresh = [self.builder.add_constant(Word::ZERO); BLOCK_WORDS];
			let block = mem::replace(&mut self.block, fresh);
			match self.pending.take() {
				None => self.pending = Some(block),
				Some(first) => {
					self.state = sha256_compress_2x_seq(
						&self.builder.subcircuit("compress"),
						self.state,
						[first, block],
					);
				}
			}
		}
	}

	/// Four bytes, given big-endian in the low half of a wire that is clean above bit 31, at
	/// any byte offset: shifts and exclusive-ors only.
	fn absorb_be32(&mut self, word: Wire) {
		let r = self.offset();
		if r == 0 {
			self.place(word, 4);
			return;
		}
		let b = self.builder.clone();
		// The first 4 - r bytes finish the current word; the last r bytes open the next.
		self.place(b.shr(word, 8 * r as u32), 4 - r);
		self.place(clear_high_bits(&b, b.shl(word, 8 * (4 - r) as u32), 32), r);
	}

	/// Eight bytes, little-endian in one wire (the tape's word order).
	fn absorb_le64(&mut self, word: Wire) {
		let b = self.builder.clone();
		let swapped = swap_bytes_32(&b, word);
		self.absorb_be32(clear_high_bits(&b, swapped, 32));
		self.absorb_be32(b.shr(swapped, 32));
	}

	fn absorb_const(&mut self, bytes: &[u8]) {
		for &byte in bytes {
			let shift = 8 * (3 - self.offset()) as u32;
			let placed = self.builder.add_constant_64((byte as u64) << shift);
			self.place(placed, 1);
		}
	}

	/// One byte in the low eight bits of a wire that is clean above them.
	fn absorb_byte(&mut self, byte: Wire) {
		let shift = 8 * (3 - self.offset()) as u32;
		let placed = self.builder.shl(byte, shift);
		self.place(placed, 1);
	}

	/// The digest of everything absorbed, as eight big-endian words clean above bit 31. The
	/// absorber itself goes on: only a block that was waiting for its partner is compressed
	/// into the running state; the padding is compressed on a copy.
	fn digest(&mut self) -> [Wire; 8] {
		if let Some(block) = self.pending.take() {
			self.state =
				sha256_compress(&self.builder.subcircuit("compress"), self.state, block);
		}
		let mut tail = self.clone();
		let bit_len = (self.absorbed as u64) * 8;
		tail.absorb_const(&[0x80]);
		while tail.absorbed % BLOCK_BYTES != BLOCK_BYTES - 8 {
			tail.absorb_const(&[0]);
		}
		tail.absorb_const(&bit_len.to_be_bytes());
		// The padding closed one block (held as pending) or two (already compressed as a pair).
		if let Some(block) = tail.pending.take() {
			tail.state =
				sha256_compress(&tail.builder.subcircuit("compress"), tail.state, block);
		}
		array::from_fn(|i| clear_high_bits(&self.builder, tail.state.0[i], 32))
	}
}

/// Four little-endian 64-bit wires holding the 32 bytes of a SHA-256 digest given as eight
/// big-endian words.
fn digest_le_lanes(builder: &CircuitBuilder, digest: &[Wire; 8]) -> [Wire; 4] {
	array::from_fn(|j| {
		let packed = builder.bxor(digest[2 * j], builder.shl(digest[2 * j + 1], 32));
		swap_bytes_32(builder, packed)
	})
}

/// One verifier message's stream.
struct Stream {
	/// The stream so far, eight bytes a wire, little-endian.
	lanes: Vec<Wire>,
	/// Bytes read.
	cursor: usize,
	source: Source,
}

enum Source {
	Shake { state: [Wire; 25] },
	Ctr { key: [Wire; 8], next: u32 },
}

/// The spBCS transcript gadget.
pub struct SpbcsGadget {
	builder: CircuitBuilder,
	kind: StreamKind,
	salt: [Wire; SALT_WIRES],
	running: Absorber,
	stream: Option<Stream>,
	n_messages: usize,
	n_permutations: usize,
}

/// The name the rest of the crate uses for the transcript gadget.
pub type Sha256Challenger = SpbcsGadget;

/// One part of a statement bound into the in-circuit transcript
/// ([`SpbcsGadget::with_statement_parts`]; Yugen local change, VENDOR.md change 44).
#[derive(Clone, Copy)]
pub enum StatementPart<'a> {
	/// Bytes that are constants of the circuit.
	Const(&'a [u8]),
	/// Eight bytes on one wire, little-endian.
	Le64(Wire),
}

impl SpbcsGadget {
	/// The transcript with a zero salt and an empty statement
	/// (`SpbcsChallenger::default()`).
	pub fn new(builder: &CircuitBuilder) -> Self {
		let zero = builder.add_constant(Word::ZERO);
		Self::with_statement(builder, [zero; SALT_WIRES], &[])
	}

	/// The transcript under the proof salt on `salt` (eight bytes a wire, little-endian, in
	/// order) for the statement `statement` (`SpbcsChallenger::new(kind, salt, statement, 0)`).
	pub fn with_statement(
		builder: &CircuitBuilder,
		salt: [Wire; SALT_WIRES],
		statement: &[u8],
	) -> Self {
		Self::with_statement_parts(builder, salt, &[StatementPart::Const(statement)])
	}

	/// [`Self::with_statement`] for a statement given in parts, some of them on wires (Yugen
	/// local change, VENDOR.md change 44): the statement is the concatenation of the parts, a
	/// [`StatementPart::Le64`] wire standing for its eight bytes, little-endian. The bytes
	/// absorbed are those of `with_statement` on the concatenation; only where they come from
	/// differs. This is how a circuit verifies a proof whose statement identifier carries a
	/// verifying-key digest that is not a constant of the circuit.
	pub fn with_statement_parts(
		builder: &CircuitBuilder,
		salt: [Wire; SALT_WIRES],
		parts: &[StatementPart<'_>],
	) -> Self {
		let mut running = Absorber::new(builder);
		running.absorb_const(&[TAG_KEY]);
		running.absorb_const(LABEL);
		for wire in salt {
			running.absorb_le64(wire);
		}
		let len = parts
			.iter()
			.map(|part| match part {
				StatementPart::Const(bytes) => bytes.len(),
				StatementPart::Le64(_) => 8,
			})
			.sum::<usize>();
		running.absorb_const(&(len as u32).to_be_bytes());
		for part in parts {
			match part {
				StatementPart::Const(bytes) => running.absorb_const(bytes),
				StatementPart::Le64(wire) => running.absorb_le64(*wire),
			}
		}
		Self {
			builder: builder.clone(),
			kind: StreamKind::of_build(),
			salt,
			running,
			stream: None,
			n_messages: 0,
			n_permutations: 0,
		}
	}

	/// Verifier messages opened and Keccak-f permutations emitted so far.
	pub const fn counts(&self) -> (usize, usize) {
		(self.n_messages, self.n_permutations)
	}

	/// Observes bytes, one wire per byte, each clean above bit 7.
	pub fn observe_bytes(&mut self, bytes: &[Wire]) {
		self.stream = None;
		for &byte in bytes {
			self.running.absorb_byte(byte);
		}
	}

	/// Observes 64-bit words, eight little-endian bytes a wire.
	pub fn observe_words(&mut self, words: &[Wire]) {
		self.stream = None;
		for &word in words {
			self.running.absorb_le64(word);
		}
	}

	/// Samples one challenge-field element: its words in order, eight stream bytes each.
	pub fn sample_elem(&mut self) -> crate::symbolic::ElemWires {
		array::from_fn(|_| self.take(8))
	}

	/// Samples an index: four stream bytes, little-endian, cut to `bits` bits.
	pub fn sample_bits(&mut self, bits: usize) -> Wire {
		let bits = bits.min(u32::BITS as usize);
		let word = self.take(4);
		if bits == u32::BITS as usize {
			word
		} else {
			clear_high_bits(&self.builder, word, (64 - bits) as u32)
		}
	}

	/// Opens the stream of a verifier message: key, stream point, write-back.
	fn open(&mut self) {
		self.n_messages += 1;
		// VENDOR.md change 45 (a count; no gate depends on it).
		crate::count::message(self.running.absorbed);
		let b = self.builder.subcircuit("spbcs_message");
		let key = self.running.digest();
		let source = match self.kind {
			StreamKind::Shake256 => {
				// 0x23 || u || s is 97 bytes: one block of the rate, bytes little-endian in
				// lanes, so every lane is the previous word's top byte and seven of the next.
				let u = digest_le_lanes(&b, &key);
				let words = u.iter().chain(&self.salt).copied().collect::<Vec<_>>();
				let zero = b.add_constant(Word::ZERO);
				let mut state = [zero; 25];
				let mut carry = b.add_constant_64(TAG_STREAM as u64);
				for (lane, &word) in words.iter().enumerate() {
					state[lane] = b.bxor(carry, b.shl(word, 8));
					carry = b.shr(word, 56);
				}
				// SHAKE's domain byte 0x1f follows the message; 0x80 closes the rate.
				state[words.len()] = b.bxor(carry, b.add_constant_64(0x1f << 8));
				state[RATE_LANES - 1] = b.bxor(state[RATE_LANES - 1], b.add_constant_64(0x80 << 56));
				Source::Shake { state }
			}
			StreamKind::Sha256Ctr => Source::Ctr { key, next: 0 },
		};
		self.stream = Some(Stream {
			lanes: Vec::new(),
			cursor: 0,
			source,
		});
		// The written-back digest: the stream's first 32 bytes, the item of this message.
		for lane in 0..4 {
			let word = self.lane(lane);
			self.running.absorb_le64(word);
		}
	}

	/// Stream bytes `8i .. 8i + 8`, little-endian.
	fn lane(&mut self, i: usize) -> Wire {
		loop {
			let stream = self.stream.as_mut().expect("a stream is open");
			if i < stream.lanes.len() {
				return stream.lanes[i];
			}
			match &mut stream.source {
				Source::Shake { state } => {
					keccak_f1600(&self.builder.subcircuit("keccak_f"), state);
					self.n_permutations += 1;
					crate::count::permutation();
					stream.lanes.extend_from_slice(&state[..RATE_LANES]);
				}
				Source::Ctr { key, next } => {
					let mut block = Absorber::new(&self.builder);
					block.absorb_const(&[TAG_STREAM]);
					for &word in key.iter() {
						block.absorb_be32(word);
					}
					for &wire in &self.salt {
						block.absorb_le64(wire);
					}
					block.absorb_const(&next.to_be_bytes());
					*next += 1;
					let digest = block.digest();
					stream
						.lanes
						.extend_from_slice(&digest_le_lanes(&self.builder, &digest));
				}
			}
		}
	}

	/// The next `n <= 8` stream bytes, little-endian in the low bytes of a wire.
	fn take(&mut self, n: usize) -> Wire {
		if self.stream.is_none() {
			self.open();
		}
		let cursor = self.stream.as_ref().expect("opened above").cursor;
		let (i, off) = (cursor / 8, cursor % 8);
		let b = self.builder.clone();
		let mut value = self.lane(i);
		if off > 0 {
			value = b.shr(value, 8 * off as u32);
			if off + n > 8 {
				let next = self.lane(i + 1);
				value = b.bxor(value, b.shl(next, 8 * (8 - off) as u32));
			}
		}
		if n < 8 {
			value = clear_high_bits(&b, value, 8 * (8 - n) as u32);
		}
		self.stream.as_mut().expect("opened above").cursor += n;
		crate::count::stream_bytes(n);
		value
	}
}

#[cfg(test)]
mod tests {
	use binius_core::word::Word;
	use binius_frontend::{CircuitBuilder, CircuitStat, Wire};
	use binius_transcript::{
		Buf, BufMut,
		fiat_shamir::{Challenger, SpbcsChallenger, sample_bits_reader},
	};
	use rand::{RngExt, SeedableRng, rngs::StdRng};

	use super::*;

	#[derive(Clone, Copy, Debug)]
	enum Op {
		Bytes(usize),
		Words(usize),
		Elem,
		Bits(usize),
	}

	/// Runs a script in circuit and natively, with a random salt and statement, pinning every
	/// sampled value to the native one on public wires. Returns the circuit's statistics.
	fn run(seed: u64, statement_len: usize, script: &[Op]) -> CircuitStat {
		let mut rng = StdRng::seed_from_u64(seed);
		let salt: [u8; binius_transcript::fiat_shamir::spbcs::SALT_BYTES] = array::from_fn(|_| rng.random());
		let statement: Vec<u8> = (0..statement_len).map(|_| rng.random()).collect();
		let builder = CircuitBuilder::new();
		let salt_wires: [Wire; SALT_WIRES] = array::from_fn(|_| builder.add_inout());
		let mut gadget = SpbcsGadget::with_statement(&builder, salt_wires, &statement);
		let mut native = SpbcsChallenger::new(StreamKind::of_build(), salt, &statement, 0);
		let mut fill: Vec<(Wire, u64)> = (0..SALT_WIRES)
			.map(|j| (salt_wires[j], u64::from_le_bytes(salt[8 * j..8 * j + 8].try_into().unwrap())))
			.collect();
		for (step, op) in script.iter().enumerate() {
			match *op {
				Op::Bytes(n) => {
					let bytes: Vec<u8> = (0..n).map(|_| rng.random()).collect();
					native.observer().put_slice(&bytes);
					let wires: Vec<Wire> = bytes.iter().map(|_| builder.add_inout()).collect();
					gadget.observe_bytes(&wires);
					fill.extend(wires.iter().zip(&bytes).map(|(w, b)| (*w, *b as u64)));
				}
				Op::Words(n) => {
					let words: Vec<u64> = (0..n).map(|_| rng.random()).collect();
					for word in &words {
						native.observer().put_slice(&word.to_le_bytes());
					}
					let wires: Vec<Wire> = words.iter().map(|_| builder.add_inout()).collect();
					gadget.observe_words(&wires);
					fill.extend(wires.iter().zip(&words).map(|(w, v)| (*w, *v)));
				}
				Op::Elem => {
					for wire in gadget.sample_elem() {
						let mut bytes = [0u8; 8];
						native.sampler().copy_to_slice(&mut bytes);
						let claimed = builder.add_inout();
						builder.assert_eq(format!("elem[{step}]"), wire, claimed);
						fill.push((claimed, u64::from_le_bytes(bytes)));
					}
				}
				Op::Bits(bits) => {
					let wire = gadget.sample_bits(bits);
					let want = sample_bits_reader(native.sampler(), bits);
					let claimed = builder.add_inout();
					builder.assert_eq(format!("bits[{step}]"), wire, claimed);
					fill.push((claimed, want as u64));
				}
			}
		}
		drop(gadget);
		let circuit = builder.build();
		let mut w = circuit.new_witness_filler();
		for (wire, value) in &fill {
			w[*wire] = Word(*value);
		}
		circuit.populate_wire_witness(&mut w).expect("the gadget reproduces the native transcript");
		// Mutation: one wrong claimed challenge fails population.
		if let Some((wire, value)) = fill.last() {
			if script.iter().any(|op| matches!(op, Op::Elem | Op::Bits(_))) {
				let mut bad = circuit.new_witness_filler();
				for (w0, v0) in &fill {
					bad[*w0] = Word(*v0);
				}
				bad[*wire] = Word(*value ^ 1);
				if matches!(script.last(), Some(Op::Elem | Op::Bits(_))) {
					circuit.populate_wire_witness(&mut bad).expect_err("a changed challenge is refused");
				}
			}
		}
		CircuitStat::collect(&circuit)
	}

	#[test]
	fn the_gadget_is_the_native_transcript_on_mixed_scripts() {
		use Op::*;
		// Samples straddling 136 bytes (several permutations), odd byte offsets, observations
		// that leave the SHA-256 cursor at every offset modulo 4, statements of several lengths.
		run(1, 0, &[Elem]);
		run(2, 3, &[Words(5), Elem, Bits(11), Bits(5), Elem, Bytes(3), Elem, Words(1), Bits(32)]);
		run(3, 198, &[Words(36), Elem, Elem, Bytes(1), Bits(20), Elem, Bytes(2), Elem, Words(9), Elem]);
		let long: Vec<Op> = std::iter::once(Words(4)).chain((0..60).map(|i| if i % 5 == 4 { Bits(23) } else { Elem })).collect();
		run(4, 64, &long);
		run(5, 55, &[Bytes(7), Elem, Elem, Elem, Words(8), Bits(1), Words(8), Words(8), Elem]);
		for statement_len in 0..8 {
			run(6 + statement_len as u64, statement_len, &[Words(1), Elem, Bytes(1), Elem]);
		}
	}

	#[test]
	fn the_cost_of_a_verifier_message() {
		use Op::*;
		// Measured, for docs/parameters.md: one verifier message after one observed element.
		let base = run(20, 200, &[Words(4)]);
		let one = run(20, 200, &[Words(4), Elem]);
		let two = run(20, 200, &[Words(4), Elem, Words(4), Elem]);
		println!(
			"SPBCS COST ({:?}): statement prefix and one item {} AND; one verifier message (key, stream of one element, write-back) {} AND; a second message with its item {} AND; BMUL {}",
			StreamKind::of_build(),
			base.n_and_constraints,
			one.n_and_constraints - base.n_and_constraints,
			two.n_and_constraints - one.n_and_constraints,
			two.n_bmul_constraints,
		);
		assert_eq!(two.n_bmul_constraints, 0);
	}
}
