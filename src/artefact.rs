//! The wallet's stored prover key (`docs/wallet-memory.md`; tasks D-7, L-3).
//!
//! A release builds the wallet circuit once, sets the zero-knowledge verifier up once (which
//! builds the wrapper circuit by running the verifier symbolically) and writes what a prover
//! reads from both into one file. A wallet loads that file and proves: it never constructs a
//! circuit builder, never runs `ZKVerifier::setup`, and holds no wiring matrix, no verifier
//! compiler and no second copy of either constraint system.
//!
//! The file is read as a stream through a fixed buffer, twice: once to authenticate it, once to
//! parse it. It is bound to the statement three ways, and a key failing any is refused:
//!
//! 1. its SHA-256 must be the digest the release published for it ([`Expected::key_digest`]);
//! 2. the statement identifier it carries must be, byte for byte, the identifier the wallet
//!    proves under ([`StatementId::bytes`]: circuit name, verifying key, wrapper layout, row);
//! 3. the SHA-256 of the constraint system inside it must be that identifier's `cs_digest`, the
//!    verifying key.
//!
//! Nothing random is stored: every mask, pad and salt is drawn while proving, as before
//! (`docs/zero-knowledge.md`).

use std::{
	io::{self, Read, Write},
	sync::Arc,
};

use binius_core::constraint_system::{ConstraintSystem, InoutSegment, ValueVec};
use binius_field::arch::{CHALLENGE_WORDS, ChallengeField, OptimalPackedChallenge, challenge_from_words, challenge_to_words};
use binius_hash::{HashSuite, StdHashSuite};
use binius_iop::channel::{OracleSchedule, OracleSpec};
use binius_prover::{KeyCollection, zk_config::ZKProver};
use binius_spartan_frontend::constraint_system::{
	ConstraintSystem as OuterSystem, MulConstraint, Operand, WitnessIndex, WitnessLayout, WitnessSegment,
};
use binius_transcript::ProverTranscript;
use binius_utils::{DeserializeBytes, SerializeBytes};
use binius_verifier::{config::StdChallenger, zk_config::ZKVerifier};
use bytes::Buf;
use digest::Digest;
use smallvec::SmallVec;

use crate::prove::StatementId;

type Sha = <StdHashSuite as HashSuite>::LeafHash;

/// Version label of the file layout. A change of layout changes it.
pub const KEY_LABEL: &[u8] = b"YugenProofB2/prover-key/v1";
const END_MARK: u32 = 0x59_4b_45_59;
const BUFFER: usize = 1 << 16;

/// What a wallet release pins for its prover key.
#[derive(Clone, Debug)]
pub struct Expected {
	/// The statement the wallet proves; `cs_digest` is the verifying key.
	pub id: StatementId,
	/// SHA-256 of the key file, published with the release.
	pub key_digest: [u8; 32],
}

#[derive(Debug)]
pub enum KeyError {
	Io(io::Error),
	/// The file is not the one the release published.
	KeyDigest,
	/// The file is for another statement (circuit, verifying key, wrapper layout or row).
	Statement,
	/// The constraint system in the file is not the verifying key's.
	VerifyingKey,
	Malformed(&'static str),
}

impl From<io::Error> for KeyError {
	fn from(e: io::Error) -> Self {
		KeyError::Io(e)
	}
}

// ---- writing (release side) ----

fn put_u32(out: &mut Vec<u8>, x: usize) {
	out.extend_from_slice(&u32::try_from(x).expect("fits 32 bits").to_le_bytes());
}

fn put_elems(out: &mut Vec<u8>, elems: &[ChallengeField]) {
	put_u32(out, elems.len());
	for &e in elems {
		for w in challenge_to_words(e) {
			out.extend_from_slice(&w.to_le_bytes());
		}
	}
}

fn wire_code(w: &WitnessIndex) -> u32 {
	assert!(w.index < 1 << 30, "a wire index fits 30 bits");
	let segment = match w.segment {
		WitnessSegment::Public => 0u32,
		WitnessSegment::Precommit => 1,
		WitnessSegment::Private => 2,
	};
	segment << 30 | w.index
}

fn put_operand(out: &mut Vec<u8>, o: &Operand<WitnessIndex>) {
	let wires = o.wires();
	if wires.len() < 255 {
		out.push(wires.len() as u8);
	} else {
		out.push(255);
		put_u32(out, wires.len());
	}
	for w in wires {
		out.extend_from_slice(&wire_code(w).to_le_bytes());
	}
}

/// Writes the prover key of `verifier` (set up for the statement `id`) and returns the file's
/// SHA-256, which the release publishes as [`Expected::key_digest`].
///
/// Panics if `id` does not describe `verifier` (verifying key, rate, queries, wrapper layout).
pub fn write_prover_key(id: &StatementId, verifier: &ZKVerifier<StdHashSuite>, mut out: impl Write) -> io::Result<[u8; 32]> {
	let cs = verifier.constraint_system();
	let fri = verifier.basefold_compiler().fri_params();
	assert!(id.zero_knowledge, "the prover key is the zero-knowledge prover's");
	assert_eq!(id.row.log_inv_rate as usize, fri.rs_code().log_inv_rate(), "rate");
	assert_eq!(id.row.n_queries as usize, fri.n_test_queries(), "queries");
	assert_eq!(id.wrapper_derives_public, verifier.outer_layout().derive_public(), "wrapper layout");

	let mut hasher = Sha::new();
	let mut emit = |bytes: &[u8]| -> io::Result<()> {
		hasher.update(bytes);
		out.write_all(bytes)
	};

	let mut head = Vec::new();
	put_u32(&mut head, KEY_LABEL.len());
	head.extend_from_slice(KEY_LABEL);
	let id_bytes = id.bytes();
	put_u32(&mut head, id_bytes.len());
	head.extend_from_slice(&id_bytes);
	emit(&head)?;

	// The constraint system in the library's own serialization: the bytes whose digest is the
	// verifying key.
	let mut buf = Vec::new();
	cs.serialize(&mut buf).expect("serialize constraint system");
	assert_eq!(<[u8; 32]>::from(Sha::digest(&buf)), id.cs_digest, "the identifier's verifying key is this constraint system");
	emit(&(buf.len() as u64).to_le_bytes())?;
	emit(&buf)?;

	buf.clear();
	KeyCollection::build(cs, InoutSegment::Public).serialize(&mut buf).expect("serialize key collection");
	emit(&(buf.len() as u64).to_le_bytes())?;
	emit(&buf)?;

	// The compiled wrapper circuit, before blinding and padding.
	buf.clear();
	let outer = verifier.outer_iop_verifier().constraint_system();
	put_elems(&mut buf, outer.constants());
	for x in [outer.n_inout(), outer.n_precommit(), outer.n_private(), outer.log_public(), outer.one_wire().index] {
		put_u32(&mut buf, x as usize);
	}
	let constraints = outer.circuit_mul_constraints();
	put_u32(&mut buf, constraints.len());
	for MulConstraint { a, b, c } in constraints {
		put_operand(&mut buf, a);
		put_operand(&mut buf, b);
		put_operand(&mut buf, c);
	}
	emit(&buf)?;

	// Its witness layout, before blinding.
	buf.clear();
	let (constants, mut counts, derived, private, derive_public) = verifier.outer_layout().to_raw();
	// `log_precommit` and `log_private` are stored as they were before blinding; the loader
	// applies the blinding of its row, as the verifier's setup does.
	counts[5] = (counts[2] as usize).next_power_of_two().trailing_zeros();
	counts[6] = (counts[3] as usize).next_power_of_two().trailing_zeros();
	put_elems(&mut buf, &constants);
	for x in counts {
		put_u32(&mut buf, x as usize);
	}
	for map in [&derived, &private] {
		put_u32(&mut buf, map.len());
		for &(wire, slot) in map {
			put_u32(&mut buf, wire as usize);
			put_u32(&mut buf, slot as usize);
		}
	}
	buf.push(derive_public as u8);

	// The oracle schedule of the whole proof.
	let schedule = verifier.basefold_compiler().oracle_schedule();
	put_u32(&mut buf, schedule.n_rounds());
	for round in schedule.rounds() {
		put_u32(&mut buf, round.len());
		for spec in round {
			buf.extend_from_slice(&(spec.len as u64).to_le_bytes());
			buf.push(spec.is_zk as u8);
		}
	}
	buf.extend_from_slice(&END_MARK.to_le_bytes());
	emit(&buf)?;
	out.flush()?;
	Ok(hasher.finalize().into())
}

// ---- reading (wallet side) ----

/// A byte stream as a [`Buf`], through one fixed buffer, hashing what is consumed.
struct Stream<R: Read> {
	reader: R,
	buf: Box<[u8]>,
	pos: usize,
	end: usize,
	/// Bytes of the source not yet in `buf`.
	unread: u64,
	whole: Sha,
	section: Option<Sha>,
	error: Option<io::Error>,
}

impl<R: Read> Stream<R> {
	fn new(reader: R, len: u64) -> Self {
		let mut s = Stream {
			reader,
			buf: vec![0u8; BUFFER].into_boxed_slice(),
			pos: 0,
			end: 0,
			unread: len,
			whole: Sha::new(),
			section: None,
			error: None,
		};
		s.refill();
		s
	}

	fn refill(&mut self) {
		self.pos = 0;
		self.end = 0;
		while self.unread > 0 && self.end == 0 {
			let want = (self.buf.len() as u64).min(self.unread) as usize;
			match self.reader.read(&mut self.buf[..want]) {
				Ok(0) => {
					self.error = Some(io::ErrorKind::UnexpectedEof.into());
					self.unread = 0;
				}
				Ok(n) => {
					self.end = n;
					self.unread -= n as u64;
				}
				Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
				Err(e) => {
					self.error = Some(e);
					self.unread = 0;
				}
			}
		}
	}

	fn need(&self, n: usize) -> Result<(), KeyError> {
		if self.remaining() < n { Err(KeyError::Malformed("truncated")) } else { Ok(()) }
	}

	fn u8(&mut self) -> Result<u8, KeyError> {
		self.need(1)?;
		Ok(self.get_u8())
	}

	fn u32(&mut self) -> Result<u32, KeyError> {
		self.need(4)?;
		Ok(self.get_u32_le())
	}

	fn u64(&mut self) -> Result<u64, KeyError> {
		self.need(8)?;
		Ok(self.get_u64_le())
	}

	fn bytes(&mut self, n: usize) -> Result<Vec<u8>, KeyError> {
		self.need(n)?;
		let mut v = vec![0u8; n];
		self.copy_to_slice(&mut v);
		Ok(v)
	}

	fn elems(&mut self) -> Result<Vec<ChallengeField>, KeyError> {
		let n = self.u32()? as usize;
		self.need(n * CHALLENGE_WORDS * 8)?;
		Ok((0..n)
			.map(|_| {
				let words: [u64; CHALLENGE_WORDS] = std::array::from_fn(|_| self.get_u64_le());
				challenge_from_words(&words)
			})
			.collect())
	}

	fn operand(&mut self) -> Result<Operand<WitnessIndex>, KeyError> {
		let mut n = self.u8()? as usize;
		if n == 255 {
			n = self.u32()? as usize;
		}
		self.need(4 * n)?;
		let mut wires = SmallVec::<[WitnessIndex; 4]>::with_capacity(n);
		for _ in 0..n {
			let code = self.get_u32_le();
			let index = code & ((1 << 30) - 1);
			wires.push(match code >> 30 {
				0 => WitnessIndex::public(index),
				1 => WitnessIndex::precommit(index),
				2 => WitnessIndex::private(index),
				_ => return Err(KeyError::Malformed("wire segment")),
			});
		}
		Ok(Operand::new(wires))
	}
}

impl<R: Read> Buf for Stream<R> {
	fn remaining(&self) -> usize {
		(self.end - self.pos) + usize::try_from(self.unread).unwrap_or(usize::MAX - BUFFER)
	}

	fn chunk(&self) -> &[u8] {
		&self.buf[self.pos..self.end]
	}

	fn advance(&mut self, mut cnt: usize) {
		while cnt > 0 {
			let take = cnt.min(self.end - self.pos);
			assert!(take > 0, "advance past the end");
			let consumed = &self.buf[self.pos..self.pos + take];
			self.whole.update(consumed);
			if let Some(s) = &mut self.section {
				s.update(consumed);
			}
			self.pos += take;
			cnt -= take;
			if self.pos == self.end {
				self.refill();
			}
		}
	}
}

/// The zero-knowledge prover of one statement, loaded from a stored key.
pub struct WalletProver {
	id_bytes: Vec<u8>,
	prover: ZKProver<OptimalPackedChallenge, StdHashSuite>,
}

impl WalletProver {
	/// Loads the key at `path`. See the module text for what is checked.
	pub fn load(path: &std::path::Path, expected: &Expected) -> Result<Self, KeyError> {
		Self::load_from(
			|| {
				let f = std::fs::File::open(path)?;
				let len = f.metadata()?.len();
				Ok((f, len))
			},
			expected,
		)
	}

	/// Loads a key from a source that can be opened twice; `open` returns the stream and its
	/// length in bytes.
	pub fn load_from<R: Read>(open: impl Fn() -> io::Result<(R, u64)>, expected: &Expected) -> Result<Self, KeyError> {
		// Pass 1: authenticate the bytes before any of them is interpreted.
		{
			let (reader, len) = open()?;
			let mut s = Stream::new(reader, len);
			while s.has_remaining() {
				let n = s.chunk().len();
				s.advance(n);
			}
			if let Some(e) = s.error {
				return Err(e.into());
			}
			if <[u8; 32]>::from(s.whole.finalize()) != expected.key_digest {
				return Err(KeyError::KeyDigest);
			}
		}

		// Pass 2: parse. The digest is taken again over what is parsed, so a source that changed
		// between the passes is refused as well.
		let (reader, len) = open()?;
		let mut s = Stream::new(reader, len);
		let n = s.u32()? as usize;
		if n != KEY_LABEL.len() || s.bytes(n)? != KEY_LABEL {
			return Err(KeyError::Malformed("label"));
		}
		let n = s.u32()? as usize;
		let id_bytes = expected.id.bytes();
		if n != id_bytes.len() || s.bytes(n)? != id_bytes {
			return Err(KeyError::Statement);
		}
		if !expected.id.zero_knowledge {
			return Err(KeyError::Statement);
		}
		expected.id.row.check_build().map_err(|_| KeyError::Statement)?;

		let n = s.u64()? as usize;
		s.need(n)?;
		s.section = Some(Sha::new());
		let cs = ConstraintSystem::deserialize((&mut s).take(n)).map_err(|_| KeyError::Malformed("constraint system"))?;
		let digest: [u8; 32] = s.section.take().expect("set above").finalize().into();
		if digest != expected.id.cs_digest {
			return Err(KeyError::VerifyingKey);
		}

		let n = s.u64()? as usize;
		s.need(n)?;
		let key_collection = KeyCollection::deserialize((&mut s).take(n)).map_err(|_| KeyError::Malformed("key collection"))?;

		let constants = s.elems()?;
		let [n_inout, n_precommit, n_private, log_public, one_wire] = [s.u32()?, s.u32()?, s.u32()?, s.u32()?, s.u32()?];
		let n = s.u32()? as usize;
		let mut constraints = Vec::with_capacity(n);
		for _ in 0..n {
			constraints.push(MulConstraint { a: s.operand()?, b: s.operand()?, c: s.operand()? });
		}
		let outer_cs = OuterSystem::new(constants, n_inout, n_precommit, n_private, log_public, constraints, one_wire);

		let constants = s.elems()?;
		let mut counts = [0u32; 7];
		for c in &mut counts {
			*c = s.u32()?;
		}
		let mut maps = [Vec::new(), Vec::new()];
		for map in &mut maps {
			let n = s.u32()? as usize;
			s.need(8 * n)?;
			map.reserve_exact(n);
			for _ in 0..n {
				map.push((s.get_u32_le(), s.get_u32_le()));
			}
		}
		let derive_public = s.u8()? != 0;
		if derive_public != expected.id.wrapper_derives_public {
			return Err(KeyError::Statement);
		}
		let [derived, private] = maps;
		let outer_layout = WitnessLayout::from_raw(constants, counts, derived, private, derive_public);

		let n_rounds = s.u32()? as usize;
		let mut rounds = Vec::with_capacity(n_rounds);
		for _ in 0..n_rounds {
			let n = s.u32()? as usize;
			let mut round = Vec::with_capacity(n);
			for _ in 0..n {
				let len = s.u64()? as usize;
				round.push(OracleSpec { len, is_zk: s.u8()? != 0 });
			}
			rounds.push(round);
		}
		let schedule = OracleSchedule::from_rounds(rounds);
		if s.u32()? != END_MARK || s.has_remaining() {
			return Err(KeyError::Malformed("end"));
		}
		if let Some(e) = s.error {
			return Err(e.into());
		}
		if <[u8; 32]>::from(s.whole.finalize()) != expected.key_digest {
			return Err(KeyError::KeyDigest);
		}

		let row = &expected.id.row;
		let prover = ZKProver::from_parts(
			Arc::new(cs),
			key_collection,
			outer_cs,
			outer_layout,
			schedule,
			row.log_inv_rate as usize,
			row.n_queries as usize,
			row.salt_bits as usize,
			row.layer_cap_or_max(),
		)
		.map_err(|_| KeyError::Malformed("prover"))?;
		Ok(WalletProver { id_bytes, prover })
	}

	/// The constraint system of the statement (the verifying key's).
	pub fn constraint_system(&self) -> &ConstraintSystem {
		self.prover.inner_iop_prover().constraint_system()
	}

	pub fn prover(&self) -> &ZKProver<OptimalPackedChallenge, StdHashSuite> {
		&self.prover
	}

	/// As `ZkLeaf::prove`: every mask, pad and salt is drawn from the thread's
	/// operating-system-seeded cryptographic generator while proving.
	pub fn prove(&self, values: &ValueVec) -> Vec<u8> {
		let mut t = ProverTranscript::new(StdChallenger::default());
		self.prover.prove_sig(values, &self.id_bytes, rand::rng(), &mut t).expect("prove");
		t.finalize()
	}
}

// ---- witness generation without the circuit builder (task L-6) ----

/// Version label of the stored witness generator.
pub const WITNESS_LABEL: &[u8] = b"YugenProofB2/witness-gen/v1";

/// The wallet circuit's evaluation form as stored data: the instructions that compute every
/// gate-derived word, and where the input words go. A wallet fills its witness from this; the
/// circuit builder and its gate graph exist only at release time.
///
/// It is bound to the statement by its digest (published with the release, checked by
/// [`WitnessGen::from_bytes`]) and, at every use, by [`WitnessGen::fill`]: the filled vector is
/// checked against the verifying key's constraint system before it is returned, so a generator
/// that is not this circuit's yields a refusal, never a proof.
pub struct WitnessGen {
	eval: binius_frontend::StoredEval,
	/// Flat position of each input word, in the order of [`input_values`].
	input_rows: Vec<u32>,
}

/// The input wires of the mode-0 statement in the stored order: the public words, then the
/// witness words. `witness::fill_unchecked` sets the same wires; the test `wallet_witness_gen`
/// holds the two together.
fn input_wires(st: &crate::statement::Statement) -> Vec<binius_frontend::Wire> {
	use crate::native::{N, TREE_DEPTH};
	let pw = &st.public;
	let mut w: Vec<binius_frontend::Wire> = [
		&pw.anchor_root[..],
		&pw.nf[0],
		&pw.nf[1],
		&pw.cm[0],
		&pw.cm[1],
		&[pw.fee, pw.vb_in, pw.vb_out],
		&pw.m,
		&[pw.auth_mode],
		&pw.reg_root,
	]
	.concat();
	for i in 0..N / 2 {
		w.extend([st.falcon.h[i], st.falcon.s2[i], st.falcon.s1[i]]);
	}
	w.extend_from_slice(&st.falcon.nonce[..5]);
	for i in 0..2 {
		let sw = &st.spends[i];
		w.extend([sw.dummy, sw.v, sw.pos]);
		for four in [&sw.dx, &sw.nk, &sw.rho, &sw.rcm, &sw.salt, &sw.rkh] {
			w.extend_from_slice(&four[..]);
		}
		for l in 0..TREE_DEPTH {
			for k in 0..4 {
				w.extend_from_slice(&sw.children[l][k][..]);
			}
		}
		let ow = &st.outputs[i];
		w.push(ow.w);
		for four in [&ow.auth, &ow.nkc, &ow.rcm] {
			w.extend_from_slice(&four[..]);
		}
	}
	w
}

/// The input words of one instance, in the order of the stored input positions.
pub fn input_values(public: &crate::witness::Public, raw: &crate::witness::Raw) -> Vec<u64> {
	use crate::native::{N, TREE_DEPTH};
	let mut v = public.words();
	for i in 0..N / 2 {
		v.extend([raw.h[i], raw.s2[i], raw.s1[i]]);
	}
	v.extend_from_slice(&raw.nonce);
	for i in 0..2 {
		let s = &raw.spends[i];
		v.extend([s.dummy, s.v, s.pos]);
		for four in [&s.dx, &s.nk, &s.rho, &s.rcm, &s.salt, &s.rkh] {
			v.extend_from_slice(four);
		}
		for l in 0..TREE_DEPTH {
			for k in 0..4 {
				v.extend_from_slice(&s.children[l][k]);
			}
		}
		let o = &raw.outputs[i];
		v.push(o.w);
		for four in [&o.auth, &o.nkc, &o.rcm] {
			v.extend_from_slice(four);
		}
	}
	v
}

impl WitnessGen {
	/// Release side: the generator of a built statement.
	pub fn of_statement(st: &crate::statement::Statement) -> Self {
		let eval = st.circuit.stored_eval();
		let input_rows = input_wires(st).into_iter().map(|w| st.circuit.witness_row(w) as u32).collect();
		WitnessGen { eval, input_rows }
	}

	/// The stored bytes; their SHA-256 is published with the release.
	pub fn to_bytes(&self) -> Vec<u8> {
		assert!(self.eval.hint_names.is_empty(), "a circuit with hints needs their handlers in the wallet; none is stored");
		let mut out = Vec::new();
		put_u32(&mut out, WITNESS_LABEL.len());
		out.extend_from_slice(WITNESS_LABEL);
		let l = &self.eval.layout;
		for x in [l.n_const, l.n_inout, l.n_witness, l.n_internal, l.n_scratch, self.eval.n_eval_insn] {
			put_u32(&mut out, x);
		}
		put_u32(&mut out, self.eval.constants.len());
		for c in &self.eval.constants {
			out.extend_from_slice(&c.as_u64().to_le_bytes());
		}
		put_u32(&mut out, self.input_rows.len());
		for r in &self.input_rows {
			out.extend_from_slice(&r.to_le_bytes());
		}
		put_u32(&mut out, self.eval.bytecode.len());
		out.extend_from_slice(&self.eval.bytecode);
		out
	}

	pub fn digest(bytes: &[u8]) -> [u8; 32] {
		Sha::digest(bytes).into()
	}

	/// Wallet side. `expected_digest` is the release's; anything else is refused before a byte
	/// is interpreted.
	pub fn from_bytes(bytes: &[u8], expected_digest: &[u8; 32]) -> Result<Self, KeyError> {
		if &Self::digest(bytes) != expected_digest {
			return Err(KeyError::KeyDigest);
		}
		let mut s = Stream::new(bytes, bytes.len() as u64);
		let n = s.u32()? as usize;
		if n != WITNESS_LABEL.len() || s.bytes(n)? != WITNESS_LABEL {
			return Err(KeyError::Malformed("label"));
		}
		let mut c = [0usize; 6];
		for x in &mut c {
			*x = s.u32()? as usize;
		}
		let layout = binius_core::constraint_system::ValueVecLayout {
			n_const: c[0],
			n_inout: c[1],
			n_witness: c[2],
			n_internal: c[3],
			n_scratch: c[4],
		};
		let n = s.u32()? as usize;
		s.need(8 * n)?;
		let constants = (0..n).map(|_| binius_core::word::Word::from_u64(s.get_u64_le())).collect::<Vec<_>>();
		if constants.len() != layout.n_const {
			return Err(KeyError::Malformed("constants"));
		}
		let n = s.u32()? as usize;
		s.need(4 * n)?;
		let total = (layout.n_const + layout.n_inout + layout.n_witness + layout.n_internal + layout.n_scratch) as u32;
		let input_rows = (0..n).map(|_| s.get_u32_le()).collect::<Vec<_>>();
		if input_rows.iter().any(|&r| r >= total) {
			return Err(KeyError::Malformed("input position"));
		}
		let n = s.u32()? as usize;
		let bytecode = s.bytes(n)?;
		if s.has_remaining() {
			return Err(KeyError::Malformed("end"));
		}
		Ok(WitnessGen {
			eval: binius_frontend::StoredEval { layout, constants, bytecode, n_eval_insn: c[5], hint_names: Vec::new() },
			input_rows,
		})
	}

	/// Fills the value vector of one instance and checks it against `cs`, the verifying key's
	/// constraint system (`WalletProver::constraint_system`). `inputs` is [`input_values`].
	pub fn fill(&self, inputs: &[u64], cs: &ConstraintSystem) -> Result<ValueVec, String> {
		if inputs.len() != self.input_rows.len() {
			return Err("input count".into());
		}
		if self.eval.constants != cs.constants || self.eval.layout.n_inout != cs.n_inout {
			return Err("the witness generator is not this statement's".into());
		}
		let mut values = self.eval.new_value_vec();
		for (&row, &v) in self.input_rows.iter().zip(inputs) {
			*values.word_mut(row) = binius_core::word::Word::from_u64(v);
		}
		self.eval
			.evaluate(&mut values, &binius_frontend::hints::HintRegistry::new())
			.map_err(|e| format!("{e}"))?;
		cs.verify(&values).map_err(|e| format!("constraint replay: {e}"))?;
		Ok(values)
	}
}
