// Copyright 2026 The Ycash developers
// Yugen local addition (VENDOR.md change 31).

//! The spBCS transcript of proof system B.
//!
//! Follows Protocol 6.5 of Sharp and Grubbs (ePrint 2026/2615, as instantiated for this system
//! in `yugen-proofs/docs/qrom-compilation.md` section 2, which is the specification this module
//! implements; the paper itself was read by that document's authors, not here). What is fixed
//! here, byte for byte:
//!
//! - **Running input.** One SHA-256 state absorbs
//!   `0x20 || "Yugen/spBCS/B/v1" || s || pre(x) || item_1 || item_2 || ..`, where `s` is the
//!   80-byte proof salt and `pre(x)` is a 4-byte big-endian length followed by that many
//!   statement bytes. Every byte a prover message puts on the tape, and every byte observed
//!   without being put there, is an item byte, in order.
//! - **Key.** At a verifier message, `u = SHA-256` of everything absorbed so far (the state is
//!   cloned and the clone finalised; the running state goes on).
//! - **Stream.** `y = SHAKE256(0x23 || u || s)` ([`StreamKind::Shake256`], the default), or
//!   `SHA-256(0x23 || u || s || ctr_be32)` for `ctr = 0, 1, ..` concatenated
//!   ([`StreamKind::Sha256Ctr`]).
//! - **Write-back.** The first 32 bytes of `y` are absorbed into the running state as the item
//!   of the verifier message, when the stream is opened.
//! - **Challenges.** Every challenge of the message is read from `y` in order, starting at byte
//!   0: a field element as its serialised bytes, an index as four bytes (little-endian, masked
//!   by the caller to its width). A verifier message is a maximal run of samples between two
//!   observations.
//!
//! A sample before `pre(x)` is complete panics: no challenge may depend on a partial statement.
//!
//! The Merkle leaf tag `0x21` belongs to the same oracle partition and is applied where leaves
//! are hashed (`binius_iop::merkle_tree`), not here.

use std::{cell::RefCell, cmp::min};

use bytes::{Buf, BufMut, buf::UninitSlice};
use sha2::{Digest, Sha256};
use shake::{
	Shake256, Shake256Reader,
	digest::{ExtendableOutput, Update, XofReader},
};

use super::Challenger;

/// Part tag of a challenge input.
pub const TAG_KEY: u8 = 0x20;
/// Part tag of a Merkle leaf.
pub const TAG_LEAF: u8 = 0x21;
/// Part tag of a stream point.
pub const TAG_STREAM: u8 = 0x23;
/// The 16-byte label of system B's challenge inputs.
pub const LABEL: &[u8; 16] = b"Yugen/spBCS/B/v1";
/// Bytes of the per-proof salt.
pub const SALT_BYTES: usize = 80;
/// Bytes of a key and of the written-back digest.
pub const KEY_BYTES: usize = 32;

/// The long-output function behind a verifier message's stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum StreamKind {
	/// `SHAKE256(0x23 || u || s)`.
	#[default]
	Shake256,
	/// `SHA-256(0x23 || u || s || ctr_be32)`, `ctr = 0, 1, ..`, concatenated.
	Sha256Ctr,
}

impl StreamKind {
	/// The stream of this build: SHAKE256 unless the cargo feature `stream-sha256-ctr` is on.
	pub const fn of_build() -> Self {
		if cfg!(feature = "stream-sha256-ctr") {
			Self::Sha256Ctr
		} else {
			Self::Shake256
		}
	}
}

/// What a transcript did, for test vectors and for the counts the specification asks for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Event {
	/// Bytes absorbed into the running state (prefix, statement, items, written-back digests).
	Absorb(Vec<u8>),
	/// A verifier message opened: its key.
	Key([u8; KEY_BYTES]),
	/// A verifier message closed: the stream bytes its challenges consumed.
	Stream(Vec<u8>),
}

thread_local! {
	static TRACE: RefCell<Option<Vec<Event>>> = const { RefCell::new(None) };
}

/// Recording of this thread's transcripts (off unless started; no effect on any transcript).
pub mod trace {
	use super::{Event, TRACE};

	/// Starts recording on this thread, dropping any earlier record.
	pub fn start() {
		TRACE.with(|t| *t.borrow_mut() = Some(Vec::new()));
	}

	/// Verifier messages opened since [`start`] on this thread (0 when not recording). Yugen
	/// local addition (VENDOR.md change 45): lets a count place a commitment among the messages.
	pub fn keys() -> usize {
		TRACE.with(|t| t.borrow().as_ref().map_or(0, |events| events.iter().filter(|e| matches!(e, Event::Key(_))).count()))
	}

	/// Stops recording and returns the events, adjacent absorptions merged.
	pub fn take() -> Vec<Event> {
		let events = TRACE.with(|t| t.borrow_mut().take()).unwrap_or_default();
		let mut merged: Vec<Event> = Vec::new();
		for event in events {
			match (merged.last_mut(), event) {
				(Some(Event::Absorb(prev)), Event::Absorb(next)) => prev.extend_from_slice(&next),
				(_, event) => merged.push(event),
			}
		}
		merged
	}
}

fn record(event: impl FnOnce() -> Event) {
	TRACE.with(|t| {
		if let Some(events) = t.borrow_mut().as_mut() {
			events.push(event());
		}
	});
}

#[derive(Clone, Debug)]
struct Core {
	kind: StreamKind,
	salt: [u8; SALT_BYTES],
	/// SHA-256 over `0x20 || label || s || pre(x) || items` so far.
	running: Sha256,
	/// Bytes of `pre(x)` not yet observed.
	pre_missing: usize,
	/// Bytes absorbed so far.
	absorbed: usize,
}

/// Bytes absorbed by a transcript with an empty statement before its first item: the tag, the
/// label, the salt and the 4-byte length.
const PREFIX_BYTES: usize = 1 + 16 + SALT_BYTES + 4;

impl Core {
	fn absorb(&mut self, bytes: &[u8]) {
		if bytes.is_empty() {
			return;
		}
		Digest::update(&mut self.running, bytes);
		self.absorbed += bytes.len();
		self.pre_missing = self.pre_missing.saturating_sub(bytes.len());
		record(|| Event::Absorb(bytes.to_vec()));
	}
}

#[derive(Clone)]
enum Reader {
	Shake(Shake256Reader),
	Ctr { key: [u8; KEY_BYTES], salt: [u8; SALT_BYTES], ctr: u32 },
}

impl std::fmt::Debug for Reader {
	fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
		f.write_str("Reader")
	}
}

impl Reader {
	fn open(kind: StreamKind, key: &[u8; KEY_BYTES], salt: &[u8; SALT_BYTES]) -> Self {
		match kind {
			StreamKind::Shake256 => {
				let mut h = Shake256::default();
				h.update(&[TAG_STREAM]);
				h.update(key);
				h.update(salt);
				Self::Shake(h.finalize_xof())
			}
			StreamKind::Sha256Ctr => Self::Ctr {
				key: *key,
				salt: *salt,
				ctr: 0,
			},
		}
	}

	/// The next 32 stream bytes.
	fn next_block(&mut self) -> [u8; 32] {
		match self {
			Self::Shake(reader) => {
				let mut out = [0u8; 32];
				reader.read(&mut out);
				out
			}
			Self::Ctr { key, salt, ctr } => {
				let mut h = Sha256::new();
				Digest::update(&mut h, [TAG_STREAM]);
				Digest::update(&mut h, *key);
				Digest::update(&mut h, *salt);
				Digest::update(&mut h, ctr.to_be_bytes());
				*ctr += 1;
				h.finalize().into()
			}
		}
	}
}

/// The observing side: bytes written here are item bytes.
#[derive(Clone, Debug)]
pub struct SpbcsObserver {
	core: Core,
	buffer: [u8; 64],
	index: usize,
}

/// The sampling side: one verifier message's stream.
#[derive(Clone, Debug)]
pub struct SpbcsSampler {
	core: Core,
	reader: Reader,
	block: [u8; 32],
	index: usize,
	consumed: Vec<u8>,
	closed: bool,
}

/// The spBCS challenger of system B (module documentation).
#[derive(Clone, Debug)]
pub enum SpbcsChallenger {
	Observer(SpbcsObserver),
	Sampler(SpbcsSampler),
	/// Only while one side is being turned into the other.
	Moving,
}

impl SpbcsChallenger {
	/// A transcript under proof salt `salt` for the statement `head || tail`, where `head` is
	/// given now and the `n_tail` bytes of `tail` are the first bytes observed afterwards (the
	/// public words, which the verifier observes itself). `pre(x)` is the 4-byte big-endian
	/// length `head.len() + n_tail`, then `head`, then `tail`.
	pub fn new(kind: StreamKind, salt: [u8; SALT_BYTES], head: &[u8], n_tail: usize) -> Self {
		let mut core = Core {
			kind,
			salt,
			running: Sha256::new(),
			pre_missing: 0,
			absorbed: 0,
		};
		let len = u32::try_from(head.len() + n_tail).expect("a statement under 2^32 bytes");
		core.absorb(&[TAG_KEY]);
		core.absorb(LABEL);
		core.absorb(&salt);
		core.absorb(&len.to_be_bytes());
		core.absorb(head);
		core.pre_missing = n_tail;
		Self::Observer(SpbcsObserver {
			core,
			buffer: [0; 64],
			index: 0,
		})
	}

	/// The proof salt of this transcript.
	pub const fn salt(&self) -> &[u8; SALT_BYTES] {
		match self {
			Self::Observer(o) => &o.core.salt,
			Self::Sampler(s) => &s.core.salt,
			Self::Moving => unreachable!(),
		}
	}
}

/// The transcript with a zero salt and an empty statement, in the build's stream kind: for the
/// library's own tests and for callers that bind their statement by observing it first. A proof
/// that is to be zero knowledge, or bound to a statement identifier, uses [`SpbcsChallenger::new`].
impl Default for SpbcsChallenger {
	fn default() -> Self {
		Self::new(StreamKind::of_build(), [0; SALT_BYTES], &[], 0)
	}
}

impl SpbcsObserver {
	fn flush(&mut self) {
		let (buffer, index) = (self.buffer, self.index);
		self.core.absorb(&buffer[..index]);
		self.index = 0;
	}

	fn into_sampler(mut self) -> SpbcsSampler {
		self.flush();
		assert_eq!(
			self.core.pre_missing, 0,
			"a challenge was asked for before the statement was absorbed in full"
		);
		let mut core = self.core;
		let key: [u8; KEY_BYTES] = core.running.clone().finalize().into();
		record(|| Event::Key(key));
		let mut reader = Reader::open(core.kind, &key, &core.salt);
		let block = reader.next_block();
		// The written-back digest is the stream's first 32 bytes: the item of this message.
		core.absorb(&block);
		SpbcsSampler {
			core,
			reader,
			block,
			index: 0,
			consumed: Vec::new(),
			closed: false,
		}
	}
}

impl SpbcsSampler {
	fn into_observer(mut self) -> SpbcsObserver {
		let consumed = std::mem::take(&mut self.consumed);
		self.closed = true;
		record(|| Event::Stream(consumed));
		SpbcsObserver {
			core: self.core.clone(),
			buffer: [0; 64],
			index: 0,
		}
	}
}

/// A transcript that ends on a verifier message still reports that message's stream to the
/// trace (measurement only).
impl Drop for SpbcsSampler {
	fn drop(&mut self) {
		if !self.closed {
			let consumed = std::mem::take(&mut self.consumed);
			record(|| Event::Stream(consumed));
		}
	}
}

impl Challenger for SpbcsChallenger {
	fn observer(&mut self) -> &mut impl BufMut {
		if let Self::Sampler(_) = self {
			let Self::Sampler(sampler) = std::mem::replace(self, Self::Moving) else {
				unreachable!()
			};
			*self = Self::Observer(sampler.into_observer());
		}
		match self {
			Self::Observer(observer) => observer,
			_ => unreachable!(),
		}
	}

	fn bind_statement(&mut self, salt: &[u8; SALT_BYTES], statement: &[u8]) {
		let (kind, pristine) = match self {
			Self::Observer(o) => (o.core.kind, o.index == 0 && o.core.absorbed == PREFIX_BYTES),
			Self::Sampler(s) => (s.core.kind, false),
			Self::Moving => unreachable!(),
		};
		assert!(pristine, "a statement is bound before any other transcript interaction");
		*self = Self::new(kind, *salt, statement, 0);
	}

	fn sampler(&mut self) -> &mut impl Buf {
		if let Self::Observer(_) = self {
			let Self::Observer(observer) = std::mem::replace(self, Self::Moving) else {
				unreachable!()
			};
			*self = Self::Sampler(observer.into_sampler());
		}
		match self {
			Self::Sampler(sampler) => sampler,
			_ => unreachable!(),
		}
	}
}

impl Buf for SpbcsSampler {
	fn remaining(&self) -> usize {
		usize::MAX
	}

	fn chunk(&self) -> &[u8] {
		&self.block[self.index..]
	}

	fn advance(&mut self, mut cnt: usize) {
		while cnt > 0 {
			let step = min(self.block.len() - self.index, cnt);
			self.consumed
				.extend_from_slice(&self.block[self.index..self.index + step]);
			self.index += step;
			cnt -= step;
			if self.index == self.block.len() {
				self.block = self.reader.next_block();
				self.index = 0;
			}
		}
	}
}

unsafe impl BufMut for SpbcsObserver {
	fn remaining_mut(&self) -> usize {
		usize::MAX
	}

	unsafe fn advance_mut(&mut self, mut cnt: usize) {
		while cnt > 0 {
			let step = min(self.buffer.len() - self.index, cnt);
			cnt -= step;
			self.index += step;
			if self.index == self.buffer.len() {
				self.flush();
			}
		}
	}

	fn chunk_mut(&mut self) -> &mut UninitSlice {
		let buffer = &mut self.buffer[self.index..];
		buffer.into()
	}
}

#[cfg(test)]
mod tests {
	use super::*;

	fn shake(input: &[u8], n: usize) -> Vec<u8> {
		let mut h = Shake256::default();
		h.update(input);
		let mut out = vec![0u8; n];
		h.finalize_xof().read(&mut out);
		out
	}

	/// The specification's transcript, written a second time from its text with whole-input
	/// hashes (no running state): the keys, streams and write-backs of a script.
	fn reference(
		kind: StreamKind,
		salt: &[u8; SALT_BYTES],
		statement: &[u8],
		script: &[(&[u8], usize)],
	) -> Vec<(Vec<u8>, Vec<u8>)> {
		let mut past = vec![TAG_KEY];
		past.extend_from_slice(LABEL);
		past.extend_from_slice(salt);
		past.extend_from_slice(&(statement.len() as u32).to_be_bytes());
		past.extend_from_slice(statement);
		let mut out = Vec::new();
		for (item, n) in script {
			past.extend_from_slice(item);
			let key = Sha256::digest(&past).to_vec();
			let mut point = vec![TAG_STREAM];
			point.extend_from_slice(&key);
			point.extend_from_slice(salt);
			let len = (*n).max(32);
			let stream = match kind {
				StreamKind::Shake256 => shake(&point, len),
				StreamKind::Sha256Ctr => {
					let mut y = Vec::new();
					let mut ctr = 0u32;
					while y.len() < len {
						let mut input = point.clone();
						input.extend_from_slice(&ctr.to_be_bytes());
						y.extend_from_slice(&Sha256::digest(&input));
						ctr += 1;
					}
					y.truncate(len);
					y
				}
			};
			past.extend_from_slice(&stream[..32]);
			out.push((key, stream[..*n].to_vec()));
		}
		out
	}

	fn run(
		kind: StreamKind,
		salt: &[u8; SALT_BYTES],
		head: &[u8],
		tail: &[u8],
		script: &[(&[u8], usize)],
	) -> Vec<Vec<u8>> {
		let mut challenger = SpbcsChallenger::new(kind, *salt, head, tail.len());
		challenger.observer().put_slice(tail);
		script
			.iter()
			.map(|(item, n)| {
				challenger.observer().put_slice(item);
				let mut out = vec![0u8; *n];
				// Read in uneven pieces: a message's challenges come from one stream.
				let (a, b) = out.split_at_mut(*n / 3);
				challenger.sampler().copy_to_slice(a);
				challenger.sampler().copy_to_slice(b);
				out
			})
			.collect()
	}

	#[test]
	fn every_key_and_stream_is_the_specifications() {
		let salt: [u8; SALT_BYTES] = std::array::from_fn(|i| i as u8 ^ 0x5a);
		let items: [&[u8]; 4] = [&[1, 2, 3], &[7u8; 200], &[], &[9u8; 64]];
		let script: Vec<(&[u8], usize)> =
			vec![(items[0], 32), (items[1], 713), (items[2], 4), (items[3], 96)];
		for kind in [StreamKind::Shake256, StreamKind::Sha256Ctr] {
			let got = run(kind, &salt, b"statement head", b"tail-bytes", &script);
			let want = reference(kind, &salt, b"statement headtail-bytes", &script);
			for (g, (_, w)) in got.iter().zip(&want) {
				assert_eq!(g, w);
			}
		}
	}

	#[test]
	fn the_write_back_is_the_first_32_stream_bytes_and_keys_are_traced() {
		let salt = [3u8; SALT_BYTES];
		trace::start();
		let got = run(StreamKind::Shake256, &salt, b"x", b"", &[(b"item", 40), (b"", 8)]);
		let events = trace::take();
		let want = reference(StreamKind::Shake256, &salt, b"x", &[(b"item", 40), (b"", 8)]);
		let keys = events
			.iter()
			.filter_map(|e| if let Event::Key(k) = e { Some(k.to_vec()) } else { None })
			.collect::<Vec<_>>();
		assert_eq!(keys, want.iter().map(|(k, _)| k.clone()).collect::<Vec<_>>());
		// The absorption after the first key begins with the first 32 bytes of its stream.
		let at = events.iter().position(|e| matches!(e, Event::Key(_))).unwrap();
		let Event::Absorb(back) = &events[at + 1] else {
			panic!("a write-back follows the key")
		};
		assert_eq!(&back[..32], &got[0][..32]);
	}

	#[test]
	fn any_byte_of_salt_statement_or_item_changes_every_later_key() {
		let salt = [0x11u8; SALT_BYTES];
		let head = b"head".to_vec();
		let tail = b"public-words".to_vec();
		let items: Vec<Vec<u8>> = vec![vec![1; 40], vec![2; 5], vec![3; 70]];
		let keys = |salt: &[u8; SALT_BYTES], head: &[u8], tail: &[u8], items: &[Vec<u8>]| {
			trace::start();
			let script = items.iter().map(|i| (i.as_slice(), 16)).collect::<Vec<_>>();
			run(StreamKind::Shake256, salt, head, tail, &script);
			trace::take()
				.into_iter()
				.filter_map(|e| if let Event::Key(k) = e { Some(k) } else { None })
				.collect::<Vec<_>>()
		};
		let base = keys(&salt, &head, &tail, &items);
		let all_differ = |other: &[[u8; 32]], from: usize| {
			assert_eq!(&other[..from], &base[..from]);
			assert!((from..3).all(|i| other[i] != base[i]));
		};
		for at in [0, 31, 63] {
			let mut s = salt;
			s[at] ^= 1;
			all_differ(&keys(&s, &head, &tail, &items), 0);
		}
		for at in 0..head.len() {
			let mut h = head.clone();
			h[at] ^= 0x80;
			all_differ(&keys(&salt, &h, &tail, &items), 0);
		}
		for at in 0..tail.len() {
			let mut t = tail.clone();
			t[at] ^= 1;
			all_differ(&keys(&salt, &head, &t, &items), 0);
		}
		for (i, item) in items.iter().enumerate() {
			for at in [0, item.len() - 1] {
				let mut changed = items.clone();
				changed[i][at] ^= 4;
				all_differ(&keys(&salt, &head, &tail, &changed), i);
			}
		}
	}

	#[test]
	fn the_part_tags_are_distinct_first_bytes() {
		// A leaf input begins with 0x21, a challenge input with 0x20, a stream point with 0x23:
		// no input of one part is an input of another.
		assert!(TAG_KEY != TAG_LEAF && TAG_KEY != TAG_STREAM && TAG_LEAF != TAG_STREAM);
		trace::start();
		run(StreamKind::Shake256, &[0; SALT_BYTES], b"", b"", &[(b"a", 4)]);
		let events = trace::take();
		let Event::Absorb(first) = &events[0] else { panic!() };
		assert_eq!(first[0], TAG_KEY);
		assert_eq!(&first[1..17], LABEL);
	}

	#[test]
	#[should_panic(expected = "before the statement was absorbed in full")]
	fn a_challenge_before_the_whole_statement_is_refused() {
		let mut challenger = SpbcsChallenger::new(StreamKind::Shake256, [0; SALT_BYTES], b"head", 16);
		challenger.observer().put_slice(&[0u8; 15]);
		let mut out = [0u8; 4];
		challenger.sampler().copy_to_slice(&mut out);
	}

	#[test]
	fn binding_a_statement_restarts_a_pristine_transcript_only() {
		let salt = [9u8; SALT_BYTES];
		let mut bound = SpbcsChallenger::default();
		bound.bind_statement(&salt, b"identifier");
		let mut direct = SpbcsChallenger::new(StreamKind::of_build(), salt, b"identifier", 0);
		let (mut a, mut b) = ([0u8; 40], [0u8; 40]);
		bound.sampler().copy_to_slice(&mut a);
		direct.sampler().copy_to_slice(&mut b);
		assert_eq!(a, b);
		let used = std::panic::catch_unwind(|| {
			let mut late = SpbcsChallenger::default();
			late.observer().put_slice(&[1]);
			let mut out = [0u8; 1];
			late.sampler().copy_to_slice(&mut out);
			late.bind_statement(&[0; SALT_BYTES], b"x");
		});
		assert!(used.is_err());
	}
}
