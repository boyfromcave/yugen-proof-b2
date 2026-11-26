// Copyright 2026 The Ycash developers
// Yugen local addition (VENDOR.md change 45).

//! Counts of what a recorded verifier does, taken while its circuit is recorded on this thread:
//! verifier messages of the in-circuit spBCS transcript (bytes absorbed before each, stream
//! bytes read), Keccak-f permutations, Merkle hash gadgets by kind, and one record a
//! commitment, a cap layer, a multi-opening and a full opening. Gadgets emitted while a query
//! group's circuit is recorded are counted apart (`group`): that circuit is instantiated once a
//! group. Off unless [`start`] was called; no gate depends on it.
//!
//! Provenance: Original (the Ycash developers, 2026): a measurement aid for task T-1 of
//! `yugen-proofs/docs/decision-qrom-counting.md` section 7.6.

use std::cell::RefCell;

/// One verifier message of an in-circuit transcript.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Message {
	/// Bytes the running challenge input held when the key was taken.
	pub absorbed: usize,
	/// Stream bytes the message's challenges read (the write-back reads the first 32 besides).
	pub stream_bytes: usize,
}

/// Hash gadgets by kind: one a whole leaf input, one a pair of digests.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Hashes {
	pub leaf: usize,
	pub node: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Event {
	/// A root was read and absorbed; `messages` verifier messages had been opened before it.
	Commit { depth: usize, leaf_size: usize, salt_size: usize, messages: usize },
	/// A cap layer read and folded to its root (outside a group).
	Layer { depth: usize, layer_depth: usize },
	/// A multi-opening of `records` places; `in_group`: inside a query group's circuit.
	Openings { depth: usize, leaf_size: usize, salt_size: usize, layer_depth: usize, records: usize, in_group: bool },
	/// A committed vector received in full and its tree rebuilt.
	Vector { depth: usize, leaf_size: usize },
	/// The query phase handed to groups: `n_queries` in groups of `unit`, `places` verified;
	/// `messages` verifier messages had been opened (the last of them drew the indices).
	Groups { unit: usize, n_queries: usize, places: usize, messages: usize },
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Log {
	pub messages: Vec<Message>,
	pub permutations: usize,
	/// Gadgets of the recording itself (the residue of a recording with query groups).
	pub residue: Hashes,
	/// Gadgets of one query group's circuit.
	pub group: Hashes,
	pub events: Vec<Event>,
	in_group: bool,
}

thread_local! {
	static LOG: RefCell<Option<Log>> = const { RefCell::new(None) };
}

/// Starts counting on this thread, dropping any earlier count.
pub fn start() {
	LOG.with(|log| *log.borrow_mut() = Some(Log::default()));
}

/// Stops counting and returns the counts.
pub fn take() -> Log {
	LOG.with(|log| log.borrow_mut().take()).unwrap_or_default()
}

fn with(f: impl FnOnce(&mut Log)) {
	LOG.with(|log| {
		if let Some(log) = log.borrow_mut().as_mut() {
			f(log);
		}
	});
}

pub(crate) fn message(absorbed: usize) {
	with(|log| log.messages.push(Message { absorbed, stream_bytes: 0 }));
}

pub(crate) fn stream_bytes(n: usize) {
	with(|log| {
		if let Some(message) = log.messages.last_mut() {
			message.stream_bytes += n;
		}
	});
}

pub(crate) fn permutation() {
	with(|log| log.permutations += 1);
}

pub(crate) fn leaf(n: usize) {
	with(|log| if log.in_group { log.group.leaf += n } else { log.residue.leaf += n });
}

pub(crate) fn node(n: usize) {
	with(|log| if log.in_group { log.group.node += n } else { log.residue.node += n });
}

pub(crate) fn in_group(on: bool) {
	with(|log| log.in_group = on);
}

pub(crate) fn is_in_group() -> bool {
	LOG.with(|log| log.borrow().as_ref().is_some_and(|log| log.in_group))
}

pub(crate) fn n_messages() -> usize {
	LOG.with(|log| log.borrow().as_ref().map_or(0, |log| log.messages.len()))
}

pub(crate) fn event(event: impl FnOnce() -> Event) {
	with(|log| log.events.push(event()));
}
