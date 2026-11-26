// Copyright 2026 The Ycash developers
// Yugen local addition (VENDOR.md change 45).

//! Counts of what a native verifier does with Merkle commitments on this thread: hash calls by
//! kind at the two places a digest is computed, and one record a commitment, a multi-opening
//! and a full opening. Off unless [`start`] was called; nothing is read back by any verifier,
//! so no proof and no verdict depends on it.
//!
//! Provenance: Original (the Ycash developers, 2026): a measurement aid for task T-1 of
//! `yugen-proofs/docs/decision-qrom-counting.md` section 7.6.

use std::cell::RefCell;

/// One thing the verifier's Merkle channel did.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Event {
	/// A root was read (it is a prover message's oracle string). `keys`: verifier messages the
	/// spBCS transcript had opened before it, when that transcript is traced.
	Commit { depth: usize, leaf_size: usize, salt_size: usize, keys: usize },
	/// A multi-opening: `records` indices asked, `distinct` of them hashed (a repeated index is
	/// served from its first occurrence), against the layer at `layer_depth`.
	Openings { depth: usize, leaf_size: usize, salt_size: usize, layer_depth: usize, records: usize, distinct: usize },
	/// A committed vector received in full and its tree rebuilt.
	Vector { depth: usize, leaf_size: usize },
}

/// The counts since [`start`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Log {
	/// Leaf-hash calls (one call a whole leaf input).
	pub leaf_hashes: usize,
	/// Node-hash calls (one call a pair of digests).
	pub node_hashes: usize,
	pub events: Vec<Event>,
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

pub(crate) fn leaf() {
	with(|log| log.leaf_hashes += 1);
}

pub(crate) fn node() {
	with(|log| log.node_hashes += 1);
}

pub(crate) fn event(event: impl FnOnce() -> Event) {
	with(|log| log.events.push(event()));
}
