// Copyright 2024-2025 Irreducible Inc.

mod buffer;
mod hasher_challenger;
#[cfg(feature = "programmed-transcript")]
pub mod programmed;
mod sampling;
pub mod spbcs;

pub use buffer::*;
use bytes::{Buf, BufMut};
pub use hasher_challenger::HasherChallenger;
pub use sampling::*;
pub use spbcs::{SpbcsChallenger, StreamKind};

/// A Fiat-Shamir challenger that can observe prover messages and sample verifier randomness.
pub trait Challenger {
	/// Returns an infinite buffer for reading pseudo-random bytes.
	fn sampler(&mut self) -> &mut impl Buf;

	/// Returns and infinite buffer for writing data that the challenger observes.
	fn observer(&mut self) -> &mut impl BufMut;

	/// Binds a transcript that has done nothing yet to a statement and an 80-byte proof salt (security profile Y)
	/// (Yugen local change, VENDOR.md change 31). The spBCS challenger restarts itself with the
	/// salt and the statement in its challenge-input prefix; a challenger without such a prefix
	/// observes `salt || BE32(len) || statement`.
	fn bind_statement(&mut self, salt: &[u8; spbcs::SALT_BYTES], statement: &[u8]) {
		use bytes::BufMut;
		let observer = self.observer();
		observer.put_slice(salt);
		observer.put_slice(&(statement.len() as u32).to_be_bytes());
		observer.put_slice(statement);
	}
}
