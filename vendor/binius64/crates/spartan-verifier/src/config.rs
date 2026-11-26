// Copyright 2025 Irreducible Inc.

use binius_field::{BinaryField1b, arch::ChallengeField};
pub use binius_hash::{StdCompression, StdDigest};

/// The default [`binius_transcript::fiat_shamir::Challenger`] implementation.
// Yugen local change (VENDOR.md change 31): the spBCS transcript.
pub type StdChallenger = binius_transcript::fiat_shamir::SpbcsChallenger;

pub type B1 = BinaryField1b;
/// The challenge field. The name is the pin's; with the `challenge256` feature of `binius-field`
/// it is the 256-bit field (VENDOR.md change 16).
pub type B128 = ChallengeField;
