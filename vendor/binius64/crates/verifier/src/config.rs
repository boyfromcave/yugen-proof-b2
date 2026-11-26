// Copyright 2025 Irreducible Inc.
//! Specifies standard trait implementations and parameters.

use binius_core::word::Word;
use binius_field::{BinaryField, BinaryField1b, arch::ChallengeField, Rijndael8b};
use binius_hash::StdDigest;
use binius_transcript::fiat_shamir::{Challenger, HasherChallenger};
use binius_utils::checked_arithmetics::checked_log_2;

// Exports the binary fields that this system uses
pub type B1 = BinaryField1b;
/// The challenge field. The name is the pin's; with the `challenge256` feature of `binius-field`
/// it is the 256-bit field (VENDOR.md change 16).
pub type B128 = ChallengeField;

/// The intention of this trait is to capture the moment when a StandardChallenger type is changed.
pub trait ChallengerWithName: Challenger {
	const NAME: &'static str;
}

impl ChallengerWithName for HasherChallenger<StdDigest> {
	const NAME: &'static str = "HasherChallenger<Sha256>";
}

impl ChallengerWithName for binius_transcript::fiat_shamir::SpbcsChallenger {
	const NAME: &'static str = "Yugen/spBCS/B/v1";
}

/// The default [`binius_transcript::fiat_shamir::Challenger`] implementation.
// Yugen local change (VENDOR.md change 31): the spBCS transcript.
pub type StdChallenger = binius_transcript::fiat_shamir::SpbcsChallenger;

/// log2 of the number of [`Word`]s packed into one field element.
///
/// The words of one cell (VENDOR.md change 27): the field's bits over 64 in the pin's and the
/// all-256-bit builds, two under form T (`binius-field/cell128`).
pub const LOG_WORDS_PER_ELEM: usize = checked_log_2(binius_field::arch::CELL_WORDS);

/// log2 of the bits of one cell: the packing coordinates of a trace claim's point, and log2 of
/// the length of a ring-switch message.
pub const LOG_CELL_BITS: usize = LOG_WORDS_PER_ELEM + Word::LOG_BITS;

pub const PROVER_SMALL_FIELD_ZEROCHECK_CHALLENGES: [Rijndael8b; 3] = [
	Rijndael8b::new(0x2),
	Rijndael8b::new(0x4),
	Rijndael8b::new(0x10),
];
