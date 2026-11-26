// Copyright 2024-2025 Irreducible Inc.

use cfg_if::cfg_if;

use crate::{BinaryField1b, PackedSubfield};

cfg_if! {
	if #[cfg(target_arch = "x86_64")] {
		cfg_if! {
			if #[cfg(target_feature = "avx512f")] {
				pub type OptimalPackedB128 = crate::PackedGhash4x128b;

			} else if #[cfg(target_feature = "avx2")] {
				pub type OptimalPackedB128 = crate::PackedGhash2x128b;

			} else if #[cfg(target_feature = "sse2")] {
				pub type OptimalPackedB128 = crate::PackedGhash1x128b;
			}
		}
	} else if #[cfg(all(target_arch = "aarch64", target_feature = "neon", target_feature = "aes"))] {
		pub type OptimalPackedB128 = crate::PackedGhash1x128b;

	} else {
		pub type OptimalPackedB128 = crate::PackedGhash1x128b;
	}
}

pub type OptimalB128 = crate::Ghash128b;
pub type OptimalPackedB1 = PackedSubfield<OptimalPackedB128, BinaryField1b>;

// Yugen (VENDOR.md change 16): the field the proof system draws its challenges from and packs its
// trace into. Without the `challenge256` feature it is the pin's GHASH field.
cfg_if! {
	if #[cfg(feature = "challenge256")] {
		pub type ChallengeField = crate::GhashSq256b;
		pub type OptimalPackedChallenge = crate::PackedGhashSq1x256b;
	} else {
		pub type ChallengeField = crate::Ghash128b;
		pub type OptimalPackedChallenge = OptimalPackedB128;
	}
}

impl From<crate::Rijndael8b> for crate::GhashSq256b {
	#[inline]
	fn from(value: crate::Rijndael8b) -> Self {
		Self::from(crate::Ghash128b::from(value))
	}
}

/// The GHASH element with these coordinates, embedded (the coefficient of `1`). The BinMul
/// reduction builds its tables through this.
impl From<u128> for crate::GhashSq256b {
	#[inline]
	fn from(value: u128) -> Self {
		Self::from(crate::Ghash128b::new(value))
	}
}

/// The challenge field element whose coordinates over GF(2) are the bits of `words`, least
/// significant word first (`words.len()` is `ChallengeField::N_BITS / 64`).
#[inline]
pub fn challenge_from_words(words: &[u64]) -> ChallengeField {
	#[cfg(feature = "challenge256")]
	{
		bytemuck::cast::<[u64; 4], crate::GhashSq256b>([words[0], words[1], words[2], words[3]])
	}
	#[cfg(not(feature = "challenge256"))]
	{
		crate::Ghash128b::new((words[0] as u128) | ((words[1] as u128) << 64))
	}
}

/// Inverse of [`challenge_from_words`].
#[inline]
pub fn challenge_to_words(elem: ChallengeField) -> [u64; CHALLENGE_WORDS] {
	#[cfg(feature = "challenge256")]
	{
		bytemuck::cast::<crate::GhashSq256b, [u64; 4]>(elem)
	}
	#[cfg(not(feature = "challenge256"))]
	{
		let v = u128::from(elem.val());
		[v as u64, (v >> 64) as u64]
	}
}

/// 64-bit words per challenge field element.
pub const CHALLENGE_WORDS: usize = if cfg!(feature = "challenge256") { 4 } else { 2 };

/// 64-bit words packed into one cell of the trace (Yugen local change, VENDOR.md change 27).
///
/// A cell is an element of the challenge field. In the pin's build and in the all-256-bit build
/// it is filled (2 and 4 words). With `cell128` on top of `challenge256` it holds two words, an
/// element of the GHASH subfield, and its upper two words are zero: the mixed form T.
pub const CELL_WORDS: usize = cell_words_of(CHALLENGE_WORDS * 64);

/// log2 of the bits of one cell: the number of packing coordinates of a trace claim's point.
pub const LOG_CELL_BITS: usize = (CELL_WORDS * 64).ilog2() as usize;

/// Words packed into one cell of a field of `n_bits` bits in this build.
pub const fn cell_words_of(n_bits: usize) -> usize {
	if cfg!(feature = "cell128") && n_bits > 128 { 2 } else { n_bits / 64 }
}

/// The cell holding `words` (at most [`CELL_WORDS`]; missing words are zero).
#[inline]
pub fn cell_from_words(words: &[u64]) -> ChallengeField {
	let mut padded = [0u64; CHALLENGE_WORDS];
	padded[..words.len()].copy_from_slice(words);
	challenge_from_words(&padded)
}

#[cfg(test)]
mod challenge_tests {
	use super::*;

	#[test]
	fn words_round_trip_and_layout() {
		let words = [1u64, 2, 3, 4];
		let elem = challenge_from_words(&words[..CHALLENGE_WORDS]);
		assert_eq!(&challenge_to_words(elem)[..], &words[..CHALLENGE_WORDS]);
		// The 256-bit layout is (coefficient of 1, coefficient of Y), each a GHASH element with its
		// low word first.
		let sq = bytemuck::cast::<[u64; 4], crate::GhashSq256b>(words);
		assert_eq!(sq, crate::GhashSq256b::from(crate::arch::m256_from_u128s(1 | (2 << 64), 3 | (4 << 64))));
	}
}
