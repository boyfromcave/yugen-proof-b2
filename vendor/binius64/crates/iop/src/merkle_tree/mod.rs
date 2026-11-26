// Copyright 2024-2025 Irreducible Inc.

// Yugen local addition (VENDOR.md change 45): counts for task T-1.
pub mod count;
mod error;
mod merkle_tree_vcs;
mod scheme;

pub use error::*;
pub use merkle_tree_vcs::*;
pub use scheme::BinaryMerkleTreeScheme;

/// Bits of salt hashed into every leaf of a hiding commitment.
///
/// Yugen local change (VENDOR.md change 4, zero-knowledge finding F-1). At the pin a leaf of a
/// zero-knowledge round oracle is the hash of two codeword symbols and nothing else, so the
/// digest of a leaf that is never opened is hidden only by the 128-bit mask symbol in it.
pub const LEAF_SALT_BITS: usize = 256;

/// Number of field elements that carry the salt of one leaf of a hiding commitment.
pub const fn leaf_salt_len<F: binius_field::BinaryField>() -> usize {
	leaf_salt_len_for::<F>(LEAF_SALT_BITS)
}

/// The salt lengths a parameter row may name, in bits (Yugen local change, VENDOR.md change 26).
///
/// 256 is `2 lambda` at `lambda = 128`, the length of Ben-Sasson, Chiesa, Spooner, "Interactive
/// Oracle Proofs", ePrint 2016/116, Section 3.2 (leaf `rho(v_i || r_i)`, `r_i` uniform in
/// `{0,1}^(2 lambda)`; Lemma 3.4). The longer lengths exist so that a row can adopt one without a
/// code change if a bound against quantum distinguishers requires it (no source covers that case
/// at 256 bits: `docs/zero-knowledge.md`, N7).
pub const LEAF_SALT_BITS_ALLOWED: [usize; 5] = [256, 384, 512, 576, 768];

/// Number of field elements that carry a salt of `salt_bits` bits: the bits rounded up to whole
/// elements, so the salt is never shorter than the row says (384 bits are two elements, 512
/// bits, of a 256-bit field).
pub const fn leaf_salt_len_for<F: binius_field::BinaryField>(salt_bits: usize) -> usize {
	salt_bits.div_ceil(F::N_BITS)
}
