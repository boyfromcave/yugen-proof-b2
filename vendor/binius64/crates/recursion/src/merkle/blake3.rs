// Copyright 2026 The Ycash developers

//! The Merkle gadgets' hash rules when the committing scheme is BLAKE3
//! (`binius_hash::Blake3HashSuite`; Yugen local change, VENDOR.md change 28).
//!
//! - A leaf is BLAKE3 `derive_key(LEAF_CONTEXT, ser(values) || salt)` over its elements, sixteen
//!   bytes each (salt elements included), with no tag byte.
//! - An inner node is BLAKE3 `derive_key(NODE_CONTEXT, left || right)`. A 64-byte message is one
//!   block, so the framed call is exactly one compression: chaining value = the context key's
//!   eight words (`binius_hash::blake3::node_key_words`, a constant), counter 0, block length
//!   64, flags `CHUNK_START | CHUNK_END | ROOT | DERIVE_KEY_MATERIAL` (0x4b). It is a whole call
//!   of a mode the BLAKE3 specification defines, not a bare compression (VENDOR.md change 32;
//!   `yugen-proofs/docs/decision-b-merkle-hash.md` H-1.7).
//!
//! BLAKE3 is O'Connor, Aumasson, Neves, Wilcox-O'Hearn, "BLAKE3: one function, fast everywhere"
//! (specification of 2020); the compression gadgets are the pin's (`binius_circuits::blake3`).
//! What is new here is their use as the Merkle rules of the recursion gadgets.
//!
//! # Digest convention
//!
//! A digest rides on four wires; wire `j` is digest bytes `8j` to `8j + 8` read little-endian,
//! which is the tape's own word order and two of BLAKE3's little-endian 32-bit words:
//!
//! ```text
//!     bits  0..32 :  word 2j
//!     bits 32..64 :  word 2j + 1
//! ```
//!
//! So a node's block and a node's output are rewiring (shifts and exclusive-ors), with no byte
//! reversal anywhere.
//!
//! # Cost (AND constraints; pinned by `merkle::tests_blake3`)
//!
//! | what                                   | AND            |
//! | -------------------------------------- | -------------- |
//! | one inner node on its own core         | 192            |
//! | two inner nodes sharing a core         | 168 per node   |
//! | a leaf of at most 64 bytes, alone      | 192            |
//! | two leaves of exactly 64 bytes, shared | 168 per leaf   |
//! | a leaf of `b` blocks, `b` even         | 168 per block  |
//!
//! against 364 for one SHA-256 compression and 377 to 380 for a SHA-256 node.

use std::array;

use binius_circuits::{
	blake3::{blake3_compress, blake3_compress_2x, blake3_hash_fixed, with_derive_key_material},
	util::clear_high_bits,
};
use binius_core::Word;
use binius_frontend::{CircuitBuilder, Wire};

use super::{DIGEST_WORDS, Digest, ELEMENT_BYTES, Element};

/// Flags of the one compression that hashes a message of at most one block.
const NODE_FLAGS: u32 = binius_hash::blake3::NODE_FLAGS;

/// The wire values a [`Digest`] carries for a given 32-byte digest.
pub fn digest_words(bytes: &[u8; 32]) -> [u64; DIGEST_WORDS] {
	array::from_fn(|j| {
		u64::from_le_bytes(bytes[8 * j..8 * j + 8].try_into().expect("the slice spans eight bytes"))
	})
}

/// The eight little-endian 32-bit words of a digest, each alone in the low half of its wire.
fn digest_le_words(builder: &CircuitBuilder, digest: Digest) -> [Wire; 8] {
	array::from_fn(|k| {
		let packed = digest[k / 2];
		if k.is_multiple_of(2) { clear_high_bits(builder, packed, 32) } else { builder.shr(packed, 32) }
	})
}

/// Packs eight 32-bit words (low halves; the high halves are discarded) into a [`Digest`].
fn pack_low(builder: &CircuitBuilder, words: &[Wire; 8]) -> Digest {
	array::from_fn(|j| {
		builder.bxor(clear_high_bits(builder, words[2 * j], 32), builder.shl(words[2 * j + 1], 32))
	})
}

/// Packs the high halves of eight two-lane words into a [`Digest`].
fn pack_high(builder: &CircuitBuilder, words: &[Wire; 8]) -> Digest {
	array::from_fn(|j| {
		builder.bxor(builder.shr(words[2 * j], 32), builder.shl(builder.shr(words[2 * j + 1], 32), 32))
	})
}

/// The little-endian message words of a leaf's elements, each alone in the low half of a wire.
fn leaf_le_words(builder: &CircuitBuilder, values: &[Element]) -> Vec<Wire> {
	let mut words = Vec::with_capacity(values.len() * 4);
	for &[lo, hi] in values {
		for half in [lo, hi] {
			words.push(clear_high_bits(builder, half, 32));
			words.push(builder.shr(half, 32));
		}
	}
	words
}

/// The 16 message words of an inner node: left child's words, then the right child's.
fn node_block(builder: &CircuitBuilder, left: Digest, right: Digest) -> [Wire; 16] {
	let (left, right) = (digest_le_words(builder, left), digest_le_words(builder, right));
	array::from_fn(|k| if k < 8 { left[k] } else { right[k - 8] })
}

/// The BLAKE3 hashes of two independent 64-byte blocks, as the two lanes of one core.
fn one_block_2x(builder: &CircuitBuilder, blocks: [[Wire; 16]; 2], key: [u32; 8]) -> [Digest; 2] {
	let dup = |value: u32| builder.add_constant(Word(value as u64 | ((value as u64) << 32)));
	// Lane 0 in the low half, lane 1 in the high half; the low halves are clean by construction
	// and the shift drops whatever lane 1's wire carried above its word.
	let block = array::from_fn(|k| builder.bxor(blocks[0][k], builder.shl(blocks[1][k], 32)));
	let cv = array::from_fn(|i| dup(key[i]));
	let zero = builder.add_constant(Word::ZERO);
	let out = blake3_compress_2x(builder, cv, block, zero, zero, dup(64), dup(NODE_FLAGS));
	[pack_low(builder, &out), pack_high(builder, &out)]
}

/// The digest of one leaf: BLAKE3 over its elements, sixteen little-endian bytes each.
pub fn leaf_digest(builder: &CircuitBuilder, values: &[Element]) -> Digest {
	assert!(!values.is_empty(), "precondition: a leaf must hold at least one element");
	let words = leaf_le_words(builder, values);
	let key = binius_hash::blake3::leaf_key_words().map(|word| builder.add_constant(Word(word as u64)));
	let out = with_derive_key_material(|| {
		blake3_hash_fixed(builder, Some(key), &words, values.len() * ELEMENT_BYTES)
	});
	pack_low(builder, &out)
}

/// The digests of two equal-size leaves. Leaves of exactly one block share a core; longer
/// leaves already fill both lanes with their own consecutive blocks.
pub(super) fn leaf_digest_2x(builder: &CircuitBuilder, values: [&[Element]; 2]) -> [Digest; 2] {
	assert!(!values[0].is_empty(), "precondition: a leaf must hold at least one element");
	assert_eq!(
		values[0].len(),
		values[1].len(),
		"precondition: both leaves must hold the same number of elements"
	);
	if values[0].len() * ELEMENT_BYTES == 64 {
		// One block each: the same single compression as a node, from the leaf context key.
		let blocks = values.map(|v| {
			let words = leaf_le_words(builder, v);
			array::from_fn(|k| words[k])
		});
		one_block_2x(builder, blocks, binius_hash::blake3::leaf_key_words())
	} else {
		values.map(|v| leaf_digest(builder, v))
	}
}

/// One inner Merkle node: the BLAKE3 hash of its two child digests concatenated.
pub fn compress_node(builder: &CircuitBuilder, left: Digest, right: Digest) -> Digest {
	let block = node_block(builder, left, right);
	let key = binius_hash::blake3::node_key_words();
	let cv = array::from_fn(|i| builder.add_constant(Word(key[i] as u64)));
	let out = blake3_compress(
		builder,
		cv,
		block,
		builder.add_constant(Word::ZERO),
		builder.add_constant(Word(64)),
		builder.add_constant(Word(NODE_FLAGS as u64)),
	);
	pack_low(builder, &out)
}

/// Two inner Merkle nodes at once, as the two lanes of one compression.
pub(super) fn compress_node_2x(builder: &CircuitBuilder, nodes: [(Digest, Digest); 2]) -> [Digest; 2] {
	one_block_2x(
		builder,
		nodes.map(|(left, right)| node_block(builder, left, right)),
		binius_hash::blake3::node_key_words(),
	)
}
