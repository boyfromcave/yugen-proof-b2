// Copyright 2026 The Binius Developers

//! Blake3 leaf hash and two-to-one compression for Merkle tree constructions.
//!
//! The compression is a plain Blake3 hash of the two children concatenated.
//! The batched kernels a prover wants live in the prover-side crate, not here.

use digest::Output;

use crate::{compress::CompressionFunction, suite::HashSuite};

/// A two-to-one compression function that hashes the concatenation of its inputs with Blake3.
#[derive(Debug, Clone, Default)]
pub struct Blake3Compression;

impl CompressionFunction<Output<blake3::Hasher>, 2> for Blake3Compression {
	fn compress(&self, input: [Output<blake3::Hasher>; 2]) -> Output<blake3::Hasher> {
		// Yugen local change (VENDOR.md change 32): an inner node is BLAKE3
		// `derive_key(NODE_CONTEXT, left || right)`.
		let mut hasher = blake3::Hasher::new_derive_key(NODE_CONTEXT);
		hasher.update(input[0].as_slice());
		hasher.update(input[1].as_slice());
		(*hasher.finalize().as_bytes()).into()
	}
}

/// Blake3 leaves and a Blake3 compression function for inner nodes.
/// The context of every inner Merkle node (`yugen-proofs/docs/decision-b-merkle-hash.md`
/// H-1.7): a node is BLAKE3 `derive_key(NODE_CONTEXT, left || right)`.
pub const NODE_CONTEXT: &str = "Yugen 2026-11-19 spBCS system B Merkle node v1";

/// The context of every Merkle leaf: a leaf is BLAKE3
/// `derive_key(LEAF_CONTEXT, ser(values) || salt)`.
pub const LEAF_CONTEXT: &str = "Yugen 2026-11-19 spBCS system B Merkle leaf v1";

/// BLAKE3's `DERIVE_KEY_CONTEXT` and `DERIVE_KEY_MATERIAL` flags.
pub const DERIVE_KEY_CONTEXT: u32 = 1 << 5;
pub const DERIVE_KEY_MATERIAL: u32 = 1 << 6;

const IV: [u32; 8] = [
	0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
];
const PERMUTATION: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];

/// One BLAKE3 compression, truncated to its first eight output words: a second implementation,
/// written from the specification's reference code (O'Connor, Aumasson, Neves, Wilcox-O'Hearn,
/// "BLAKE3: one function, fast everywhere", section 2.2 and the reference implementation's
/// `compress`), used here for the context keys, which the `blake3` crate does not export, and
/// by the known-answer tests.
pub fn compress(cv: &[u32; 8], block: &[u8; 64], counter: u64, block_len: u32, flags: u32) -> [u32; 8] {
	let mut m: [u32; 16] =
		std::array::from_fn(|i| u32::from_le_bytes(block[4 * i..4 * i + 4].try_into().expect("four bytes")));
	let mut v = [
		cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7], IV[0], IV[1], IV[2], IV[3],
		counter as u32, (counter >> 32) as u32, block_len, flags,
	];
	fn g(v: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, x: u32, y: u32) {
		v[a] = v[a].wrapping_add(v[b]).wrapping_add(x);
		v[d] = (v[d] ^ v[a]).rotate_right(16);
		v[c] = v[c].wrapping_add(v[d]);
		v[b] = (v[b] ^ v[c]).rotate_right(12);
		v[a] = v[a].wrapping_add(v[b]).wrapping_add(y);
		v[d] = (v[d] ^ v[a]).rotate_right(8);
		v[c] = v[c].wrapping_add(v[d]);
		v[b] = (v[b] ^ v[c]).rotate_right(7);
	}
	for round in 0..7 {
		g(&mut v, 0, 4, 8, 12, m[0], m[1]);
		g(&mut v, 1, 5, 9, 13, m[2], m[3]);
		g(&mut v, 2, 6, 10, 14, m[4], m[5]);
		g(&mut v, 3, 7, 11, 15, m[6], m[7]);
		g(&mut v, 0, 5, 10, 15, m[8], m[9]);
		g(&mut v, 1, 6, 11, 12, m[10], m[11]);
		g(&mut v, 2, 7, 8, 13, m[12], m[13]);
		g(&mut v, 3, 4, 9, 14, m[14], m[15]);
		if round < 6 {
			m = std::array::from_fn(|i| m[PERMUTATION[i]]);
		}
	}
	std::array::from_fn(|i| v[i] ^ v[i + 8])
}

/// The context key of a context of at most 64 bytes: stage 1 of `derive_key`, one compression
/// from the IV with flags `CHUNK_START | CHUNK_END | ROOT | DERIVE_KEY_CONTEXT`.
pub fn context_key_words(context: &str) -> [u32; 8] {
	let bytes = context.as_bytes();
	assert!(bytes.len() <= 64, "precondition: a context of one block");
	let mut block = [0u8; 64];
	block[..bytes.len()].copy_from_slice(bytes);
	compress(&IV, &block, 0, bytes.len() as u32, 1 | 2 | 8 | DERIVE_KEY_CONTEXT)
}

/// The words of `K_node`, the chaining value a node's one compression starts from.
pub fn node_key_words() -> [u32; 8] {
	static KEY: std::sync::LazyLock<[u32; 8]> = std::sync::LazyLock::new(|| context_key_words(NODE_CONTEXT));
	*KEY
}

/// The words of `K_leaf`.
pub fn leaf_key_words() -> [u32; 8] {
	static KEY: std::sync::LazyLock<[u32; 8]> = std::sync::LazyLock::new(|| context_key_words(LEAF_CONTEXT));
	*KEY
}

/// Flags of the one compression of a node: `CHUNK_START | CHUNK_END | ROOT |
/// DERIVE_KEY_MATERIAL` = `0x4b`.
pub const NODE_FLAGS: u32 = 1 | 2 | 8 | DERIVE_KEY_MATERIAL;

#[derive(Debug, Clone, Default)]
pub struct Blake3HashSuite;

impl HashSuite for Blake3HashSuite {
	type LeafHash = blake3::Hasher;
	type Compression = Blake3Compression;

	/// A leaf is BLAKE3 `derive_key(LEAF_CONTEXT, ser(values) || salt)`, with no tag byte: the
	/// context separates, and a tag byte would add one compression to every leaf whose length
	/// is a multiple of 64 bytes (VENDOR.md change 32).
	fn leaf_hasher() -> Self::LeafHash {
		blake3::Hasher::new_derive_key(LEAF_CONTEXT)
	}
}

#[cfg(test)]
mod tests {
	use rand::{RngExt, SeedableRng, rngs::StdRng};

	use super::*;

	fn hex(bytes: &[u8]) -> String {
		bytes.iter().map(|b| format!("{b:02x}")).collect()
	}

	fn words_bytes(words: [u32; 8]) -> Vec<u8> {
		words.iter().flat_map(|w| w.to_le_bytes()).collect()
	}

	#[test]
	fn a_node_and_a_leaf_are_the_reference_crates_derive_key() {
		// Acceptance (i) of decision-b-merkle-hash.md H-1.7.
		let mut rng = StdRng::seed_from_u64(0);
		let left: [u8; 32] = rng.random();
		let right: [u8; 32] = rng.random();
		let mut both = [0u8; 64];
		both[..32].copy_from_slice(&left);
		both[32..].copy_from_slice(&right);
		let node = Blake3Compression.compress([left.into(), right.into()]);
		assert_eq!(node.as_slice(), blake3::derive_key(NODE_CONTEXT, &both));
		// The same node as one compression of this file's second implementation, from K_node,
		// with flags 0x4b.
		assert_eq!(NODE_FLAGS, 0x4b);
		assert_eq!(node.as_slice(), words_bytes(compress(&node_key_words(), &both, 0, 64, NODE_FLAGS)));

		for len in [32usize, 64, 128, 192, 320, 1024] {
			let leaf: Vec<u8> = (0..len).map(|i| (i * 7) as u8).collect();
			let mut hasher = <Blake3HashSuite as HashSuite>::leaf_hasher();
			hasher.update(&leaf);
			assert_eq!(hasher.finalize().as_bytes(), &blake3::derive_key(LEAF_CONTEXT, &leaf));
		}
	}

	#[test]
	fn a_leaf_encoding_never_collides_with_a_node_input() {
		// Acceptance (ii): the same 64 bytes as a leaf and as a node give different digests, and
		// neither is the plain hash or the keyed hash of those bytes.
		let bytes: [u8; 64] = std::array::from_fn(|i| i as u8);
		let node = blake3::derive_key(NODE_CONTEXT, &bytes);
		let leaf = blake3::derive_key(LEAF_CONTEXT, &bytes);
		assert_ne!(node, leaf);
		assert_ne!(node, *blake3::hash(&bytes).as_bytes());
		assert_ne!(leaf, *blake3::hash(&bytes).as_bytes());
		assert_ne!(node_key_words(), leaf_key_words());
	}

	#[test]
	fn known_answers() {
		// Computed with the `blake3` crate (the reference implementation's Rust crate) and with
		// this file's `compress`; written out so another implementation can check itself.
		assert_eq!(hex(&words_bytes(node_key_words())), K_NODE_HEX);
		assert_eq!(hex(&words_bytes(leaf_key_words())), K_LEAF_HEX);
		let left: [u8; 32] = std::array::from_fn(|i| i as u8);
		let right: [u8; 32] = std::array::from_fn(|i| 0x80 + i as u8);
		assert_eq!(hex(Blake3Compression.compress([left.into(), right.into()]).as_slice()), NODE_KAT_HEX);
		let leaf: Vec<u8> = (0..128u8).collect();
		assert_eq!(hex(&blake3::derive_key(LEAF_CONTEXT, &leaf)), LEAF_KAT_HEX);
	}

	const K_NODE_HEX: &str = "02e6ff37444ae8befc9ddc0505d3bd40a1b3d9924b45d148905602e214e51cc8";
	const K_LEAF_HEX: &str = "f8f115b975526ca1c5cf5a1196ff0987c98a2f9ac6debfc3c0afc5aa96faf3dc";
	const NODE_KAT_HEX: &str = "54d247a6533094b11cafe996e71904ea49820634746b74cac7c46a8a522002c6";
	const LEAF_KAT_HEX: &str = "d3c682446c4bd9462df13593e1ee3b5ce9969839becda8ad0c54ac3ef75e9247";
}
