// Copyright 2024-2025 Irreducible Inc.

use std::{borrow::Borrow, cmp::min};

use binius_utils::{SerializationError, SerializeBytes};
use bytes::{BufMut, buf::UninitSlice};
use digest::{
	Digest, Output,
	block_api::{Block, BlockSizeUser},
};

/// Adapter that wraps [`Digest`] references and exposes the [`BufMut`] interface.
///
/// This adapter is useful so that structs that implement [`SerializeBytes`] can be serialized
/// directly to a hasher.
#[derive(Debug)]
pub struct HashBuffer<'a, D: Digest + BlockSizeUser> {
	digest: &'a mut D,
	block: Block<D>,
	/// Invariant: `index` is always strictly less than `D::block_size()`.
	index: usize,
}

impl<'a, D: Digest + BlockSizeUser> HashBuffer<'a, D> {
	pub fn new(digest: &'a mut D) -> Self {
		Self {
			digest,
			block: <Block<D>>::default(),
			index: 0,
		}
	}

	fn flush(&mut self) {
		self.digest.update(&self.block.as_slice()[..self.index]);
		self.index = 0;
	}
}

// The buffer trait is unsafe to implement, so this is the crate's one exception to its ban.
// The obligation is that the advertised capacity is really writable.
// That holds because the write cursor never passes the end of the block it is filling.
#[allow(unsafe_code)]
unsafe impl<D: Digest + BlockSizeUser> BufMut for HashBuffer<'_, D> {
	fn remaining_mut(&self) -> usize {
		usize::MAX
	}

	unsafe fn advance_mut(&mut self, mut cnt: usize) {
		while cnt > 0 {
			let remaining = min(<D as BlockSizeUser>::block_size() - self.index, cnt);
			cnt -= remaining;
			self.index += remaining;
			if self.index == <D as BlockSizeUser>::block_size() {
				self.flush();
			}
		}
	}

	fn chunk_mut(&mut self) -> &mut UninitSlice {
		let buffer = &mut self.block[self.index..];
		buffer.into()
	}
}

impl<D: Digest + BlockSizeUser> Drop for HashBuffer<'_, D> {
	fn drop(&mut self) {
		self.flush();
	}
}

/// Hashes a sequence of serializable items.
pub fn hash_serialize<T, D>(
	items: impl IntoIterator<Item = impl Borrow<T>>,
) -> Result<Output<D>, SerializationError>
where
	T: SerializeBytes,
	D: Digest + BlockSizeUser,
{
	let mut hasher = D::new();
	{
		let mut buffer = HashBuffer::new(&mut hasher);
		for item in items {
			item.borrow().serialize(&mut buffer)?;
		}
	}
	Ok(hasher.finalize())
}

/// The part tag every Merkle leaf input begins with (Yugen local change, VENDOR.md change 32;
/// `yugen-proofs/docs/qrom-compilation.md` section 2.2, system B: a leaf is
/// `H(0x21 || ser(values) || salt)`).
pub const MERKLE_LEAF_TAG: u8 = 0x21;

/// One serialised piece of a tagged leaf: the tag byte, or a value.
pub enum LeafItem<T> {
	Tag(u8),
	Value(T),
}

impl<T: SerializeBytes> SerializeBytes for LeafItem<T> {
	fn serialize(&self, mut write_buf: impl bytes::BufMut) -> Result<(), SerializationError> {
		match self {
			Self::Tag(tag) => {
				write_buf.put_u8(*tag);
				Ok(())
			}
			Self::Value(value) => value.serialize(write_buf),
		}
	}
}

/// The items of one tagged leaf: the tag, then the leaf's values.
pub fn tagged_leaf<T>(
	items: impl IntoIterator<Item = T>,
) -> impl Iterator<Item = LeafItem<T>> {
	std::iter::once(LeafItem::Tag(MERKLE_LEAF_TAG)).chain(items.into_iter().map(LeafItem::Value))
}

/// The digest of one Merkle leaf under a suite's framing ([`crate::HashSuite::leaf_hasher`]).
pub fn hash_leaf<T, H>(
	items: impl IntoIterator<Item = impl Borrow<T>>,
) -> Result<Output<H::LeafHash>, SerializationError>
where
	T: SerializeBytes,
	H: crate::HashSuite,
{
	let mut hasher = H::leaf_hasher();
	{
		let mut buffer = HashBuffer::new(&mut hasher);
		for item in items {
			item.borrow().serialize(&mut buffer)?;
		}
	}
	Ok(hasher.finalize())
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::StdDigest;

	#[test]
	fn test_hash_buffer_updates() {
		let message =
			b"yo, listen up, here's the story about a little guy that lives in a blue world";
		assert!(message.len() > 64);
		assert!(message.len() < 128);

		let expected_digest = StdDigest::digest(message);

		let mut hasher = StdDigest::new();
		{
			let mut buffer = HashBuffer::new(&mut hasher);
			buffer.put_slice(message);
		}
		assert_eq!(hasher.finalize(), expected_digest);
	}
}
