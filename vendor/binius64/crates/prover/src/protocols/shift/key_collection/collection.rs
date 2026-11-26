// Copyright 2025 Irreducible Inc.
// Copyright 2026 The Binius Developers

use binius_compute::{Allocator, VecLike};
use binius_core::constraint_system::{ConstraintSystem, InoutSegment};
use binius_field::{BinaryField, PackedField, WideMul};
use binius_math::{FieldBuffer, FieldVec, multilinear::eq::eq_ind_partial_eval};
use binius_utils::{
	checked_arithmetics::log2_ceil_usize,
	rayon::{
		prelude::*,
		task_size::{IndexedParallelIteratorExt, WorkPerItem},
	},
	serialization::{DeserializeBytes, SerializationError, SerializeBytes},
};
use bytes::{Buf, BufMut};
use tracing::instrument;

use super::{builder, dense_shift_encoding::DenseShiftEncoding, key_segment::KeySegment};
use crate::protocols::shift::{
	claims::PreparedOperandClaims, monster::OuterSlotWeights, shift_ind::ShiftChallenge,
};

/// The prover's complete view of a constraint system's shift keys, split by value-vector segment.
///
/// - The public segment covers value-vector indices from 0 up to the public word count.
/// - The hidden segment covers the rest, up to the combined length.
/// - Word indices inside each segment are relative to that segment's own start.
/// - Both phases of the shift reduction iterate the two segments in absolute value-vector order.
#[derive(Debug, Clone)]
pub struct KeyCollection {
	/// The keys of the public segment: constants and inout words.
	pub public: KeySegment,
	/// The keys of the hidden segment: private words.
	pub hidden: KeySegment,
	/// Set for the keys of a stamped system (Yugen local change, VENDOR.md change 40): then
	/// `public` and `hidden` are the keys of ONE slot, in the slot's own rows and its own block
	/// of words, and the collection stands for the slot repeated at every block, plus main's keys.
	pub stamp: Option<Box<Stamp>>,
}

/// How the keys of one slot stand for a whole stamped system (Yugen local change, VENDOR.md
/// change 40). Copy `c` of the slot has its hidden words at `c << log_block` and its rows of
/// operand column `m` at `bases[c][m]`; main's keys are a collection over the whole system's
/// words and rows.
#[derive(Debug, Clone)]
pub struct Stamp {
	pub log_block: usize,
	/// Per copy: the row offset of each operand column.
	pub bases: Vec<[u32; 16]>,
	pub main: KeyCollection,
}

impl KeyCollection {
	/// Walks a constraint system, collecting every shift key into its segment.
	///
	/// Runs as a stable counting sort by word: one pass counts the references each word
	/// receives, one pass scatters them into a flat array in walk order, and the per-word
	/// grouping into keys runs over disjoint word ranges in parallel.
	///
	/// # Arguments
	///
	/// - `cs`: the constraint system to walk.
	/// - `inout`: the split point between the public and hidden segments.
	pub fn build(cs: &ConstraintSystem, inout: InoutSegment) -> Self {
		builder::build_key_collection(cs, inout)
	}

	/// [`Self::build`] of a constraint system that is freed as soon as its references are read
	/// (Yugen local change, VENDOR.md change 39). The result is the same collection.
	pub fn build_consuming(cs: ConstraintSystem, inout: InoutSegment) -> Self {
		builder::build_key_collection_consuming(cs, inout)
	}

	/// The base-2 logarithm of the hidden segment length in words, rounded up to a power of two.
	///
	/// Matches the corresponding quantity for the constraint system the collection was built from.
	/// That system guarantees this is at least the public segment's logarithm.
	///
	/// ```text
	/// log_witness_words = ceil_log2( hidden segment length in words )
	/// ```
	pub fn log_witness_words(&self) -> usize {
		match &self.stamp {
			Some(stamp) => stamp.main.log_witness_words(),
			None => log2_ceil_usize(self.hidden.n_words()),
		}
	}

	/// The keys of a stamped system from the keys of one slot and main's (Yugen local change,
	/// VENDOR.md change 40). `slot` is built from the slot's constraints alone, placed as the
	/// first copy: its public words are the whole system's, its hidden words the first block's.
	/// `main` is built from the whole system with the slots' rows left empty. `log_rows[m]` is
	/// the spacing of the copies' rows of operand column `m`. Both phases of the shift
	/// reduction read this collection as they would read the keys of the whole system.
	pub fn stamped(slot: Self, main: Self, k: usize, log_block: usize, log_rows: [usize; 16]) -> Self {
		assert!(slot.stamp.is_none() && main.stamp.is_none());
		assert!(slot.hidden.n_words() <= 1 << log_block);
		let bases = (0..k).map(|c| std::array::from_fn(|m| (c << log_rows[m]) as u32)).collect();
		Self { public: slot.public, hidden: slot.hidden, stamp: Some(Box::new(Stamp { log_block, bases, main })) }
	}

	/// The rows of the witness-and-batching multilinear, per key segment with its encoding:
	/// two segments for a plain collection; for a stamped one the slot's two, summed over the
	/// copies, and main's two (rows at a repeated shift index add up where they are read).
	pub fn g_segments<F: binius_field::Field, P: PackedField<Scalar = F>>(
		&self,
		words: crate::protocols::shift::SegmentWords<'_>,
		prepared: &PreparedOperandClaims<F>,
	) -> Vec<(Box<[P]>, &DenseShiftEncoding)> {
		let Some(stamp) = &self.stamp else {
			return vec![
				(self.public.build_g::<_, P>(words.public, prepared), &self.public.dense_shift_enc),
				(self.hidden.build_g::<_, P>(words.hidden, prepared), &self.hidden.dense_shift_enc),
			];
		};
		let add = |sum: &mut Option<Box<[P]>>, rows: Box<[P]>| match sum {
			Some(sum) => sum.iter_mut().zip(rows.iter()).for_each(|(a, b)| *a += *b),
			None => *sum = Some(rows),
		};
		let (mut public, mut hidden) = (None, None);
		for (c, bases) in stamp.bases.iter().enumerate() {
			add(&mut public, self.public.build_g_at::<_, P>(words.public, prepared, Some(bases)));
			let start = (c << stamp.log_block).min(words.hidden.len());
			let end = (start + self.hidden.n_words()).min(words.hidden.len());
			add(&mut hidden, self.hidden.build_g_at::<_, P>(&words.hidden[start..end], prepared, Some(bases)));
		}
		vec![
			(public.expect("at least one copy"), &self.public.dense_shift_enc),
			(hidden.expect("at least one copy"), &self.hidden.dense_shift_enc),
			(stamp.main.public.build_g::<_, P>(words.public, prepared), &stamp.main.public.dense_shift_enc),
			(stamp.main.hidden.build_g::<_, P>(words.hidden, prepared), &stamp.main.hidden.dense_shift_enc),
		]
	}

	/// Builds the constraint-matrix multilinear's two segments.
	///
	/// For each witness word, this sums every one of its keys' contributions.
	/// A key's contribution is its constraint-index accumulation, scaled by a scalar that
	/// folds together the operand batching weight, the bit-index evaluation, and the two
	/// equality-indicator weights of the shift sequence the key names.
	///
	/// # Returns
	///
	/// The public segment, spanning the rounded-up public word count, and the hidden segment,
	/// spanning the full witness word count.
	/// The phase-2 sumcheck's sparse first round consumes both directly, without
	/// materializing their combined buffer.
	#[instrument(skip_all, name = "build_monster_segments")]
	pub fn build_monster_segments<F, P: PackedField<Scalar = F>, A: Allocator>(
		&self,
		alloc: &A,
		prepared: &PreparedOperandClaims<F>,
		h_eval: F,
		inner: &ShiftChallenge<F>,
		outer: &ShiftChallenge<F>,
	) -> (FieldVec<P, A>, FieldVec<P, A>)
	where
		F: BinaryField,
	{
		let r_v_tensor = eq_ind_partial_eval::<F>(&inner.variant);
		let r_s_tensor = eq_ind_partial_eval::<F>(&inner.amount);

		// Invariant: a key's sequence weight factorizes across its two slots.
		//
		//     eq(r_v1, v_1) * eq(r_s1, s_1)  *  eq(r_v2, v_2) * eq(r_s2, s_2)
		//     \______ inner slot _________/     \______ outer slot ________/
		//
		// So one table per slot suffices, at `2 * SHIFT_COUNT` entries instead of
		// `SHIFT_COUNT^2`.
		let outer_weights = OuterSlotWeights::<F>::new(outer);

		// The scalars of one key segment, laid out with the operand column innermost, so a key's
		// weights form one contiguous chunk its wide accumulation can index by column.
		//
		// A key's sequence selects itself through an equality indicator over both slots.
		// The h evaluation is one factor shared by every key.
		let operand_stride = prepared.operand_weights.len();
		let build_scalars = |dense_shift_enc: &DenseShiftEncoding| {
			dense_shift_enc
				.iter()
				.flat_map(|[inner_shift, outer_shift]| {
					let shift_scalar = h_eval
						* r_v_tensor.as_ref()[inner_shift.variant as usize]
						* r_s_tensor.as_ref()[inner_shift.amount as usize]
						* outer_weights.weight(outer_shift);
					prepared
						.operand_weights
						.iter()
						.map(move |operand_weight| *operand_weight * shift_scalar)
				})
				.collect::<Vec<_>>()
		};

		// The scalar for one word of a segment: the accumulated contribution of all its
		// keys, summed unreduced and reduced once at the end.
		let word_wide = |segment: &KeySegment, scalars: &[F], index: usize, bases: Option<&[u32; 16]>| {
			segment
				.word_keys(index)
				.iter()
				.map(|key| {
					// One chunk per shift sequence, at the padded stride; the slots past the last
					// column name no operand and are never indexed.
					let base = key.dense_shift_idx as usize * operand_stride;
					match bases {
						None => key.accumulate_wide(
							&segment.constraint_indices,
							&prepared.r_x_tensor,
							&scalars[base..base + operand_stride],
						),
						Some(bases) => key.accumulate_wide_at(
							&segment.constraint_indices,
							&prepared.r_x_tensor,
							&scalars[base..base + operand_stride],
							bases,
						),
					}
				})
				.sum::<<F as WideMul>::Output>()
		};

		// A stamped collection (Yugen local change, VENDOR.md change 40): a word's scalar is
		// the slot's keys of its place in its block, read at the block's row offsets, plus
		// main's keys of the word; a public word's is the slot's keys at every copy's offsets
		// plus main's. The same sums as over the keys of the whole system.
		if let Some(stamp) = &self.stamp {
			let slot_public = build_scalars(&self.public.dense_shift_enc);
			let slot_hidden = build_scalars(&self.hidden.dense_shift_enc);
			let main_public = build_scalars(&stamp.main.public.dense_shift_enc);
			let main_hidden = build_scalars(&stamp.main.hidden.dense_shift_enc);
			let fill = |n_words: usize, log_len: usize, scalar: &(dyn Fn(usize) -> F + Sync)| {
				let capacity = 1 << log_len.saturating_sub(P::LOG_WIDTH);
				let n_packed = n_words.div_ceil(P::WIDTH);
				let mut values = alloc.alloc::<P>(capacity);
				values.spare_capacity_mut()[..n_packed]
					.par_iter_mut()
					.enumerate()
					.with_min_task(WorkPerItem::FieldMuls)
					.for_each(|(chunk_index, slot)| {
						let start = chunk_index * P::WIDTH;
						slot.write(P::from_scalars((0..P::WIDTH).map(|i| {
							if start + i < n_words { scalar(start + i) } else { F::ZERO }
						})));
					});
				// Safety: the parallel loop above initialized every one of the `n_packed` slots.
				unsafe { values.set_len(n_packed) };
				values.resize(capacity, P::default());
				FieldBuffer::new(log_len, values)
			};
			let main = &stamp.main;
			let n_public = main.public.n_words().max(self.public.n_words());
			let public_monster = fill(n_public, log2_ceil_usize(n_public), &|w| {
				let mut wide = <F as WideMul>::Output::default();
				if w < self.public.n_words() {
					for bases in &stamp.bases {
						wide += word_wide(&self.public, &slot_public, w, Some(bases));
					}
				}
				if w < main.public.n_words() {
					wide += word_wide(&main.public, &main_public, w, None);
				}
				F::reduce(wide)
			});
			let n_hidden = main.hidden.n_words();
			let hidden_monster = fill(n_hidden, main.log_witness_words(), &|w| {
				let mut wide = word_wide(&main.hidden, &main_hidden, w, None);
				let (c, local) = (w >> stamp.log_block, w & ((1 << stamp.log_block) - 1));
				if c < stamp.bases.len() && local < self.hidden.n_words() {
					wide += word_wide(&self.hidden, &slot_hidden, local, Some(&stamp.bases[c]));
				}
				F::reduce(wide)
			});
			return (public_monster, hidden_monster);
		}
		let word_scalar = |segment: &KeySegment, scalars: &[F], index: usize| F::reduce(word_wide(segment, scalars, index, None));

		// Each segment sits at the base of its buffer: the public piece fills its
		// power-of-two length exactly, the hidden piece is zero-padded up to the hidden
		// segment length.
		let build_segment = |segment: &KeySegment, log_len: usize| {
			// Each segment has its own dense shift encoding, so it has its own scalar table.
			let scalars = build_scalars(&segment.dense_shift_enc);
			let capacity = 1 << log_len.saturating_sub(P::LOG_WIDTH);
			let n_words = segment.n_words();
			// Full packed elements: each maps exactly `P::WIDTH` words, so `from_scalars`
			// sees a statically-sized iterator.
			// The trailing partial element is filled separately below.
			let n_full = n_words / P::WIDTH;
			// Allocate the buffer once, then fill its aligned packed elements in parallel
			// through its spare capacity.
			let mut values = alloc.alloc::<P>(capacity);
			values.spare_capacity_mut()[..n_full]
				.par_iter_mut()
				.enumerate()
				.with_min_task(WorkPerItem::FieldMuls)
				.for_each(|(chunk_index, slot)| {
					let start = chunk_index * P::WIDTH;
					slot.write(P::from_scalars(
						(0..P::WIDTH).map(|i| word_scalar(segment, &scalars, start + i)),
					));
				});
			// Safety: the parallel loop above initialized every one of the `n_full`
			// slots.
			unsafe { values.set_len(n_full) };
			if !n_words.is_multiple_of(P::WIDTH) {
				let start = n_full * P::WIDTH;
				values.push(P::from_scalars(
					(start..n_words).map(|word_index| word_scalar(segment, &scalars, word_index)),
				));
			}
			values.resize(capacity, P::default());
			FieldBuffer::new(log_len, values)
		};

		// The segment word count need not be a power of two; the constraint-matrix
		// multilinear spans the rounded-up count.
		let log_public_words = log2_ceil_usize(self.public.n_words());
		let public_monster = build_segment(&self.public, log_public_words);
		let hidden_monster = build_segment(&self.hidden, self.log_witness_words());

		(public_monster, hidden_monster)
	}
}

impl SerializeBytes for KeyCollection {
	fn serialize(&self, mut write_buf: impl BufMut) -> Result<(), SerializationError> {
		// Version for forward compatibility; version 3 introduced the dense shift encoding, and
		// version 4 dropped the operation from keys, which now span every operand column.
		const VERSION: u32 = 4;
		VERSION.serialize(&mut write_buf)?;

		assert!(self.stamp.is_none(), "a stamped collection is stored as its slot's and main's collections");
		self.public.serialize(&mut write_buf)?;
		self.hidden.serialize(write_buf)
	}
}

impl DeserializeBytes for KeyCollection {
	fn deserialize(mut read_buf: impl Buf) -> Result<Self, SerializationError> {
		const VERSION: u32 = 4;
		let version = u32::deserialize(&mut read_buf)?;
		if version != VERSION {
			return Err(SerializationError::InvalidConstruction {
				name: "KeyCollection::version",
			});
		}

		let public = KeySegment::deserialize(&mut read_buf)?;
		let hidden = KeySegment::deserialize(read_buf)?;

		Ok(KeyCollection { public, hidden, stamp: None })
	}
}

#[cfg(test)]
mod tests {
	use binius_core::{
		constraint_system::{AndConstraint, Shift, ShiftedValueIndex, ValueIndex},
		word::Word,
	};
	use binius_verifier::protocols::shift::SHIFT_COUNT;

	use super::*;

	/// A shift sequence carrying one shift, which the canonical form places in the inner slot.
	fn single(shift: Shift) -> [Shift; 2] {
		[shift, Shift::IDENTITY]
	}

	/// A constraint system with a handful of distinct shifts, differing between the two segments.
	///
	/// The public segment references `Sll(0)` and `Slr(3)`.
	/// The hidden one references `Sll(0)`, `Sar(7)` and `Rotr(1)`.
	/// Every outer slot is the identity, so the sequences sort by their inner shift alone.
	fn shifted_constraint_system() -> ConstraintSystem {
		// The system has four constants and no inout values, so the public segment is the
		// constants and the hidden one is the private values.
		let public = ValueIndex::constant(1);
		let hidden = ValueIndex::private(1);
		ConstraintSystem {
			constants: vec![Word::ZERO; 4],
			n_inout: 0,
			n_private: 4,
			zero_constraints: Vec::new(),
			and_constraints: vec![AndConstraint([
				vec![
					ShiftedValueIndex::plain(public),
					ShiftedValueIndex::srl(public, 3),
				],
				vec![ShiftedValueIndex::sar(hidden, 7)],
				vec![
					ShiftedValueIndex::rotr(hidden, 1),
					ShiftedValueIndex::plain(hidden),
				],
			])],
			imul_constraints: Vec::new(),
			bmul_constraints: Vec::new(),
		}
	}

	#[test]
	fn dense_shift_encoding_covers_the_sequences_its_segment_uses() {
		let key_collection =
			KeyCollection::build(&shifted_constraint_system(), InoutSegment::Public);

		let public_sequences = key_collection
			.public
			.dense_shift_enc
			.iter()
			.collect::<Vec<_>>();
		assert_eq!(public_sequences, [single(Shift::IDENTITY), single(Shift::srl(3))]);

		let hidden_sequences = key_collection
			.hidden
			.dense_shift_enc
			.iter()
			.collect::<Vec<_>>();
		assert_eq!(
			hidden_sequences,
			[
				single(Shift::IDENTITY),
				single(Shift::sar(7)),
				single(Shift::rotr(1)),
			]
		);

		// The point of the encoding: a segment names far fewer sequences than the space holds, and
		// the space is now the square of one slot's alphabet.
		assert!(key_collection.hidden.dense_shift_enc.len() < SHIFT_COUNT * SHIFT_COUNT);
	}

	#[test]
	fn dense_shift_encoding_distinguishes_sequences_sharing_an_inner_shift() {
		// Two terms sharing an inner shift but differing outside must land on distinct indices.
		// Keyed on the inner shift alone they would collide and accumulate into one row.
		let hidden = ValueIndex::private(1);
		let cs = ConstraintSystem {
			constants: vec![Word::ZERO; 4],
			n_inout: 0,
			n_private: 4,
			zero_constraints: Vec::new(),
			and_constraints: vec![AndConstraint([
				vec![
					ShiftedValueIndex::new(hidden, [Shift::srl(3), Shift::sll(3)]),
					ShiftedValueIndex::new(hidden, [Shift::srl(3), Shift::sll(5)]),
					ShiftedValueIndex::srl(hidden, 3),
				],
				Vec::new(),
				Vec::new(),
			])],
			imul_constraints: Vec::new(),
			bmul_constraints: Vec::new(),
		};

		let key_collection = KeyCollection::build(&cs, InoutSegment::Public);
		let sequences = key_collection
			.hidden
			.dense_shift_enc
			.iter()
			.collect::<Vec<_>>();
		assert_eq!(
			sequences,
			[
				single(Shift::srl(3)),
				[Shift::srl(3), Shift::sll(3)],
				[Shift::srl(3), Shift::sll(5)],
			]
		);

		// The word's three keys therefore hold three distinct dense indices.
		let mut indices = key_collection
			.hidden
			.word_keys(1)
			.iter()
			.map(|key| key.dense_shift_idx)
			.collect::<Vec<_>>();
		indices.sort_unstable();
		assert_eq!(indices, [0, 1, 2]);
	}

	#[test]
	fn keys_index_their_segments_dense_encoding() {
		let key_collection =
			KeyCollection::build(&shifted_constraint_system(), InoutSegment::Public);

		// The shift sequences a word's keys name, as its own segment's encoding recovers them.
		let word_sequences = |segment: &KeySegment, word: usize| {
			let mut sequences = segment
				.word_keys(word)
				.iter()
				.map(|key| {
					segment
						.dense_shift_enc
						.iter()
						.nth(key.dense_shift_idx as usize)
						.unwrap()
				})
				.collect::<Vec<_>>();
			sequences.sort();
			sequences
		};

		// Value index 1 is the second public word; value index 5 the second hidden one.
		assert_eq!(
			word_sequences(&key_collection.public, 1),
			[single(Shift::IDENTITY), single(Shift::srl(3))]
		);
		assert_eq!(
			word_sequences(&key_collection.hidden, 1),
			[
				single(Shift::IDENTITY),
				single(Shift::sar(7)),
				single(Shift::rotr(1)),
			]
		);
	}

	#[test]
	fn dense_shift_encoding_survives_serialization() {
		let key_collection =
			KeyCollection::build(&shifted_constraint_system(), InoutSegment::Public);

		let mut buf = Vec::new();
		key_collection.serialize(&mut buf).unwrap();
		let deserialized = KeyCollection::deserialize(buf.as_slice()).unwrap();

		for (segment, deserialized) in [
			(&key_collection.public, &deserialized.public),
			(&key_collection.hidden, &deserialized.hidden),
		] {
			assert_eq!(
				segment.dense_shift_enc.iter().collect::<Vec<_>>(),
				deserialized.dense_shift_enc.iter().collect::<Vec<_>>()
			);
		}
	}
}
