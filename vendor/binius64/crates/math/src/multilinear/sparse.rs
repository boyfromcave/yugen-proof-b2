// Copyright 2026 The Binius Developers

//! Bit vectors over the hypercube stored as their set bits, and their multilinear extensions.

use std::ops::Range;

use binius_field::{Field, field::FieldOps};

use super::eq::eq_ind_partial_eval_scalars;

/// The widest chunk of coordinates expanded into one equality-indicator tensor.
///
/// It bounds every tensor at `2^MAX_CHUNK_WIDTH` elements, however many bits are set.
const MAX_CHUNK_WIDTH: usize = 16;

/// A bit vector of length `2^log_len`, stored as the indices of its set bits.
///
/// Invariant: `indices` is sorted and holds no repeats.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SparseBitVector {
	log_len: usize,
	indices: Vec<u128>,
}

impl SparseBitVector {
	/// Sorts the indices and cancels repeated pairs, since a bit set twice is clear.
	///
	/// # Preconditions
	///
	/// * `log_len` must be less than 128 (local change: the index is 128 bits wide)
	/// * every index must be less than `2^log_len`
	pub fn new(log_len: usize, mut indices: Vec<u128>) -> Self {
		assert!(log_len < u128::BITS as usize, "log_len {log_len} must be less than 128");
		assert!(
			indices.iter().all(|&index| index >> log_len == 0),
			"every index must be less than 2^{log_len}"
		);

		indices.sort_unstable();
		// Sorting makes equal indices adjacent, so a stack cancels them in pairs.
		let indices = indices.into_iter().fold(Vec::new(), |mut kept, index| {
			if kept.last() == Some(&index) {
				kept.pop();
			} else {
				kept.push(index);
			}
			kept
		});
		Self { log_len, indices }
	}

	/// Returns the base-2 logarithm of the vector's length.
	pub const fn log_len(&self) -> usize {
		self.log_len
	}

	/// Returns the sorted indices of the set bits.
	pub fn indices(&self) -> &[u128] {
		&self.indices
	}
}

/// Evaluates the multilinear extension of a bit vector at a point of `bits.log_len()` coordinates.
///
/// ```text
/// Σ_{k in set bits} eq(point, k)
/// ```
///
/// The coordinates are split into contiguous chunks, each expanded once into an
/// equality-indicator tensor, and each set bit contributes the product of one lookup per chunk.
/// See [`evaluate_sparse_b1_multilinear_native`] for the faster path over a base field.
///
/// ```
/// # use binius_field::{Field, arch::ChallengeField as B128};
/// # use binius_math::multilinear::sparse::{SparseBitVector, evaluate_sparse_b1_multilinear};
/// // Bits 1 and 2 of a length-4 vector, read back at the vertex of index 2.
/// let bits = SparseBitVector::new(2, vec![2, 1]);
/// let point = [B128::ZERO, B128::ONE];
/// assert_eq!(evaluate_sparse_b1_multilinear(&bits, &point), B128::ONE);
/// ```
///
/// # Preconditions
///
/// * `point.len()` must equal `bits.log_len()`
pub fn evaluate_sparse_b1_multilinear<E: FieldOps>(bits: &SparseBitVector, point: &[E]) -> E {
	let chunks = expand_chunks(bits, point);
	bits.indices
		.iter()
		.map(|&index| {
			chunks
				.iter()
				.map(|(range, tensor)| lookup(index, range, tensor))
				.reduce(|acc, value| acc * value)
				.expect("there is at least one chunk")
		})
		.sum()
}

/// Evaluates the multilinear extension of a bit vector natively in the field `F`.
///
/// Produces the identical result to [`evaluate_sparse_b1_multilinear`], but multiplies each set
/// bit's last lookup unreduced with [`WideMul`](binius_field::arithmetic_traits::WideMul) and
/// reduces the sum once, which the generic path cannot since `E: FieldOps` does not imply it.
///
/// # Preconditions
///
/// * `point.len()` must equal `bits.log_len()`
pub fn evaluate_sparse_b1_multilinear_native<F: Field>(bits: &SparseBitVector, point: &[F]) -> F {
	let chunks = expand_chunks(bits, point);
	let (last, init) = chunks.split_last().expect("there is at least one chunk");
	let wide = bits
		.indices
		.iter()
		.map(|&index| {
			let prefix = init
				.iter()
				.map(|(range, tensor)| lookup(index, range, tensor))
				.product();
			F::wide_mul(prefix, lookup(index, &last.0, &last.1))
		})
		.sum();
	F::reduce(wide)
}

/// A bit vector's set bits regrouped for [`evaluate_grouped_b1_multilinear_native`] (Yugen local
/// change, VENDOR.md change 49).
///
/// Each index is read as three fields, low to high: `low` (`low_bits` wide), `mid` (`mid_bits`
/// wide) and `high` (the rest). The set bits are stored sorted by `(high, low, mid)` and grouped
/// twice: by `high`, and within it by `low`. Each field's distinct values are stored once, and a
/// term refers to its `low` and `mid` values by their position among them.
///
/// The grouping depends only on the vector, so a holder builds it once and evaluates it at many
/// points.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GroupedSparseBitVector {
	log_len: usize,
	low_bits: usize,
	mid_bits: usize,
	/// The distinct `low` values, ascending.
	low_values: Vec<u128>,
	/// The distinct `mid` values, ascending.
	mid_values: Vec<u128>,
	/// The distinct `high` values, ascending: one per high group.
	high_values: Vec<u128>,
	/// Per high group, the end (exclusive) of its run of `(high, low)` groups.
	high_ends: Vec<u32>,
	/// Per `(high, low)` group, the position of its `low` value in `low_values`.
	pair_low: Vec<u32>,
	/// Per `(high, low)` group, the end (exclusive) of its run of terms.
	pair_ends: Vec<u32>,
	/// Per term, the position of its `mid` value in `mid_values`.
	term_mid: Vec<u32>,
}

impl GroupedSparseBitVector {
	/// Regroups `bits` with the field widths `low_bits` and `mid_bits`.
	///
	/// # Panics
	///
	/// Panics if `low_bits + mid_bits > bits.log_len()` or there are `2^32` or more set bits.
	pub fn new(bits: &SparseBitVector, low_bits: usize, mid_bits: usize) -> Self {
		let log_len = bits.log_len;
		assert!(low_bits + mid_bits <= log_len, "the low and mid fields must fit the index");
		assert!(bits.indices.len() < u32::MAX as usize, "too many set bits");
		let split = |index: u128| {
			let low = index & mask(low_bits);
			let mid = (index >> low_bits) & mask(mid_bits);
			let high = index >> (low_bits + mid_bits);
			(high, low, mid)
		};
		let distinct = |mut values: Vec<u128>| {
			values.sort_unstable();
			values.dedup();
			values
		};
		let low_values = distinct(bits.indices.iter().map(|&i| split(i).1).collect());
		let mid_values = distinct(bits.indices.iter().map(|&i| split(i).2).collect());
		let position = |values: &[u128], value: u128| {
			values.binary_search(&value).expect("the value was collected") as u32
		};

		// Each index re-packed as `high | low | mid`, high bits first, so one sort of 128-bit keys
		// orders the terms by `(high, low, mid)`.
		let pack = |index: u128| {
			let (high, low, mid) = split(index);
			(high << (low_bits + mid_bits)) | (low << mid_bits) | mid
		};
		let unpack = |key: u128| {
			let mid = key & mask(mid_bits);
			let low = (key >> mid_bits) & mask(low_bits);
			let high = key >> (low_bits + mid_bits);
			(high, low, mid)
		};
		let mut keys = bits.indices.iter().map(|&i| pack(i)).collect::<Vec<_>>();
		keys.sort_unstable();

		let mut high_values = Vec::new();
		let mut high_ends = Vec::new();
		let mut pair_low = Vec::new();
		let mut pair_ends = Vec::new();
		let mut term_mid = Vec::with_capacity(keys.len());
		let mut previous_low = 0;
		for (n, &key) in keys.iter().enumerate() {
			let (high, low, mid) = unpack(key);
			let new_high = high_values.last() != Some(&high);
			if new_high {
				if !high_values.is_empty() {
					high_ends.push(pair_low.len() as u32);
				}
				high_values.push(high);
			}
			if new_high || previous_low != low {
				if !pair_low.is_empty() {
					pair_ends.push(n as u32);
				}
				pair_low.push(position(&low_values, low));
			}
			previous_low = low;
			term_mid.push(position(&mid_values, mid));
		}
		if !keys.is_empty() {
			high_ends.push(pair_low.len() as u32);
			pair_ends.push(keys.len() as u32);
		}
		Self {
			log_len,
			low_bits,
			mid_bits,
			low_values,
			mid_values,
			high_values,
			high_ends,
			pair_low,
			pair_ends,
			term_mid,
		}
	}

	/// Returns the base-2 logarithm of the vector's length.
	pub const fn log_len(&self) -> usize {
		self.log_len
	}

	/// The number of set bits, `(high, low)` groups and high groups.
	pub fn counts(&self) -> (usize, usize, usize) {
		(self.term_mid.len(), self.pair_low.len(), self.high_values.len())
	}
}

const fn mask(bits: usize) -> u128 {
	if bits >= 128 { u128::MAX } else { (1u128 << bits) - 1 }
}

/// The equality indicator `eq(point, v)` at each of `values`, each of `point.len()` bits.
///
/// The coordinates are split into chunks as in [`evaluate_sparse_b1_multilinear`], so a value
/// costs one product per chunk after the first.
fn eq_at_values<F: Field>(values: &[u128], point: &[F]) -> Vec<F> {
	let chunks = chunk_ranges(values.len(), point.len())
		.into_iter()
		.map(|range| {
			let tensor = eq_ind_partial_eval_scalars(&point[range.clone()]);
			(range, tensor)
		})
		.collect::<Vec<_>>();
	values
		.iter()
		.map(|&value| {
			chunks
				.iter()
				.map(|(range, tensor)| lookup(value, range, tensor))
				.reduce(|acc, x| acc * x)
				.expect("there is at least one chunk")
		})
		.collect()
}

/// Evaluates the multilinear extension of a regrouped bit vector natively in the field `F`.
///
/// Returns exactly [`evaluate_sparse_b1_multilinear_native`] of the vector it was built from:
/// the equality indicator factors over the three fields,
///
/// ```text
/// Σ_k eq(point, k) = Σ_high eq_h(high) · Σ_low eq_l(low) · Σ_mid eq_m(mid)
/// ```
///
/// with the sums over the set bits of each group, and the order of a sum of field elements does
/// not change its value. The innermost sum is additions only; there is one unreduced product per
/// `(high, low)` group and one per high group, of the reduced group sum.
///
/// # Preconditions
///
/// * `point.len()` must equal `bits.log_len()`
pub fn evaluate_grouped_b1_multilinear_native<F: Field>(
	bits: &GroupedSparseBitVector,
	point: &[F],
) -> F {
	assert_eq!(point.len(), bits.log_len, "point must have log_len coordinates");
	let (low_point, rest) = point.split_at(bits.low_bits);
	let (mid_point, high_point) = rest.split_at(bits.mid_bits);
	let eq_low = eq_at_values(&bits.low_values, low_point);
	let eq_mid = eq_at_values(&bits.mid_values, mid_point);
	let eq_high = eq_at_values(&bits.high_values, high_point);

	let mut total = <F as binius_field::WideMul>::Output::default();
	let mut pair = 0usize;
	let mut term = 0usize;
	for (high, &high_end) in bits.high_ends.iter().enumerate() {
		let mut high_sum = <F as binius_field::WideMul>::Output::default();
		for pair_index in pair..high_end as usize {
			let pair_end = bits.pair_ends[pair_index] as usize;
			let mid_sum = bits.term_mid[term..pair_end]
				.iter()
				.map(|&mid| eq_mid[mid as usize])
				.sum::<F>();
			term = pair_end;
			high_sum += F::wide_mul(eq_low[bits.pair_low[pair_index] as usize], mid_sum);
		}
		pair = high_end as usize;
		total += F::wide_mul(eq_high[high], F::reduce(high_sum));
	}
	F::reduce(total)
}

/// Splits the point into chunks and expands each into its equality-indicator tensor.
fn expand_chunks<E: FieldOps>(bits: &SparseBitVector, point: &[E]) -> Vec<(Range<usize>, Vec<E>)> {
	assert_eq!(point.len(), bits.log_len, "point must have log_len coordinates");
	chunk_ranges(bits.indices.len(), bits.log_len)
		.into_iter()
		.map(|range| {
			let tensor = eq_ind_partial_eval_scalars(&point[range.clone()]);
			(range, tensor)
		})
		.collect()
}

/// Reads the tensor entry a chunk's coordinates select from an index.
fn lookup<E: FieldOps>(index: u128, range: &Range<usize>, tensor: &[E]) -> E {
	tensor[(index >> range.start) as usize & ((1 << range.len()) - 1)].clone()
}

/// Splits `log_len` coordinates into contiguous chunks for `n_set` set bits.
///
/// The chunk count `k` approximately minimizes the field multiplications
///
/// ```text
/// Σ_i 2^{w_i}  +  n_set · (k − 1)
/// ```
///
/// over widths as equal as they can be, none wider than [`MAX_CHUNK_WIDTH`].
/// There is always at least one chunk, of width zero when `log_len` is zero.
fn chunk_ranges(n_set: usize, log_len: usize) -> Vec<Range<usize>> {
	let min_count = log_len.div_ceil(MAX_CHUNK_WIDTH).max(1);
	let count = (min_count..=log_len.max(min_count))
		.min_by_key(|&count| {
			equal_widths(log_len, count)
				.map(|width| 1usize << width)
				.sum::<usize>()
				+ n_set * (count - 1)
		})
		.expect("the range of counts is non-empty");
	equal_widths(log_len, count)
		.scan(0, |start, width| {
			let range = *start..*start + width;
			*start += width;
			Some(range)
		})
		.collect()
}

/// Splits `log_len` into `count` widths that differ by at most one.
fn equal_widths(log_len: usize, count: usize) -> impl Iterator<Item = usize> {
	(0..count).map(move |i| log_len / count + usize::from(i < log_len % count))
}

#[cfg(test)]
mod tests {
	use std::iter;

	use rand::prelude::*;
	use rstest::rstest;

	use super::*;
	use crate::{
		multilinear::eq::eq_ind,
		test_utils::{B128, index_to_hypercube_point, random_scalars},
	};

	fn random_bits(rng: &mut StdRng, n_set: usize, log_len: usize) -> SparseBitVector {
		let indices = iter::repeat_with(|| rng.random_range(0..1u64 << log_len) as u128)
			.take(n_set)
			.collect();
		SparseBitVector::new(log_len, indices)
	}

	#[rstest]
	#[case::empty(0, 8, 4)]
	#[case::zero_vars(1, 0, 1)]
	#[case::one_bit(1, 16, 8)]
	#[case::few_bits(8, 12, 4)]
	#[case::some_bits(64, 12, 3)]
	#[case::many_bits(1024, 12, 2)]
	#[case::dense(4096, 12, 1)]
	fn matches_dense_inner_product(
		#[case] n_set: usize,
		#[case] log_len: usize,
		#[case] n_chunks: usize,
	) {
		let mut rng = StdRng::seed_from_u64(0);
		let bits = random_bits(&mut rng, n_set, log_len);
		let point = random_scalars::<B128>(&mut rng, log_len);

		// Fewer set bits favor more, narrower chunks; the cases span one to eight.
		assert_eq!(chunk_ranges(n_set, log_len).len(), n_chunks);

		let tensor = eq_ind_partial_eval_scalars(&point);
		let expected = bits
			.indices()
			.iter()
			.map(|&index| tensor[index as usize])
			.sum::<B128>();
		assert_eq!(evaluate_sparse_b1_multilinear(&bits, &point), expected);
		assert_eq!(evaluate_sparse_b1_multilinear_native(&bits, &point), expected);
	}

	#[test]
	fn wide_point_matches_per_bit_indicator() {
		let mut rng = StdRng::seed_from_u64(0);
		let log_len = 40;
		let bits = random_bits(&mut rng, 3, log_len);
		let point = random_scalars::<B128>(&mut rng, log_len);

		// Too wide for a dense tensor, so every chunk is capped.
		assert!(
			chunk_ranges(3, log_len)
				.iter()
				.all(|range| range.len() <= MAX_CHUNK_WIDTH)
		);

		let expected = bits
			.indices()
			.iter()
			.map(|&index| {
				// The index is wider than `usize` on 32-bit targets, so the vertex is built from
				// `u64`.
				let vertex = (0..log_len)
					.map(|i| {
						if (index >> i) & 1 == 1 {
							B128::ONE
						} else {
							B128::ZERO
						}
					})
					.collect::<Vec<_>>();
				eq_ind(&point, &vertex)
			})
			.sum::<B128>();
		assert_eq!(evaluate_sparse_b1_multilinear(&bits, &point), expected);
		assert_eq!(evaluate_sparse_b1_multilinear_native(&bits, &point), expected);
	}

	#[test]
	fn boolean_point_reads_the_bit() {
		let mut rng = StdRng::seed_from_u64(0);
		let log_len = 6;
		let bits = random_bits(&mut rng, 20, log_len);

		for position in 0..1u64 << log_len {
			let vertex = index_to_hypercube_point::<B128>(log_len, position as usize);
			let bit = if bits.indices().contains(&(position as u128)) {
				B128::ONE
			} else {
				B128::ZERO
			};
			assert_eq!(evaluate_sparse_b1_multilinear(&bits, &vertex), bit);
			assert_eq!(evaluate_sparse_b1_multilinear_native(&bits, &vertex), bit);
		}
	}

	#[test]
	fn repeated_indices_cancel_in_pairs() {
		let mut rng = StdRng::seed_from_u64(0);
		let log_len = 4;
		let uncancelled = vec![3, 5, 3, 7, 3, 5, 9, 9];
		let bits = SparseBitVector::new(log_len, uncancelled.clone());
		assert_eq!(bits.indices(), &[3, 7]);

		let point = random_scalars::<B128>(&mut rng, log_len);
		let naive = uncancelled
			.iter()
			.map(|&index| eq_ind(&point, &index_to_hypercube_point(log_len, index as usize)))
			.sum::<B128>();
		assert_eq!(evaluate_sparse_b1_multilinear(&bits, &point), naive);
	}

	/// The regrouped evaluation returns the chunked one's value bit for bit, for every split of
	/// the index into three fields (empty fields included) and every density.
	#[rstest]
	#[case::empty(0, 8)]
	#[case::zero_vars(1, 0)]
	#[case::one_bit(1, 16)]
	#[case::few_bits(8, 12)]
	#[case::some_bits(64, 12)]
	#[case::many_bits(1024, 12)]
	#[case::dense(4096, 12)]
	#[case::wide(500, 40)]
	fn grouped_matches_chunked(#[case] n_set: usize, #[case] log_len: usize) {
		let mut rng = StdRng::seed_from_u64(1);
		for _ in 0..3 {
			let bits = random_bits(&mut rng, n_set, log_len.min(63));
			let point = random_scalars::<B128>(&mut rng, log_len.min(63));
			let expected = evaluate_sparse_b1_multilinear_native(&bits, &point);
			for low in 0..=bits.log_len() {
				for mid in 0..=bits.log_len() - low {
					let grouped = GroupedSparseBitVector::new(&bits, low, mid);
					assert_eq!(grouped.counts().0, bits.indices().len());
					assert_eq!(evaluate_grouped_b1_multilinear_native(&grouped, &point), expected);
				}
			}
		}
	}

	/// Clustered indices (few distinct values per field, many shared groups), as a wiring matrix
	/// has them, at a boolean point too.
	#[test]
	fn grouped_matches_chunked_on_clustered_bits() {
		let mut rng = StdRng::seed_from_u64(2);
		let log_len = 30;
		let indices = iter::repeat_with(|| {
			let low = rng.random_range(0..4u128) << 3;
			let mid = rng.random_range(0..16u128);
			let high = rng.random_range(0..64u128);
			low | mid << 10 | high << 20
		})
		.take(5000)
		.collect();
		let bits = SparseBitVector::new(log_len, indices);
		for point in [
			random_scalars::<B128>(&mut rng, log_len),
			index_to_hypercube_point::<B128>(log_len, bits.indices()[7] as usize),
		] {
			let expected = evaluate_sparse_b1_multilinear_native(&bits, &point);
			for (low, mid) in [(10, 10), (0, 0), (20, 10), (5, 17), (0, 30)] {
				let grouped = GroupedSparseBitVector::new(&bits, low, mid);
				assert_eq!(evaluate_grouped_b1_multilinear_native(&grouped, &point), expected);
			}
		}
	}

	/// Indices above 63 bits, up to the widest the type allows (127), with every field empty in
	/// turn and splits on both sides of bit 64.
	#[test]
	fn grouped_matches_chunked_above_63_bits() {
		let mut rng = StdRng::seed_from_u64(3);
		for log_len in [64, 65, 100, 127] {
			let indices = iter::repeat_with(|| rng.random::<u128>() & ((1u128 << log_len) - 1))
				.take(300)
				.chain([(1u128 << log_len) - 1, 1u128 << (log_len - 1), 0])
				.collect();
			let bits = SparseBitVector::new(log_len, indices);
			let point = random_scalars::<B128>(&mut rng, log_len);
			let expected = evaluate_sparse_b1_multilinear_native(&bits, &point);
			for (low, mid) in [(0, 0), (22, 26), (0, log_len), (log_len, 0), (log_len - 40, 40), (63, 1), (1, 63)] {
				let grouped = GroupedSparseBitVector::new(&bits, low, mid);
				assert_eq!(evaluate_grouped_b1_multilinear_native(&grouped, &point), expected, "{log_len} {low} {mid}");
			}
		}
	}

	#[test]
	#[should_panic(expected = "the low and mid fields must fit the index")]
	fn grouped_rejects_fields_wider_than_the_index() {
		GroupedSparseBitVector::new(&SparseBitVector::new(4, vec![1]), 3, 2);
	}

	#[test]
	#[should_panic(expected = "every index must be less than 2^4")]
	fn new_rejects_out_of_range_index() {
		SparseBitVector::new(4, vec![16]);
	}
}
