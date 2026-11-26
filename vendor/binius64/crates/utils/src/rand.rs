// Copyright 2026 The Binius Developers

//! Parallel random number generation utilities.

use rand::{Rng, SeedableRng};

use crate::rayon::prelude::*;

/// Generates random values in parallel, one independent generator per index.
///
/// Every index gets its own seed drawn from `rng` in sequence, so the seeds are independent
/// outputs of the caller's generator. The values are then produced in parallel from those seeds.
///
/// Yugen local change (VENDOR.md change 3, zero-knowledge finding F-2): the pin derived the seed
/// of index `i` as `base_seed XOR i`, which makes the uniformity of the output rest on the inner
/// generator being secure under related seeds. No two seeds are related here.
pub fn par_rand<InnerR, T, F>(
	n: usize,
	mut rng: impl Rng,
	f: F,
) -> impl IndexedParallelIterator<Item = T>
where
	InnerR: SeedableRng,
	InnerR::Seed: Send + Sync,
	T: Send,
	F: Fn(InnerR) -> T + Sync + Send,
{
	let seeds = (0..n)
		.map(|_| {
			let mut seed = InnerR::Seed::default();
			rng.fill_bytes(seed.as_mut());
			seed
		})
		.collect::<Vec<_>>();

	seeds
		.into_par_iter()
		.map(move |seed| f(InnerR::from_seed(seed)))
}

#[cfg(test)]
mod tests {
	use rand::{SeedableRng, rngs::StdRng};

	use super::*;

	/// An inner "generator" that only records the seed it was built from.
	struct SeedRecorder([u8; 32]);

	impl SeedableRng for SeedRecorder {
		type Seed = [u8; 32];

		fn from_seed(seed: Self::Seed) -> Self {
			Self(seed)
		}
	}

	/// Finding F-2: the seeds of two indices must not differ by a known constant.
	///
	/// At the pin `seed_i XOR seed_j == i XOR j` for every pair, and this test fails there.
	#[test]
	fn seeds_of_different_indices_are_not_related() {
		let n = 64;
		let seeds = par_rand::<SeedRecorder, _, _>(n, StdRng::seed_from_u64(7), |r| r.0)
			.collect::<Vec<_>>();

		for i in 0..n {
			for j in i + 1..n {
				let mut diff = [0u8; 32];
				for (d, (a, b)) in diff.iter_mut().zip(seeds[i].iter().zip(&seeds[j])) {
					*d = a ^ b;
				}
				let mut related = [0u8; 32];
				related[..8].copy_from_slice(&((i ^ j) as u64).to_le_bytes());
				assert_ne!(diff, related, "seeds {i} and {j} differ by the index difference");
				// Independent 256-bit seeds differ in about 128 bits; the related ones in at most 6.
				let weight = diff.iter().map(|b| b.count_ones()).sum::<u32>();
				assert!(weight > 64, "seeds {i} and {j} differ in only {weight} bits");
			}
		}
	}

	/// The seeds are exactly the caller's generator's output, in index order.
	#[test]
	fn seeds_are_sequential_outputs_of_the_callers_generator() {
		use rand::Rng;
		let n = 9;
		let got = par_rand::<SeedRecorder, _, _>(n, StdRng::seed_from_u64(3), |r| r.0)
			.collect::<Vec<_>>();
		let mut reference = StdRng::seed_from_u64(3);
		for seed in got {
			let mut want = [0u8; 32];
			reference.fill_bytes(&mut want);
			assert_eq!(seed, want);
		}
	}
}
