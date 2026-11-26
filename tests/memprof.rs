//! The measuring allocator (`src/memprof.rs`, docs/parameters.md section 12): blocks cut from
//! the arena and blocks mapped directly hold their contents, survive reallocation, and leave the
//! process's footprint when freed.

use yugen_proof_b2::memprof;

#[global_allocator]
static ALLOC: memprof::Counting = memprof::Counting;

fn gib(x: u64) -> f64 {
	x as f64 / (1u64 << 30) as f64
}

/// One test: the direct-mapping switch is process-wide and must be set before any large block.
#[test]
fn large_and_small_blocks_keep_their_contents_and_leave_the_footprint() {
	memprof::direct_large();
	let live0 = memprof::live();
	let (foot0, _) = memprof::footprint();

	// A large block: mapped, zeroed, grown by reallocation with its contents kept.
	let mut big = vec![0u64; 1 << 24];
	assert!(big.iter().all(|&w| w == 0));
	for (i, w) in big.iter_mut().enumerate() {
		*w = i as u64;
	}
	big.reserve_exact(1 << 24);
	big.extend((1u64 << 24)..(1 << 25));
	assert!(big.iter().enumerate().all(|(i, &w)| w == i as u64));
	assert!(memprof::live() - live0 >= 8 << 25);
	let (with_big, _) = memprof::footprint();
	drop(big);
	let (after_big, _) = memprof::footprint();

	// Small blocks in an arena scope: 2 million vectors that grow by pushes (reallocation inside
	// the arena), 256 MiB of them live at the end.
	let small = {
		let _scope = memprof::arena();
		let mut rows = Vec::with_capacity(1 << 21);
		for i in 0..(1u64 << 21) {
			let mut row = Vec::new();
			for j in 0..(8 + i % 9) {
				row.push(i ^ j << 32);
			}
			rows.push(row);
		}
		rows
	};
	// Blocks made after the scope come from the system again; arena blocks are freed from here.
	let outside = vec![1u8; 100];
	assert!(small.iter().enumerate().all(|(i, row)| row.len() == 8 + i % 9 && row.iter().enumerate().all(|(j, &w)| w == i as u64 ^ (j as u64) << 32)));
	let (with_small, _) = memprof::footprint();
	drop(small);
	drop(outside);
	let (after_small, _) = memprof::footprint();
	assert_eq!(memprof::live(), live0, "every block is accounted for");

	println!(
		"footprint GiB: start {:.3}, with the 256 MiB block {:.3}, after it {:.3}, with the small rows {:.3}, after them {:.3}",
		gib(foot0), gib(with_big), gib(after_big), gib(with_small), gib(after_small)
	);
	if cfg!(target_os = "macos") {
		assert!(with_big - foot0 > 200 << 20, "the large block is in the footprint while it lives");
		assert!(after_big < foot0 + (32 << 20), "and out of it once freed");
		assert!(with_small - after_big > 100 << 20, "the small rows are in the footprint while they live");
		assert!(after_small < after_big + (48 << 20), "and out of it once freed");
	}
}
