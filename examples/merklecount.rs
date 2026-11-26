//! Counts, by building the gadgets, the AND and BMUL rows a verifier circuit spends on the Merkle
//! openings of one proof: `docs/parameters.md` section 9 (anatomy and reductions).
//!
//!   merklecount <queries> <spec>...        spec = <leaf bytes>:<tree depth>[:<layer depth>]
//!   merklecount <queries> v<bytes>:<leaf bytes>      a whole committed vector (terminal codeword)
//!
//! A leaf's bytes are rounded up to whole 16-byte elements of the pin's field: the hash gadgets
//! see bytes, so a leaf of 256-bit elements, a salt and a tag byte is counted by its byte length
//! (a tag byte that crosses no block boundary costs nothing; the tool is given the length with
//! the tag when it does). The layer depth defaults to the native rule `ceil(log2 queries)`.
//! The build's Merkle hash is counted (`--features blake3` for BLAKE3). Pin's field only.

use binius_frontend::{CircuitBuilder, CircuitStat, Wire};
use binius_recursion::merkle::{self, Digest, Element};

fn elements(b: &CircuitBuilder, n: usize) -> Vec<Element> {
	(0..n).map(|_| std::array::from_fn(|_| b.add_witness())).collect()
}

fn digests(b: &CircuitBuilder, n: usize) -> Vec<Digest> {
	(0..n).map(|_| std::array::from_fn(|_| b.add_witness())).collect()
}

fn main() {
	let a: Vec<String> = std::env::args().collect();
	let q: usize = a[1].parse().unwrap();
	let (mut and, mut bmul) = (0, 0);
	for spec in &a[2..] {
		let builder = CircuitBuilder::new();
		let root: Digest = std::array::from_fn(|_| builder.add_inout());
		let text;
		if let Some(rest) = spec.strip_prefix('v') {
			let p: Vec<usize> = rest.split(':').map(|x| x.parse().unwrap()).collect();
			let data = elements(&builder, p[0] / 16);
			merkle::verify_vector(&builder, root, &data, p[1] / 16);
			text = format!("whole vector of {} bytes, leaves of {}", p[0], p[1]);
		} else {
			let p: Vec<usize> = spec.split(':').map(|x| x.parse().unwrap()).collect();
			let (leaf, depth) = (p[0].div_ceil(16), p[1]);
			let layer_depth = p.get(2).copied().unwrap_or_else(|| (q.next_power_of_two().trailing_zeros() as usize).min(depth));
			let layer = digests(&builder, 1 << layer_depth);
			merkle::verify_layer(&builder, root, &layer);
			let indices: Vec<Wire> = (0..q).map(|_| builder.add_inout()).collect();
			let (pairs, rest) = indices.as_chunks::<2>();
			for pair in pairs {
				let v = [elements(&builder, leaf), elements(&builder, leaf)];
				let br = [digests(&builder, depth - layer_depth), digests(&builder, depth - layer_depth)];
				merkle::verify_opening_2x(&builder, *pair, [&v[0], &v[1]], layer_depth, depth, &layer, [&br[0], &br[1]]);
			}
			for index in rest {
				let v = elements(&builder, leaf);
				let br = digests(&builder, depth - layer_depth);
				merkle::verify_opening(&builder, *index, &v, layer_depth, depth, &layer, &br);
			}
			text = format!("leaf {} bytes, depth {depth}, layer {layer_depth}", leaf * 16);
		}
		let s = CircuitStat::collect(&builder.build());
		println!("MERKLE q {q} {text}: AND {} BMUL {}", s.n_and_constraints, s.n_bmul_constraints);
		and += s.n_and_constraints;
		bmul += s.n_bmul_constraints;
	}
	println!("MERKLE q {q} total: AND {and} BMUL {bmul}");
}
