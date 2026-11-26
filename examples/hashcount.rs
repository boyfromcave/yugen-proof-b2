//! Counts, by building the pin's gadgets, the AND rows of the hash functions considered for the
//! proof-internal Merkle trees (`docs/parameters.md` section 10.4;
//! `yugen-proofs/docs/decision-b-merkle-hash.md`). Counted, not built into the trees:
//! Keccak-f[1600], SHA-512's compression, SHA-256's compression, BLAKE3's compression.
//!
//!   hashcount

use binius_circuits::{blake3, keccak::permutation::keccak_f1600, sha256, sha512};
use binius_frontend::{CircuitBuilder, CircuitStat, Wire};

fn count(build: impl FnOnce(&CircuitBuilder)) -> (usize, usize) {
	let builder = CircuitBuilder::new();
	build(&builder);
	let stat = CircuitStat::collect(&builder.build());
	(stat.n_and_constraints, stat.n_bmul_constraints)
}

fn wires<const N: usize>(b: &CircuitBuilder) -> [Wire; N] {
	std::array::from_fn(|_| b.add_inout())
}

fn bind(b: &CircuitBuilder, out: &[Wire]) {
	for &wire in out {
		let public = b.add_inout();
		b.assert_eq("out", wire, public);
	}
}

fn main() {
	let keccak = count(|b| {
		let mut state: [Wire; 25] = wires(b);
		keccak_f1600(b, &mut state);
		bind(b, &state);
	});
	let sha512 = count(|b| {
		let out = sha512::compress(b, sha512::State::public(b), wires(b));
		bind(b, &out.0);
	});
	let sha256 = count(|b| {
		let out = sha256::sha256_compress(b, sha256::State::public(b), wires(b));
		bind(b, &out.0);
	});
	let blake = count(|b| {
		let out = blake3::blake3_compress(b, wires(b), wires(b), b.add_inout(), b.add_inout(), b.add_inout());
		bind(b, &out);
	});
	println!("HASHCOUNT one call, alone (AND, BMUL): Keccak-f[1600] {keccak:?}; SHA-512 compression {sha512:?}; SHA-256 compression {sha256:?}; BLAKE3 compression {blake:?}");
	// Calls a two-to-one node and a leaf of `len` bytes need, by the functions' block rules.
	let sponge = |rate: usize, len: usize| (len + 1).div_ceil(rate);
	let md = |block: usize, len_field: usize, len: usize| (len + 1 + len_field).div_ceil(block);
	println!("HASHCOUNT calls for a node of two digests and for leaves of 129/128, 193/192, 321/320 bytes (tagged where the function needs a tag)");
	for (name, digest, per_call, calls) in [
		("SHA-256 (256-bit digest; node = one compression from IV')", 32usize, sha256.0, Box::new(move |len: usize, node: bool| if node { 1 } else { md(64, 8, len + 1) }) as Box<dyn Fn(usize, bool) -> usize>),
		("BLAKE3 derive_key (256-bit digest)", 32, blake.0, Box::new(|len, _| len.div_ceil(64))),
		("SHA-384 / SHA-512 truncated to 384 (tagged node 0x22 || l || r)", 48, sha512.0, Box::new(move |len, _| md(128, 16, len + 1))),
		("SHA-512 (512-bit digest, tagged node)", 64, sha512.0, Box::new(move |len, _| md(128, 16, len + 1))),
		("Keccak-256 (rate 136, tagged)", 32, keccak.0, Box::new(move |len, _| sponge(136, len + 1))),
		("SHA3-384 (rate 104, tagged)", 48, keccak.0, Box::new(move |len, _| sponge(104, len + 1))),
		("SHAKE256 with 384-bit output (rate 136, tagged)", 48, keccak.0, Box::new(move |len, _| sponge(136, len + 1))),
		("SHAKE256 with 512-bit output (rate 136, tagged)", 64, keccak.0, Box::new(move |len, _| sponge(136, len + 1))),
	] {
		let node = calls(2 * digest, true);
		// Leaves: two 32-byte symbols, a coset of four and of eight, each with a 64-byte salt.
		let leaves = [128usize, 192, 320].map(|len| calls(len, false));
		println!(
			"HASHCOUNT {name}: {per_call} AND a call; node {node} call(s) = {} AND; leaves of 128, 192, 320 bytes: {:?} calls = {:?} AND",
			node * per_call,
			leaves,
			leaves.map(|c| c * per_call)
		);
	}
}
