// Copyright 2026 The Ycash developers

//! The BLAKE3 Merkle gadgets against the native committing scheme (`Blake3HashSuite`), and their
//! pinned costs. Yugen local change (VENDOR.md change 28).

use std::array;

use binius_core::Word;
// Yugen (VENDOR.md change 30): the gadgets hash sixteen-byte units, so these tests keep the
// GHASH field as their element in either build; a 256-bit element is two units.
use binius_field::Ghash128b as B128;
use binius_frontend::{CircuitBuilder, CircuitStat, PopulateError, WitnessFiller};
use binius_hash::{Blake3Compression, Blake3HashSuite, CompressionFunction, hash_leaf};
use binius_iop::merkle_tree::MerkleTreeScheme;
use binius_iop_prover::merkle_tree::{MerkleTreeProver, prover::BinaryMerkleTreeProver};
use binius_transcript::{ProverTranscript, fiat_shamir::HasherChallenger};
use digest::Output;
use rand::{RngExt, SeedableRng, rngs::StdRng};
use sha2::Sha256;

use super::*;

type Prover = BinaryMerkleTreeProver<B128, Blake3HashSuite>;
type Challenger = HasherChallenger<Sha256>;
type Hash = <Blake3HashSuite as binius_hash::HashSuite>::LeafHash;

fn random_values(rng: &mut StdRng, n: usize) -> Vec<B128> {
	(0..n).map(|_| B128::from(rng.random::<u128>())).collect()
}

fn digest_bytes(digest: &Output<Hash>) -> [u8; 32] {
	(*digest).into()
}

fn element_wires(builder: &CircuitBuilder, n: usize) -> Vec<Element> {
	(0..n).map(|_| array::from_fn(|_| builder.add_witness())).collect()
}

fn digest_wires(builder: &CircuitBuilder, n: usize) -> Vec<Digest> {
	(0..n).map(|_| array::from_fn(|_| builder.add_witness())).collect()
}

fn fill_elements(w: &mut WitnessFiller<'_>, wires: &[Element], values: &[B128]) {
	assert_eq!(wires.len(), values.len());
	for (element, value) in wires.iter().zip(values) {
		populate_element(w, element, u128::from(*value));
	}
}

fn fill_digests(w: &mut WitnessFiller<'_>, wires: &[Digest], bytes: &[[u8; 32]]) {
	assert_eq!(wires.len(), bytes.len());
	for (digest, bytes) in wires.iter().zip(bytes) {
		populate_digest(w, digest, bytes);
	}
}

/// Populates and verifies; an unsatisfied assertion is the error.
fn settle(circuit: &binius_frontend::Circuit, mut w: WitnessFiller<'_>) -> Result<(), PopulateError> {
	circuit.populate_wire_witness(&mut w)?;
	circuit.constraint_system().verify(&w.into_value_vec()).expect("a satisfied circuit must verify");
	Ok(())
}

#[test]
fn digest_words_are_the_little_endian_tape_words() {
	let bytes: [u8; 32] = array::from_fn(|i| i as u8);
	let words = digest_words(&bytes);
	for (j, word) in words.iter().enumerate() {
		assert_eq!(word.to_le_bytes(), bytes[8 * j..8 * j + 8]);
	}
}

/// One leaf alone and two leaves in the two-lane form, against the native leaf hash; a leaf of
/// 4 elements is exactly one block (the shared-core path), 6 is the form-T salted leaf's length
/// in 128-bit elements, 80 spans two chunks.
#[test]
fn leaf_digests_match_the_native_hash() {
	let mut rng = StdRng::seed_from_u64(1);
	for n in [1usize, 2, 3, 4, 5, 6, 8, 16, 32, 64, 80] {
		let leaves = [random_values(&mut rng, n), random_values(&mut rng, n)];
		let expected = leaves.each_ref().map(|v| digest_bytes(&hash_leaf::<B128, Blake3HashSuite>(v).unwrap()));
		let builder = CircuitBuilder::new();
		let wires = [element_wires(&builder, n), element_wires(&builder, n)];
		let claimed: [Digest; 4] = array::from_fn(|_| array::from_fn(|_| builder.add_inout()));
		builder.assert_eq_v("solo0", leaf_digest(&builder, &wires[0]), claimed[0]);
		builder.assert_eq_v("solo1", leaf_digest(&builder, &wires[1]), claimed[1]);
		let pair = leaf_digest_2x(&builder, [&wires[0], &wires[1]]);
		builder.assert_eq_v("pair0", pair[0], claimed[2]);
		builder.assert_eq_v("pair1", pair[1], claimed[3]);
		let circuit = builder.build();
		let mut w = circuit.new_witness_filler();
		for i in 0..2 {
			fill_elements(&mut w, &wires[i], &leaves[i]);
			populate_digest(&mut w, &claimed[i], &expected[i]);
			populate_digest(&mut w, &claimed[2 + i], &expected[i]);
		}
		settle(&circuit, w).unwrap_or_else(|e| panic!("leaf of {n} elements: {e}"));

		// A changed claimed digest is refused.
		let mut w = circuit.new_witness_filler();
		let mut wrong = expected[0];
		wrong[31] ^= 0x80;
		for i in 0..2 {
			fill_elements(&mut w, &wires[i], &leaves[i]);
			populate_digest(&mut w, &claimed[i], &expected[i]);
			populate_digest(&mut w, &claimed[2 + i], if i == 0 { &wrong } else { &expected[i] });
		}
		assert!(settle(&circuit, w).is_err(), "leaf of {n} elements: a wrong digest must be refused");
	}
}

#[test]
fn nodes_match_the_native_compression() {
	let mut rng = StdRng::seed_from_u64(2);
	for _ in 0..4 {
		let children: [[u8; 32]; 4] = array::from_fn(|_| array::from_fn(|_| rng.random()));
		let native = |l: usize, r: usize| digest_bytes(&Blake3Compression.compress([children[l].into(), children[r].into()]));
		let expected = [native(0, 1), native(2, 3)];
		let builder = CircuitBuilder::new();
		let inputs = digest_wires(&builder, 4);
		let claimed: [Digest; 4] = array::from_fn(|_| array::from_fn(|_| builder.add_inout()));
		builder.assert_eq_v("solo0", compress_node(&builder, inputs[0], inputs[1]), claimed[0]);
		builder.assert_eq_v("solo1", compress_node(&builder, inputs[2], inputs[3]), claimed[1]);
		let pair = compress_node_2x(&builder, [(inputs[0], inputs[1]), (inputs[2], inputs[3])]);
		builder.assert_eq_v("pair0", pair[0], claimed[2]);
		builder.assert_eq_v("pair1", pair[1], claimed[3]);
		let circuit = builder.build();
		let mut w = circuit.new_witness_filler();
		fill_digests(&mut w, &inputs, &children);
		for i in 0..4 {
			populate_digest(&mut w, &claimed[i], &expected[i % 2]);
		}
		settle(&circuit, w).expect("nodes must match the native compression");
	}
}

struct Opening {
	values: Vec<B128>,
	branch: Vec<[u8; 32]>,
	layer: Vec<[u8; 32]>,
	root: [u8; 32],
}

fn prove_opening(data: &[B128], batch_size: usize, log_len: usize, layer_depth: usize, index: usize) -> Opening {
	let prover = Prover::new();
	let (commitment, tree) = prover.commit(data, batch_size);
	let mut writer = ProverTranscript::new(Challenger::default());
	prover.prove_opening(&tree, layer_depth, index, &mut writer.message());
	let mut reader = writer.into_verifier();
	let mut message = reader.message();
	let branch = (0..log_len - layer_depth)
		.map(|_| digest_bytes(&message.read::<Output<Hash>>().unwrap()))
		.collect();
	Opening {
		values: data[index * batch_size..(index + 1) * batch_size].to_vec(),
		branch,
		layer: prover.layer(&tree, layer_depth).iter().map(digest_bytes).collect(),
		root: digest_bytes(&commitment.root),
	}
}

/// One circuit with the layer check, a lone opening and a paired opening of the same tree.
fn run(openings: [&Opening; 2], layer_depth: usize, tree_depth: usize, indices: [u64; 2]) -> Result<(), PopulateError> {
	let builder = CircuitBuilder::new();
	let index: [Wire; 2] = array::from_fn(|_| builder.add_inout());
	let values = openings.map(|o| element_wires(&builder, o.values.len()));
	let branch = openings.map(|o| digest_wires(&builder, o.branch.len()));
	let layer: Vec<Digest> = (0..openings[0].layer.len()).map(|_| array::from_fn(|_| builder.add_witness())).collect();
	let root: Digest = array::from_fn(|_| builder.add_inout());
	verify_layer(&builder, root, &layer);
	verify_opening(&builder, index[0], &values[0], layer_depth, tree_depth, &layer, &branch[0]);
	verify_opening_2x(&builder, index, [&values[0], &values[1]], layer_depth, tree_depth, &layer, [&branch[0], &branch[1]]);
	let circuit = builder.build();
	let mut w = circuit.new_witness_filler();
	for q in 0..2 {
		w[index[q]] = Word(indices[q]);
		fill_elements(&mut w, &values[q], &openings[q].values);
		fill_digests(&mut w, &branch[q], &openings[q].branch);
	}
	fill_digests(&mut w, &layer, &openings[0].layer);
	populate_digest(&mut w, &root, &openings[0].root);
	settle(&circuit, w)
}

#[test]
fn openings_of_the_native_committer_are_accepted_and_changed_ones_refused() {
	let mut rng = StdRng::seed_from_u64(8);
	// (log leaves, elements a leaf): one-block leaves (4), salted form-T leaves (6), a fold coset
	// of 16, a single element.
	for (log_len, batch_size) in [(1usize, 16usize), (3, 4), (4, 6), (4, 1), (5, 2)] {
		let data = random_values(&mut rng, batch_size << log_len);
		for layer_depth in [0, log_len / 2, log_len] {
			for index in 0..(1usize << log_len) {
				let other = (index * 5 + 3) % (1 << log_len);
				let a = prove_opening(&data, batch_size, log_len, layer_depth, index);
				let b = prove_opening(&data, batch_size, log_len, layer_depth, other);
				run([&a, &b], layer_depth, log_len, [index as u64, other as u64])
					.unwrap_or_else(|e| panic!("opening {index}/{other} at layer {layer_depth} of 2^{log_len}: {e}"));
			}
		}
		// Refusals at the middle layer: a changed value, a changed sibling, a wrong index, a
		// changed root.
		let (layer_depth, index, other) = (log_len / 2, 1usize, 0usize);
		let a = prove_opening(&data, batch_size, log_len, layer_depth, index);
		let b = prove_opening(&data, batch_size, log_len, layer_depth, other);
		let ok = [index as u64, other as u64];
		let mut bad = prove_opening(&data, batch_size, log_len, layer_depth, index);
		bad.values[0] += B128::from(1u128);
		assert!(run([&bad, &b], layer_depth, log_len, ok).is_err(), "a changed leaf value");
		let mut bad = prove_opening(&data, batch_size, log_len, layer_depth, other);
		bad.values[batch_size - 1] += B128::from(1u128 << 100);
		assert!(run([&a, &bad], layer_depth, log_len, ok).is_err(), "a changed value in the second lane");
		if log_len > layer_depth {
			let mut bad = prove_opening(&data, batch_size, log_len, layer_depth, index);
			bad.branch[0][7] ^= 1;
			assert!(run([&bad, &b], layer_depth, log_len, ok).is_err(), "a changed sibling");
			assert!(run([&a, &b], layer_depth, log_len, [index as u64 ^ 1, other as u64]).is_err(), "a wrong index");
		}
		let mut bad = prove_opening(&data, batch_size, log_len, layer_depth, index);
		bad.root[0] ^= 1;
		assert!(run([&bad, &b], layer_depth, log_len, ok).is_err(), "a changed root");
	}
}

#[test]
fn a_committed_vector_is_rebuilt() {
	let mut rng = StdRng::seed_from_u64(11);
	for (log_len, batch_size) in [(0usize, 4usize), (3, 8), (3, 64)] {
		let data = random_values(&mut rng, batch_size << log_len);
		let (commitment, _) = Prover::new().commit(&data, batch_size);
		for corrupt in [false, true] {
			let builder = CircuitBuilder::new();
			let wires = element_wires(&builder, data.len());
			let root: Digest = array::from_fn(|_| builder.add_inout());
			verify_vector(&builder, root, &wires, batch_size);
			let circuit = builder.build();
			let mut w = circuit.new_witness_filler();
			let mut values = data.clone();
			if corrupt {
				values[data.len() - 1] += B128::from(1u128);
			}
			fill_elements(&mut w, &wires, &values);
			populate_digest(&mut w, &root, &digest_bytes(&commitment.root));
			assert_eq!(settle(&circuit, w).is_err(), corrupt);
		}
	}
}

fn cost(build: impl FnOnce(&CircuitBuilder)) -> (usize, usize) {
	let builder = CircuitBuilder::new();
	build(&builder);
	let stat = CircuitStat::collect(&builder.build());
	(stat.n_and_constraints, stat.n_bmul_constraints)
}

fn bind(builder: &CircuitBuilder, digest: Digest) {
	let out: Digest = array::from_fn(|_| builder.add_inout());
	builder.assert_eq_v("out", digest, out);
}

/// The figures of the module's cost table and of `docs/parameters.md` section 9.
#[test]
fn costs_are_the_documented_ones() {
	let node = cost(|b| {
		let d = digest_wires(b, 2);
		bind(b, compress_node(b, d[0], d[1]));
	});
	let pair = cost(|b| {
		let d = digest_wires(b, 4);
		for digest in compress_node_2x(b, [(d[0], d[1]), (d[2], d[3])]) {
			bind(b, digest);
		}
	});
	let leaf = |n: usize| {
		cost(|b| {
			let v = element_wires(b, n);
			bind(b, leaf_digest(b, &v));
		})
	};
	let leaf_pair = |n: usize| {
		cost(|b| {
			let (v, u) = (element_wires(b, n), element_wires(b, n));
			for digest in leaf_digest_2x(b, [&v, &u]) {
				bind(b, digest);
			}
		})
	};
	println!(
		"BLAKE3 costs (AND, BMUL): node {node:?}, node pair {pair:?}, leaf of 4 (64 B) {:?}, pair {:?}, leaf of 6 (96 B) {:?}, pair {:?}, 8 {:?}, 12 {:?}, 16 {:?}, 32 {:?}, 64 {:?}",
		leaf(4), leaf_pair(4), leaf(6), leaf_pair(6), leaf(8), leaf(12), leaf(16), leaf(32), leaf(64)
	);
	assert_eq!(node, (192, 0));
	assert_eq!(pair, (336, 0));
	assert_eq!(leaf(4), (192, 0));
	assert_eq!(leaf_pair(4), (336, 0));
	assert_eq!(leaf(6), (336, 0));
	assert_eq!(leaf(8), (336, 0));
	assert_eq!(leaf(16), (672, 0));
	assert_eq!(leaf(32), (1344, 0));
}
