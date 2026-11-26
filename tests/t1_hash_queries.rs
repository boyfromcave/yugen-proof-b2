//! Task T-1 of `yugen-proofs/docs/decision-qrom-counting.md` section 7.6: the hash queries of
//! system B's verifiers, counted on the code path, native and in circuit (`docs/t1-hash-queries.md`
//! states what is counted and holds the table).
//!
//! A *query* is one evaluation of one domain part of the oracle on a whole input: one SHA-256
//! of a challenge input (a key), one SHAKE256 stream point, one BLAKE3 `derive_key` leaf, one
//! BLAKE3 `derive_key` node. Native calls are counted where the digest is computed
//! (`binius_iop::merkle_tree::count`, the trace of `binius_transcript::fiat_shamir::spbcs`); a
//! recorded verifier's gadgets where they are emitted (`binius_recursion::count`); VENDOR.md
//! change 45.
//!
//! Definitions (Published, taken through the record): `k_q = 2 N_msg + n_B + q_IOP (1 +
//! floor(log2(2 max(1, l_max))))` and `c = N_msg max(1, m)` are Definition I.1 of Sharp and
//! Grubbs, "Faster and Smaller Anonymous Credentials from Standardized Signatures", ePrint
//! 2026/2615, and the hypothesis "the verifier makes at most `k_q` hash queries" is that
//! paper's Theorem 6.6 (2), as `decision-qrom-counting.md` section 7 reads them; this
//! repository did not read the paper. The counting method and these tests are Original (the
//! Ycash developers, 2026).
//!
//! The tests marked `#[ignore]` read the recorded chain of `target/u2` (or `T1_DIR`): leaf
//! proofs, node proofs, slots (`bench/u-chain-20261120-p.sh`). They exist for the build
//! `cat1t,blake3`.

#![cfg(all(feature = "recursion", feature = "cat1t", feature = "blake3", not(feature = "johnson")))]

mod common;

use std::rc::Rc;

use binius_core::{
	constraint_system::{AndConstraint, BmulConstraint, ConstraintSystem, ImulConstraint, ZeroConstraint},
	word::Word,
};
use binius_hash::StdHashSuite;
use binius_iop::merkle_tree::count as native_count;
use binius_recursion::count as circuit_count;
use binius_transcript::{
	VerifierTranscript,
	fiat_shamir::spbcs::{Event, trace},
};
use binius_verifier::config::StdChallenger;
use yugen_proof_b2::{
	bundle, groups, node,
	params::{self, Row},
	prove::{StatementId, WALLET_MODE0},
	stamp, statement,
	witness::Public,
};

/// The quantities of T-1 items 1 to 3, 5 and 7 for one verifier of one shape.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Counts {
	/// (a) challenge-input (key) queries, (b) stream queries, (c) final-digest queries of merges.
	keys: usize,
	streams: usize,
	finals: usize,
	/// (d) leaf queries and (e) node queries (cap layers folded to their roots included): the
	/// calls counted, and the largest count any accepted proof of the shape gives.
	leaf: usize,
	node: usize,
	leaf_max: usize,
	node_max: usize,
	/// `|J_V|`, `|J_P|`, `m`, `n_B`, `n_J`.
	j_v: usize,
	j_p: usize,
	m: usize,
	n_b: usize,
	n_j: usize,
	/// Opening records checked: the places of every multi-opening (padded and repeated places
	/// included) and every leaf of a vector opened in full.
	q_iop: usize,
	query_records: usize,
	vector_records: usize,
	/// Trees opened at the query places; log2 of the largest leaf count.
	trees: usize,
	log_l_max: usize,
	/// `(log2 leaves, elements a leaf, salt elements, cap layer depth)` of every oracle, in
	/// commitment order; a vector opened in full has cap depth `usize::MAX`.
	oracles: Vec<(usize, usize, usize, usize)>,
	/// Stream bytes the challenges of a verifier message read: shortest and longest.
	stream_min: usize,
	stream_max: usize,
	/// Oracle strings of each prover message that commits any (`m_i > 0`), by the index of the
	/// verifier message that follows it.
	m_i: Vec<(usize, usize)>,
	/// Stream bytes a message, in order (for the sampler evidence).
	stream_lens: Vec<usize>,
	/// For each verifier message: whether item bytes were absorbed since the one before.
	prover_before: Vec<bool>,
	/// The verifier message that draws the query indices.
	query_message: usize,
}

impl Counts {
	fn n_msg(&self) -> usize {
		self.j_v + self.j_p
	}

	/// `1 + floor(log2(2 max(1, l_max)))`.
	fn path(&self) -> usize {
		2 + self.log_l_max
	}

	fn k_q(&self) -> usize {
		2 * self.n_msg() + self.n_b + self.q_iop * self.path()
	}

	fn c(&self) -> usize {
		self.n_msg() * self.m.max(1)
	}

	fn c_prime(&self) -> usize {
		self.c().max(2) + self.n_j + 1
	}

	/// The two inequalities of item 3, on the counted calls and on the largest counts.
	fn assert_bounds(&self, what: &str) {
		assert!(self.keys + self.streams + self.finals <= 2 * self.n_msg() + self.n_b, "{what}: (a) + (b) + (c) = {} above 2 N_msg + n_B = {}", self.keys + self.streams + self.finals, 2 * self.n_msg() + self.n_b);
		for (leaf, node) in [(self.leaf, self.node), (self.leaf_max, self.node_max)] {
			assert!(leaf + node <= self.q_iop * self.path(), "{what}: (d) + (e) = {} above q_IOP x {} = {}", leaf + node, self.path(), self.q_iop * self.path());
		}
		assert!(self.leaf <= self.leaf_max && self.node <= self.node_max);
		assert!(self.keys + self.streams + self.finals + self.leaf_max + self.node_max <= self.k_q(), "{what}: the verifier's queries are at most k_q");
	}

	/// One machine-readable line (item 4; `docs/t1-hash-queries.md` lists the fields).
	fn line(&self, shape: &str, verifier: &str, stack: usize, rate: usize, q: usize, unit: usize, provenance: &str) -> String {
		format!(
			"T1 system=B shape={shape} verifier={verifier} stack={stack} rate=1/{} queries={q} unit={unit} j_v={} j_p={} n_msg={} m={} n_b={} n_j={} q_iop={} query_records={} vector_records={} trees={} log2_l_max={} path={} k_q={} c={} c_prime={} keys={} streams={} finals={} leaf={} node={} leaf_max={} node_max={} total_max={} stream_min={} stream_max={} b_key=32 b_leaf=32 b_node=32 b_writeback=32 provenance={provenance} commit={}",
			1 << rate, self.j_v, self.j_p, self.n_msg(), self.m, self.n_b, self.n_j, self.q_iop, self.query_records, self.vector_records, self.trees, self.log_l_max, self.path(), self.k_q(), self.c(), self.c_prime(),
			self.keys, self.streams, self.finals, self.leaf, self.node, self.leaf_max, self.node_max, self.keys + self.streams + self.finals + self.leaf_max + self.node_max, self.stream_min, self.stream_max, commit()
		)
	}
}

/// The commit the figures were taken at (`T1_COMMIT`, set by the run that writes the result file).
fn commit() -> String {
	std::env::var("T1_COMMIT").unwrap_or_else(|_| "unset".into())
}

fn emit(line: &str) {
	println!("{line}");
	if let Ok(path) = std::env::var("T1_OUT") {
		use std::io::Write;
		let mut file = std::fs::OpenOptions::new().create(true).append(true).open(path).unwrap();
		writeln!(file, "{line}").unwrap();
	}
}

/// Runs a native verifier and reads its counts off the transcript's trace and the Merkle
/// scheme's count. `prefix`: bytes absorbed before the first item (an unbound transcript object
/// if the caller makes one, the tag, label, salt, length and statement).
fn native(prefix: usize, run: impl FnOnce()) -> Counts {
	trace::start();
	native_count::start();
	run();
	let events = trace::take();
	let log = native_count::take();
	let mut c = Counts::default();
	let mut pending = 0usize;
	let mut first = true;
	for event in &events {
		match event {
			Event::Absorb(bytes) => pending += bytes.len(),
			Event::Key(_) => {
				// The items of the prover message before this verifier message: what was
				// absorbed since the last key, less the prefix or the written-back digest.
				let items = pending - if first { prefix } else { 32 };
				first = false;
				pending = 0;
				c.keys += 1;
				c.j_v += 1;
				c.j_p += usize::from(items > 0);
				c.prover_before.push(items > 0);
			}
			Event::Stream(bytes) => {
				c.streams += 1;
				c.stream_lens.push(bytes.len());
			}
		}
	}
	assert_eq!(c.keys, c.streams, "one stream point a key");
	// A native verifier's last message draws the query indices.
	c.query_message = c.keys - 1;
	c.stream_min = c.stream_lens.iter().copied().min().unwrap_or(0);
	c.stream_max = c.stream_lens.iter().copied().max().unwrap_or(0);
	c.leaf = log.leaf_hashes;
	c.node = log.node_hashes;
	let (mut leaf, mut node) = (0, 0);
	let mut by_message = std::collections::BTreeMap::<usize, usize>::new();
	let mut caps = Vec::new();
	for event in &log.events {
		match *event {
			native_count::Event::Commit { depth, leaf_size, salt_size, keys } => {
				*by_message.entry(keys).or_default() += 1;
				c.oracles.push((depth, leaf_size, salt_size, usize::MAX));
				c.log_l_max = c.log_l_max.max(depth);
			}
			native_count::Event::Openings { depth, layer_depth, records, distinct, .. } => {
				c.trees += 1;
				c.query_records += records;
				caps.push((depth, layer_depth));
				// The calls of this proof: a repeated index is served from its first occurrence.
				leaf += distinct;
				node += (1 << layer_depth) - 1 + distinct * (depth - layer_depth);
				// The largest count of the shape: every index in a place of its own, as far as
				// the tree has places.
				let most = records.min(1 << depth);
				c.leaf_max += most;
				c.node_max += (1 << layer_depth) - 1 + most * (depth - layer_depth);
			}
			native_count::Event::Vector { depth, .. } => {
				c.vector_records += 1 << depth;
				leaf += 1 << depth;
				node += (1 << depth) - 1;
				c.leaf_max += 1 << depth;
				c.node_max += (1 << depth) - 1;
			}
		}
	}
	assert_eq!((c.leaf, c.node), (leaf, node), "the counted hash calls are those the openings account for");
	for (depth, layer_depth) in caps {
		let at = c.oracles.iter().position(|o| o.0 == depth && o.3 == usize::MAX).expect("an opened tree was committed");
		c.oracles[at].3 = layer_depth;
	}
	c.q_iop = c.query_records + c.vector_records;
	c.m_i = by_message.into_iter().collect();
	c.m = c.m_i.iter().map(|&(_, n)| n).max().unwrap_or(0);
	c
}

/// Records a verifier as a circuit and reads its counts: the evaluations of the whole slot
/// (the residue once, the group circuit once a group) and, second, the distinct queries of
/// parameters 16.9 (the residue and the places of the `q` queries).
fn in_circuit(record: impl FnOnce()) -> (Counts, Counts, circuit_count::Log) {
	circuit_count::start();
	record();
	let log = circuit_count::take();
	let mut c = Counts { keys: log.messages.len(), streams: log.messages.len(), j_v: log.messages.len(), ..Counts::default() };
	c.stream_lens = log.messages.iter().map(|m| m.stream_bytes).collect();
	c.stream_min = c.stream_lens.iter().copied().min().unwrap_or(0);
	c.stream_max = c.stream_lens.iter().copied().max().unwrap_or(0);
	// A prover message: bytes absorbed between two keys beyond the written-back digest (the
	// first key follows the prefix, the statement and the public words: its message is counted).
	let mut last = None;
	for message in &log.messages {
		let items = last.is_none_or(|before: usize| message.absorbed > before + 32);
		c.j_p += usize::from(items);
		c.prover_before.push(items);
		last = Some(message.absorbed);
	}
	let mut by_message = std::collections::BTreeMap::<usize, usize>::new();
	let (mut n_groups, mut unit, mut n_queries) = (0, 0, 0);
	let (mut residue, mut group) = (circuit_count::Hashes::default(), circuit_count::Hashes::default());
	for event in &log.events {
		match *event {
			circuit_count::Event::Commit { depth, leaf_size, salt_size, messages } => {
				*by_message.entry(messages).or_default() += 1;
				c.oracles.push((depth, leaf_size, salt_size, usize::MAX));
				c.log_l_max = c.log_l_max.max(depth);
			}
			circuit_count::Event::Layer { depth, layer_depth } => {
				residue.node += (1 << layer_depth) - 1;
				let at = c.oracles.iter().position(|o| o.0 == depth && o.3 == usize::MAX).expect("an opened tree was committed");
				c.oracles[at].3 = layer_depth;
			}
			circuit_count::Event::Openings { depth, layer_depth, records, in_group, .. } => {
				let part = if in_group { &mut group } else { &mut residue };
				part.leaf += records;
				part.node += records * (depth - layer_depth);
				if !in_group {
					c.trees += 1;
					c.query_records += records;
				}
			}
			circuit_count::Event::Vector { depth, .. } => {
				c.vector_records += 1 << depth;
				residue.leaf += 1 << depth;
				residue.node += (1 << depth) - 1;
			}
			circuit_count::Event::Groups { unit: u, n_queries: q, places, messages } => {
				(unit, n_queries, n_groups) = (u, q, places / u);
				c.query_message = messages - 1;
				assert_eq!(places, u * q.div_ceil(u));
			}
		}
	}
	assert_eq!((log.residue, log.group), (residue, group), "the counted gadgets are those the openings account for");
	if n_groups > 0 {
		c.trees = log.events.iter().filter(|e| matches!(e, circuit_count::Event::Openings { in_group: true, .. })).count();
		c.query_records = n_groups * unit * c.trees;
		assert_eq!(group.leaf, unit * c.trees);
	}
	c.q_iop = c.query_records + c.vector_records;
	c.m_i = by_message.into_iter().collect();
	c.m = c.m_i.iter().map(|&(_, n)| n).max().unwrap_or(0);
	// Evaluations: a fixed circuit, so the count is the same on every proof.
	c.leaf = residue.leaf + n_groups * group.leaf;
	c.node = residue.node + n_groups * group.node;
	(c.leaf_max, c.node_max) = (c.leaf, c.node);
	// Distinct queries: the repeated places make no new hash input.
	let mut distinct = c.clone();
	if n_groups > 0 {
		distinct.leaf = residue.leaf + n_queries * group.leaf / unit;
		distinct.node = residue.node + n_queries * group.node / unit;
		(distinct.leaf_max, distinct.node_max) = (distinct.leaf, distinct.node);
	}
	(c, distinct, log)
}

fn dir() -> String {
	std::env::var("T1_DIR").unwrap_or_else(|_| format!("{}/target/u2", env!("CARGO_MANIFEST_DIR")))
}

fn read_words(path: &str) -> Vec<Word> {
	std::fs::read(path).unwrap_or_else(|_| panic!("{path} is missing: the recorded chain is made by bench/u-chain-20261120-p.sh")).chunks(8).map(|c| Word::from_u64(u64::from_le_bytes(c.try_into().unwrap()))).collect()
}

fn read(path: &str) -> Vec<u8> {
	std::fs::read(path).unwrap_or_else(|_| panic!("{path} is missing: the recorded chain is made by bench/u-chain-20261120-p.sh"))
}

/// The verifying key of the mode-0 wallet leaf under `row`, and its statement identifier.
fn leaf_key(row: Row) -> (binius_verifier::zk_config::ZKVerifier<StdHashSuite>, Vec<u8>) {
	let st = statement::build(None);
	let cs = st.circuit.constraint_system();
	let verifier = row.zk_verifier(cs.clone(), true);
	let mut id = StatementId::with_row(WALLET_MODE0, cs, row, true);
	id.wrapper_derives_public = true;
	(verifier, id.bytes())
}

fn leaf_public(name: &str) -> Vec<Word> {
	let vectors = common::load("statement");
	let v = vectors.iter().find(|v| v["name"] == name).unwrap();
	Public::from_json(&v["public"]).unwrap().words().into_iter().map(Word::from_u64).collect()
}

/// The name of every node of the one merge shape (`examples/recbench.rs`, `UNODE_NAME`).
const UNODE_NAME: &str = "bundle/node/mode0";

fn node_id(key: [u8; 32], row: Row) -> Vec<u8> {
	let mut id = StatementId::from_digest(UNODE_NAME, key, row.log_inv_rate as usize);
	id.row = row;
	id.bytes()
}

/// What a verifier that defers the wiring reads of a node's system (`examples/recbench.rs`,
/// `u_verifier_inputs`): the stated rows, private words and constants of `upad.bin`, and the
/// public length. The rows carry no terms: the wiring is not read.
fn node_sizes(n_inout: usize) -> ConstraintSystem {
	let words = read_words(&format!("{}/upad.bin", dir())).iter().map(|w| w.as_u64()).collect::<Vec<_>>();
	let pad = stamp::Pad::from_words(&words[3..]);
	ConstraintSystem {
		constants: pad.constants.clone(),
		n_inout,
		n_private: pad.n_private,
		zero_constraints: (0..pad.rows[0]).map(|_| ZeroConstraint(std::array::from_fn(|_| Vec::new()))).collect(),
		and_constraints: (0..pad.rows[1]).map(|_| AndConstraint(std::array::from_fn(|_| Vec::new()))).collect(),
		imul_constraints: (0..pad.rows[2]).map(|_| ImulConstraint(std::array::from_fn(|_| Vec::new()))).collect(),
		bmul_constraints: (0..pad.rows[3]).map(|_| BmulConstraint(std::array::from_fn(|_| Vec::new()))).collect(),
	}
}

/// Public words of a node of the recorded chain.
fn n_node_inout() -> usize {
	read_words(&format!("{}/unode0.inout", dir())).len()
}

/// The native verifier of a node proof with the wiring deferred (`wiring::verify_with` without
/// the evaluation of the wiring claim, which is field arithmetic and makes no hash call): the
/// reduction, the opening and the transcript's end.
fn verify_node(verifier: &binius_verifier::Verifier<StdHashSuite>, id: &[u8], inout: &[Word], proof: Vec<u8>) -> Result<(), String> {
	use binius_ip::channel::WordIPVerifierChannel;
	let mut transcript = VerifierTranscript::new(StdChallenger::default(), proof);
	transcript.bind_statement(id).map_err(|e| format!("{e:?}"))?;
	let mut channel = verifier.iop_compiler().create_channel_from_transcript::<StdHashSuite, _, _>(&mut transcript);
	let words = channel.observe_words(inout);
	let _claim = verifier.iop_verifier().verify(&words, &mut channel).map_err(|e| e.to_string())?;
	channel.finish().map_err(|e| e.to_string())?;
	transcript.finalize().map_err(|e| format!("{e:?}"))
}

/// Bytes a transcript absorbs before its first item: the tag, the label, the salt, the length
/// and the statement.
fn prefix(id: &[u8]) -> usize {
	1 + 16 + binius_transcript::fiat_shamir::spbcs::SALT_BYTES + 4 + id.len()
}

/// Bytes of the unbound transcript object a verifier makes before it reads the proof's salt
/// (`tests/spbcs_vectors.rs`): no part of the bound transcript.
const UNBOUND: usize = 1 + 16 + binius_transcript::fiat_shamir::spbcs::SALT_BYTES + 4;

fn serialized(cs: &ConstraintSystem) -> Vec<u8> {
	use binius_utils::SerializeBytes;
	let mut bytes = Vec::new();
	cs.serialize(&mut bytes).unwrap();
	bytes
}

/// Records the leaf slot (the verifier of a zero-knowledge wallet leaf proof, with query
/// groups) under `row` in groups of `unit`; returns the group circuit's system.
fn record_leaf_slot(row: Row, unit: usize) -> ConstraintSystem {
	let (verifier, id) = leaf_key(row);
	let shared = Rc::new(binius_recursion::Shared::new());
	let mut recording = binius_recursion::ZkRecording::record_with(shared, &verifier, Some(&id), binius_recursion::Discharge::Deferred, Some(unit)).unwrap();
	let groups = recording.take_query_groups().expect("the query phase is recorded as groups");
	groups.recorded.circuit.constraint_system().clone()
}

/// Records the merge slot (the verifier of a node proof of either kind, with query groups;
/// `examples/recbench.rs`, `u_record`) under `row` in groups of `unit`.
fn record_merge_slot(row: Row, unit: usize) -> ConstraintSystem {
	use binius_recursion::StatementPart;
	let verifier = row.verifier_deferring_wiring(node_sizes(n_node_inout()));
	let shared = Rc::new(binius_recursion::Shared::new());
	let digest: [binius_frontend::Wire; 4] = std::array::from_fn(|_| shared.builder().add_witness());
	let template = node_id([0u8; 32], row);
	let at = template.len() - 1 - row.bytes().len() - 32;
	assert!(template[at..at + 32].iter().all(|&b| b == 0));
	let parts = [StatementPart::Const(&template[..at]), StatementPart::Le64(digest[0]), StatementPart::Le64(digest[1]), StatementPart::Le64(digest[2]), StatementPart::Le64(digest[3]), StatementPart::Const(&template[at + 32..])];
	let mut recording = binius_recursion::PlainRecording::record_with_parts(shared, &verifier, Some(&parts), Some(unit)).unwrap();
	let groups = recording.take_query_groups().expect("the query phase is recorded as groups");
	groups.recorded.circuit.constraint_system().clone()
}

fn dump(what: &str, c: &Counts) {
	println!("T1-DETAIL {what}: oracles (log2 leaves, elements a leaf, salt elements, cap depth; -1: opened in full) {:?}", c.oracles.iter().map(|o| (o.0, o.1, o.2, if o.3 == usize::MAX { -1 } else { o.3 as i64 })).collect::<Vec<_>>());
	println!("T1-DETAIL {what}: m_i by the verifier message that follows {:?}; stream bytes a message {:?}", c.m_i, c.stream_lens);
}

/// log2 of the elements of the largest committed oracle: the line's `stack`.
fn stack(c: &Counts) -> usize {
	c.oracles.iter().map(|o| o.0 + o.1.trailing_zeros() as usize).max().unwrap_or(0)
}

/// The native verifier's largest counts from a recording of the same verifier at `q` queries
/// (by formula, not run): the verifier messages up to the query message (a recorded
/// zero-knowledge leaf verifier goes on after it: the slot's own reduction of the public
/// claim), `q` places a tree, a repeated index hashed once.
fn native_by_formula(recorded: &Counts, q: usize) -> Counts {
	let at = recorded.query_message;
	assert!(q > 0 && recorded.stream_lens[at] >= 4 * q);
	let mut c = Counts { j_v: at + 1, keys: at + 1, streams: at + 1, ..recorded.clone() };
	c.stream_lens.truncate(at + 1);
	c.prover_before.truncate(at + 1);
	c.j_p = c.prover_before.iter().filter(|&&p| p).count();
	c.stream_min = c.stream_lens.iter().copied().min().unwrap();
	c.stream_max = c.stream_lens.iter().copied().max().unwrap();
	(c.leaf_max, c.node_max, c.query_records) = (0, 0, 0);
	for &(depth, _, _, cap) in &recorded.oracles {
		if cap == usize::MAX {
			c.leaf_max += 1 << depth;
			c.node_max += (1 << depth) - 1;
		} else {
			let most = q.min(1 << depth);
			c.leaf_max += most;
			c.node_max += (1 << cap) - 1 + most * (depth - cap);
			c.query_records += q;
		}
	}
	c.q_iop = c.query_records + c.vector_records;
	(c.leaf, c.node) = (c.leaf_max, c.node_max);
	c
}

/// `k_q` of the calculator (`yugen-proofs/soundness`, `category.b_counts`) at `places` query
/// places a tree and rate `2^-rate`: 600 verifier and 600 prover messages (the row budget), six
/// trees, every record a path of a tree of `2^(28 + rate)` leaves.
fn calculator_kq(places: usize, rate: usize) -> usize {
	2 * 1200 + 6 * places * (2 + 28 + rate)
}

/// The figures reported for the certified row (192 queries at rate 1/8, cap layer 5), as
/// `docs/t1-hash-queries.md` and `bench/results/t1-kq-20261120-p.txt` state them:
/// `(|J_V|, |J_P|, m, q_IOP, log2 l_max, (d) largest, (e) largest, k_q)`.
const LEAF_NATIVE: (usize, usize, usize, usize, usize, usize, usize, usize) = (127, 127, 1, 1160, 21, 1160, 12_865, 27_188);
const LEAF_SLOT: (usize, usize, usize, usize, usize, usize, usize, usize) = (138, 138, 1, 1160, 21, 1160, 12_865, 27_232);
const NODE_NATIVE: (usize, usize, usize, usize, usize, usize, usize, usize) = (143, 143, 1, 968, 21, 968, 9_954, 22_836);
const NODE_SLOT: (usize, usize, usize, usize, usize, usize, usize, usize) = (143, 143, 1, 983, 21, 983, 10_107, 23_181);

fn figures(c: &Counts) -> (usize, usize, usize, usize, usize, usize, usize, usize) {
	(c.j_v, c.j_p, c.m, c.q_iop, c.log_l_max, c.leaf_max, c.node_max, c.k_q())
}

/// Item 9 on the code path: the stream bytes of every verifier message are a function of the
/// shape (no sampler reads again after a rejected draw): whole field elements of 32 bytes,
/// and in the one query message four bytes an index after the elements drawn with them.
fn assert_sampler_shape(c: &Counts, q: usize, last: bool) {
	let query = c.query_message;
	for (i, &n) in c.stream_lens.iter().enumerate() {
		let elements = if i == query { n.checked_sub(4 * q).expect("the query message reads four bytes an index") } else { n };
		assert!(elements % 32 == 0 && n >= 32, "message {i} reads {n} bytes: not whole field elements");
	}
	if last {
		assert_eq!(query + 1, c.stream_lens.len(), "the query message is the verifier's last");
	}
}

const CERTIFIED_RATE: usize = 3;

/// The candidate rows (list regime, `m = 10`) as `examples/recbench.rs` `qleaf` makes them in
/// this build: counted, never proven here.
fn candidate_row(rate: usize) -> Row {
	let queries = if rate == 3 { params::JOHNSON_QUERIES_RATE_8 } else { params::JOHNSON_QUERIES_RATE_16 };
	Row { n_queries: queries, level: params::Level::Cat1Johnson, proximity_m: params::JOHNSON_M, round_centibits: params::JOHNSON_ROUND_CENTIBITS[rate - 3], ..Row::of_build(rate) }
}

/// The calculator's `k_q` of every row is its formula, and every figure reported for the
/// certified row is below it (the comparison of `docs/t1-hash-queries.md` section 5).
#[test]
fn the_reported_k_q_is_below_the_calculators() {
	for rate in 1..=4 {
		let row = Row::new(params::Level::Cat1, rate);
		assert_eq!(params::CAT1_KQ[rate] as usize, calculator_kq(row.n_queries as usize, rate));
	}
	assert_eq!(params::JOHNSON_KQ[0] as usize, calculator_kq(111, 3));
	assert_eq!(params::JOHNSON_KQ[1] as usize, calculator_kq(82, 4));
	// The padded variants of the record's section 7.7.
	assert_eq!((calculator_kq(115, 3), calculator_kq(84, 4)), (25_170, 19_536));
	let calculator = params::CAT1_KQ[CERTIFIED_RATE] as usize;
	assert_eq!(calculator, 40_416);
	for reported in [LEAF_NATIVE, LEAF_SLOT, NODE_NATIVE, NODE_SLOT] {
		assert!(reported.7 <= calculator);
		// k_q from its parts.
		assert_eq!(reported.7, 2 * (reported.0 + reported.1) + reported.3 * (2 + reported.4));
		// (d) + (e) within the Merkle part, (a) + (b) + (c) within the message part.
		assert!(reported.5 + reported.6 <= reported.3 * (2 + reported.4));
		assert!(2 * reported.0 <= 2 * (reported.0 + reported.1));
	}
}

/// A transparent wallet proof made here, under two salts: the counted calls are those the
/// openings account for (asserted inside `native`), the two inequalities hold, and the stream
/// bytes of every verifier message are the same on both proofs (item 9).
#[test]
fn a_native_verifiers_calls_are_counted_and_bounded() {
	use yugen_proof_b2::{prove::PlainLeaf, witness::{Witness, fill}};
	let rate = Row::build_rates().0;
	let vectors = common::load("statement");
	let v = vectors.iter().find(|v| v["name"] == "valid-shape-1").unwrap();
	let (public, witness) = (Public::from_json(&v["public"]).unwrap(), Witness::from_json(&v["witness"]).unwrap());
	let st = statement::build(None);
	let values = fill(&st, &public, &witness.raw(&public)).unwrap();
	let leaf = PlainLeaf::setup(WALLET_MODE0, st.circuit.constraint_system(), rate);
	let words: Vec<Word> = public.words().into_iter().map(Word::from_u64).collect();
	let q = leaf.id.row.n_queries as usize;
	let mut seen = Vec::new();
	for salt_byte in [1u8, 2] {
		let proof = leaf.prove_with_salt(&values, [salt_byte; binius_transcript::fiat_shamir::spbcs::SALT_BYTES]);
		let c = native(UNBOUND + prefix(&leaf.id.bytes()), || leaf.verify_words(&words, &proof).unwrap());
		c.assert_bounds("transparent wallet proof");
		assert_sampler_shape(&c, q, true);
		assert_eq!((c.n_b, c.n_j, c.finals), (0, 0, 0));
		assert_eq!(c.query_records, q * c.trees);
		assert!(c.k_q() <= params::CAT1_KQ[rate] as usize);
		seen.push(c);
	}
	// The counts of the shape do not depend on the proof; the calls of a sample differ only
	// where an index repeats.
	let strip = |c: &Counts| Counts { leaf: 0, node: 0, ..c.clone() };
	assert_eq!(strip(&seen[0]), strip(&seen[1]));
}

/// The leaf slot at the certified row, recorded here: the counted gadgets, the reported
/// figures, the inequalities; without repeated places the distinct queries are the evaluations.
#[test]
fn the_leaf_slot_at_the_certified_row() {
	let row = Row::of_build(CERTIFIED_RATE);
	let q = row.n_queries as usize;
	let unit = groups::default_unit(&row, true);
	let (c, distinct, log) = in_circuit(|| drop(record_leaf_slot(row, unit)));
	c.assert_bounds("leaf slot");
	assert_sampler_shape(&c, q, false);
	assert_eq!(figures(&c), LEAF_SLOT);
	assert_eq!((unit, q.div_ceil(unit), c.query_records), (2, 96, 6 * 192));
	assert_eq!(distinct, c);
	assert_eq!((c.stream_min, c.stream_max), (32, 800));
	// One SHAKE256 point a message: its permutations are those of the bytes read.
	assert_eq!(log.permutations, c.stream_lens.iter().map(|&n| n.max(32).div_ceil(136)).sum::<usize>());
	assert_eq!(figures(&native_by_formula(&c, q)), LEAF_NATIVE);
}

/// The recorded proofs of the chain: both leaf proofs under the native verifier.
#[test]
#[ignore = "reads the recorded chain of target/u2 (T1_DIR)"]
fn recorded_leaf_proofs_under_the_native_verifier() {
	let row = Row::of_build(CERTIFIED_RATE);
	let q = row.n_queries as usize;
	let (verifier, id) = leaf_key(row);
	let mut recorded = None;
	let (slot, _, _) = in_circuit(|| recorded = Some(record_leaf_slot(row, groups::default_unit(&row, true))));
	assert!(serialized(&recorded.unwrap()) == read(&format!("{}/slot.grp.cs", dir())), "the group circuit counted is the stored leaf slot's");
	for (i, name) in ["valid-shape-1", "valid-shape-0"].iter().enumerate() {
		let proof = read(&format!("{}/leaf-3-{i}.bin", dir()));
		let public = leaf_public(name);
		let c = native(UNBOUND + prefix(&id), || {
			let mut t = VerifierTranscript::new(StdChallenger::default(), proof);
			verifier.verify_sig(&public, &id, &mut t).unwrap();
			t.finalize().unwrap();
		});
		c.assert_bounds("leaf proof, native");
		assert_sampler_shape(&c, q, true);
		assert_eq!(figures(&c), LEAF_NATIVE);
		assert_eq!((c.keys, c.streams, c.finals, c.n_b, c.n_j), (127, 127, 0, 0, 0));
		assert_eq!((c.stream_min, c.stream_max), (32, 800));
		// The slot reads the same stream bytes in the same messages, and goes on.
		assert_eq!(c.stream_lens[..], slot.stream_lens[..c.stream_lens.len()]);
		assert_eq!(c.oracles, slot.oracles);
		assert_eq!(c.m_i, slot.m_i);
		// The largest counts of the shape are those of the formula on the recording.
		let formula = native_by_formula(&slot, q);
		assert_eq!((c.leaf_max, c.node_max, c.q_iop), (formula.leaf_max, formula.node_max, formula.q_iop));
		if i == 0 {
			dump("leaf, native", &c);
			emit(&c.line("leaf", "native", stack(&c), CERTIFIED_RATE, q, 0, "counted-on-recorded-proof"));
			emit(&slot.line("leaf", "in-circuit", stack(&slot), CERTIFIED_RATE, q, 2, "counted-on-recorded-slot"));
		}
	}
}

/// The recorded proofs of the chain: the level-0 node proof and the three merge node proofs
/// under the native verifier, and the merge slot that verifies them in circuit.
#[test]
#[ignore = "reads the recorded chain of target/u2 (T1_DIR)"]
fn recorded_node_proofs_under_the_native_verifier_and_the_merge_slot() {
	let row = Row::of_build(CERTIFIED_RATE);
	let q = row.n_queries as usize;
	let unit = groups::default_unit(&row, false);
	let mut recorded = None;
	let (slot, distinct, log) = in_circuit(|| recorded = Some(record_merge_slot(row, unit)));
	assert!(serialized(&recorded.unwrap()) == read(&format!("{}/uslot.grp.cs", dir())), "the group circuit counted is the stored merge slot's");
	slot.assert_bounds("merge slot");
	assert_sampler_shape(&slot, q, true);
	assert_eq!(figures(&slot), NODE_SLOT);
	// 39 groups of 5: 195 places a tree, 3 repeated; five trees and the terminal vector.
	assert_eq!((unit, q.div_ceil(unit), slot.query_records, slot.vector_records), (5, 39, 5 * 195, 8));
	assert_eq!(log.permutations, slot.stream_lens.iter().map(|&n| n.max(32).div_ceil(136)).sum::<usize>());
	// The distinct queries (parameters 16.9) are those of the 192 queries: the native largest.
	assert_eq!((distinct.leaf, distinct.node), (NODE_NATIVE.5, NODE_NATIVE.6));
	let verifier = row.verifier_deferring_wiring(node_sizes(n_node_inout()));
	for name in ["unode0", "ug1", "ug2", "ug3"] {
		let inout = read_words(&format!("{}/{name}.inout", dir()));
		let proof = read(&format!("{}/{name}.proof", dir()));
		// The identifier carries the key the proof's own public words state for its kind.
		let at = if name == "unode0" { node::UNIFORM_K0 } else { node::UNIFORM_KM };
		let id = node_id(bundle::digest_of_words(&inout[at..at + 4]), row);
		let c = native(UNBOUND + prefix(&id), || verify_node(&verifier, &id, &inout, proof.clone()).unwrap());
		c.assert_bounds("node proof, native");
		assert_sampler_shape(&c, q, true);
		assert_eq!(figures(&c), NODE_NATIVE);
		assert_eq!((c.keys, c.streams, c.finals, c.n_b, c.n_j), (143, 143, 0, 0, 0));
		assert_eq!((c.stream_min, c.stream_max), (32, 800));
		assert_eq!(c.stream_lens, slot.stream_lens);
		assert_eq!((&c.oracles, &c.m_i, &c.prover_before), (&slot.oracles, &slot.m_i, &slot.prover_before));
		let formula = native_by_formula(&slot, q);
		assert_eq!(figures(&c), figures(&formula));
		// Under the other kind's key the proof is refused.
		let other = if name == "unode0" { node::UNIFORM_KM } else { node::UNIFORM_K0 };
		assert!(verify_node(&verifier, &node_id(bundle::digest_of_words(&inout[other..other + 4]), row), &inout, proof).is_err());
		if name == "unode0" {
			dump("node, native", &c);
			emit(&c.line("node", "native", stack(&c), CERTIFIED_RATE, q, 0, "counted-on-recorded-proof"));
			emit(&slot.line("node", "in-circuit", stack(&slot), CERTIFIED_RATE, q, unit, "counted-on-recorded-slot"));
			emit(&distinct.line("node", "in-circuit-distinct", stack(&slot), CERTIFIED_RATE, q, unit, "counted-on-recorded-slot"));
		}
	}
}

/// The inner batching transcript of a node's main circuit (protocol P-sh, `src/pbatch.rs`):
/// `1 + n_max + [mu]` verifier messages of one field element each, no Merkle gadget.
#[test]
#[cfg(feature = "cat1")]
#[ignore = "reads the recorded chain of target/u2 (T1_DIR)"]
fn the_inner_batching_transcript_of_both_node_mains() {
	use yugen_proof_b2::pbatch::{GroupShape, Schedule};
	let meta = read_words(&format!("{}/slot.meta", dir())).iter().map(|w| w.as_u64() as usize).collect::<Vec<_>>();
	let leaf = node::LeafLayout { n_inner_vars: meta[0], n_r_x: meta[1], n_point: [meta[2], meta[3], meta[4]] };
	let pad = read_words(&format!("{}/upad.bin", dir())).iter().map(|w| w.as_u64() as usize).collect::<Vec<_>>();
	let (n_wiring, k0, cap) = (pad[0], pad[1], pad[2]);
	let uniform = node::Uniform { leaf, n_wiring };
	let kinds = [("level0", node::SlotKind::Leaf(leaf), 4), ("merge", node::SlotKind::Uniform(uniform), 6)];
	for (name, kind, n_groups) in kinds {
		let shapes = kind.groups().iter().map(|g| GroupShape { n_vars: g.n_vars, n_sets: g.n_sets() }).collect::<Vec<_>>();
		let schedule = Schedule::of(&shapes);
		assert_eq!(shapes.len(), n_groups);
		let (c, _, log) = in_circuit(|| {
			if name == "level0" {
				drop(node::NodeMain::build_level0_uniform(0, k0, uniform));
			} else {
				drop(node::NodeMain::build(node::Statement::Merge, 0, cap, kind.clone()));
			}
		});
		assert_eq!(c.keys, schedule.verifier_messages());
		assert_eq!(c.keys, schedule.n_max + 2, "alpha, one a round, mu");
		assert!(c.stream_lens.iter().all(|&n| n == 32), "one field element a message");
		assert_eq!(log.permutations, c.keys);
		assert_eq!((c.leaf, c.node, c.q_iop, log.events.len()), (0, 0, 0, 0), "no commitment and no opening");
		assert_eq!(c.j_p, c.j_v);
		c.assert_bounds("inner batching transcript");
		println!("T1-DETAIL node main {name}: groups (variables, sets) {:?}, n_max {}, capacity {}", shapes.iter().map(|s| (s.n_vars, s.n_sets)).collect::<Vec<_>>(), schedule.n_max, if name == "level0" { k0 } else { cap });
		emit(&c.line(&format!("node-main-inner-{name}"), "in-circuit-host", 0, CERTIFIED_RATE, 0, 0, "counted-on-recorded-main"));
	}
}

/// Every other row the build has, recorded and counted, no proof replayed: both slots at the
/// category 1 rows of rates 1/2, 1/4 and 1/16 and at the candidate rows, each against the
/// calculator's `k_q` at its count. The native figures are by formula from the recording.
#[test]
#[ignore = "reads the recorded chain of target/u2 (T1_DIR) for the node's stated sizes"]
fn the_other_rows_recorded_not_replayed() {
	let rows = [1, 2, 4].map(|rate| (Row::of_build(rate), "ud")).into_iter().chain([3, 4].map(|rate| (candidate_row(rate), "candidate-m10"))).collect::<Vec<_>>();
	for (row, route) in rows {
		let (rate, q) = (row.log_inv_rate as usize, row.n_queries as usize);
		let calculator = calculator_kq(q, rate);
		for leaf in [true, false] {
			let unit = groups::default_unit(&row, leaf);
			let (c, distinct, _) = in_circuit(|| drop(if leaf { record_leaf_slot(row, unit) } else { record_merge_slot(row, unit) }));
			let native = native_by_formula(&c, q);
			let shape = format!("{}{}", if leaf { "leaf" } else { "node" }, if route == "ud" { "" } else { "-candidate-m10" });
			for (counts, verifier, provenance, unit) in [(&native, "native", "by-formula-not-run", 0), (&c, "in-circuit", "recorded-not-replayed", unit), (&distinct, "in-circuit-distinct", "recorded-not-replayed", unit)] {
				counts.assert_bounds(&shape);
				assert!(counts.k_q() <= calculator, "{shape} {verifier} at rate 1/{}: k_q {} above the calculator's {calculator}", 1 << rate, counts.k_q());
				if verifier != "in-circuit-distinct" || distinct != c {
					emit(&counts.line(&shape, verifier, stack(counts), rate, q, unit, provenance));
				}
			}
			assert_eq!(c.query_records, c.trees * unit * q.div_ceil(unit));
		}
	}
}
