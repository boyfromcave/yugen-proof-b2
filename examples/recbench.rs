//! Measurements of the circuits that verify proofs. Run under `bench/guard.sh`, or under
//! a memory-capped runner (`$HEAVY_SLOT`) when a run needs more than 6 GB.
//!
//!   recbench leaf <leaf log_inv_rate> [outer log_inv_rate]
//!       the circuit that verifies one zero-knowledge wallet leaf proof: rows, build time and
//!       memory, the real proof, every refusal; with an outer rate, the outer proof as well
//!   the other modes (`slot`, `slotmeta`, `stamped`, `sverify`, `node0`, `mslot`, `node1`, and
//!   the general mode `lslot` / `lnode` for levels 1 to 3) are described at their arms
//!
//! Every frontend pass is on by default. `ZKREC_PASSES` lists passes to switch off; switching
//! `fusion` or `cse` off is refused unless `RECBENCH_ALLOW_UNFUSED=1` (finding 9.1).

use std::time::Instant;
use rand::SeedableRng;

use binius_core::word::Word;
use binius_field::arch::OptimalPackedChallenge;
use binius_frontend::{Circuit, CircuitStat};
use binius_hash::StdHashSuite;
use binius_prover::Prover;
use binius_recursion::{Discharge, ZkRecursiveCircuit};
use binius_transcript::{ProverTranscript, VerifierTranscript};
use binius_verifier::config::StdChallenger;
use yugen_proof_b2::{
	bundle,
	prove::{WALLET_MODE0, ZkLeaf},
	// The leaf is the 0.4 mode-0 statement (D-2, parameters 28): 44 public words, 345-byte `pi`.
	statement04 as statement,
	witness04::{Public, Witness, fill},
};

#[global_allocator]
static ALLOC: yugen_proof_b2::memprof::Counting = yugen_proof_b2::memprof::Counting;

/// The outer proof of a node. With RECBENCH_ONCE=1 the consuming prover (VENDOR.md change 38):
/// working buffers, the constraint system and the shift keys are freed as their phases end.
/// RECBENCH_KEYS=slot: the shift keys of a stamped system from the keys of one slot (VENDOR.md
/// change 40). The slot's keys are built here once; a host builds them once per slot shape and
/// keeps them, so their time is reported apart and is not a node's.
fn stamped_keys(layout: &yugen_proof_b2::stamp::Layout, main_cs: &Cs, slot_cs: &Cs) -> Option<binius_prover::KeyCollection> {
	if std::env::var("RECBENCH_KEYS").as_deref() != Ok("slot") {
		return None;
	}
	let _arena = yugen_proof_b2::memprof::arena_all();
	let (t, c) = (Instant::now(), cpu());
	let slot_keys = binius_prover::KeyCollection::build_consuming(layout.slot_only(main_cs, slot_cs), binius_core::constraint_system::InoutSegment::Public);
	println!("KEYS of one slot, built once per slot shape: {:.2}s wall, {:.2} core-seconds, {} MB", t.elapsed().as_secs_f64(), cpu() - c, rss());
	let (t, c) = (Instant::now(), cpu());
	let keys = layout.stamped_keys(slot_keys, main_cs, slot_cs);
	println!("KEYS of main and the stamp of {} copies, per node: {:.2}s wall, {:.2} core-seconds, {} MB", layout.k, t.elapsed().as_secs_f64(), cpu() - c, rss());
	Some(keys)
}

fn prove_node(prover: Prover<OptimalPackedChallenge, StdHashSuite>, values: &binius_core::constraint_system::ValueVec, transcript: &mut ProverTranscript<StdChallenger>, stamped: Option<binius_prover::KeyCollection>) {
	if let Some(keys) = stamped {
		prover
			.prove_once_with(values, transcript, |cs, _| {
				drop(cs);
				keys
			})
			.unwrap();
	} else if std::env::var_os("RECBENCH_KEYS").is_some() {
		// RECBENCH_KEYS=build: a prover set up without keys builds them after the operand
		// columns, from the constraint system it then frees (VENDOR.md change 39).
		use binius_core::constraint_system::InoutSegment;
		use binius_prover::KeyCollection;
		prover
			.prove_once_with(values, transcript, |cs, _| {
				let cs = std::sync::Arc::try_unwrap(cs).ok().expect("the prover holds the only reference to the constraint system");
				let _arena = yugen_proof_b2::memprof::arena_all();
				KeyCollection::build_consuming(cs, InoutSegment::Public)
			})
			.unwrap();
	} else if std::env::var_os("RECBENCH_ONCE").is_some() {
		prover.prove_once(values, transcript).unwrap();
	} else {
		prover.prove(values, transcript).unwrap();
	}
}

/// A stored file's bytes: mapped with RECBENCH_DIRECT=1 (not part of the footprint), read otherwise.
fn file_bytes(path: &str) -> yugen_proof_b2::memprof::MappedFile {
	if std::env::var_os("RECBENCH_DIRECT").is_some() {
		yugen_proof_b2::memprof::MappedFile::open(path).unwrap()
	} else {
		yugen_proof_b2::memprof::MappedFile::read(path).unwrap()
	}
}

fn ps(field: &str) -> String {
	std::process::Command::new("ps")
		.args(["-o", &format!("{field}="), "-p", &std::process::id().to_string()])
		.output()
		.ok()
		.map(|out| String::from_utf8_lossy(&out.stdout).trim().to_string())
		.unwrap_or_default()
}

fn rss() -> u64 {
	ps("rss").parse::<u64>().unwrap_or(0) / 1024
}

/// Processor seconds of this process so far (user and system), from `ps`.
fn cpu() -> f64 {
	let text = ps("cputime");
	let mut seconds = 0.0;
	for part in text.split(':') {
		seconds = seconds * 60.0 + part.parse::<f64>().unwrap_or(0.0);
	}
	seconds
}

fn stat(name: &str, c: &Circuit) -> usize {
	let s = CircuitStat::collect(c);
	let rows = s.n_and_constraints + s.n_bmul_constraints + s.n_zero_constraints;
	println!(
		"STAT {name}: gates {} AND {} IMUL {} BMUL {} ZERO {} rows(AND+BMUL+ZERO) {} words: const {} inout {} witness {} internal {}",
		s.n_gates, s.n_and_constraints, s.n_imul_constraints, s.n_bmul_constraints, s.n_zero_constraints, rows,
		s.n_const, s.n_inout, s.n_witness, s.n_internal
	);
	{
		// Operand terms by operation: what a reader of the wiring shape reads.
		let cs = c.constraint_system();
		let and = cs.and_constraints.iter().map(|c| c.0.iter().map(|operand| operand.len()).sum::<usize>()).sum::<usize>();
		let bmul = cs.bmul_constraints.iter().map(|c| c.0.iter().map(|operand| operand.len()).sum::<usize>()).sum::<usize>();
		let zero = cs.zero_constraints.iter().map(|c| c.0.iter().map(|operand| operand.len()).sum::<usize>()).sum::<usize>();
		println!("STAT {name}: operand terms AND {and} BMUL {bmul} ZERO {zero}: {}", and + bmul + zero);
	}
	rows
}

fn vector(name: &str) -> (Public, Witness) {
	let path = format!("{}/vectors/0.4.5/statement.json", env!("CARGO_MANIFEST_DIR"));
	let v: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
	let v = v["vectors"].as_array().unwrap().iter().find(|v| v["name"] == name).unwrap().clone();
	(Public::from_json(&v["public"]).unwrap(), Witness::from_json(&v["witness"]).unwrap())
}

fn words(p: &Public) -> Vec<Word> {
	p.words().into_iter().map(Word::from_u64).collect()
}

/// Proves and verifies `circuit` transparently at `rate`, with the refusals of a changed
/// public word and a changed proof byte.
fn outer(label: &str, cs: binius_core::constraint_system::ConstraintSystem, witness: &binius_core::constraint_system::ValueVec, rate: usize, message: &[u8]) -> Vec<u8> {
	let (t, c) = (Instant::now(), cpu());
	let verifier = yugen_proof_b2::params::Row::of_build(rate).verifier(cs);
	let prover = Prover::<OptimalPackedChallenge, StdHashSuite>::setup(verifier.clone()).unwrap();
	println!("OUTER {label} setup {:.2}s wall {:.2}s cpu, {} MB", t.elapsed().as_secs_f64(), cpu() - c, rss());
	let (t, c) = (Instant::now(), cpu());
	let mut transcript = ProverTranscript::new(StdChallenger::default());
	transcript.bind_statement(yugen_proof_b2::prove::fresh_salt(), message);
	prover.prove(witness, &mut transcript).unwrap();
	let proof = transcript.finalize();
	println!(
		"OUTER {label} rate 1/{}: prove {:.2}s wall, {:.2} core-seconds, proof {} bytes, {} MB resident after",
		1 << rate, t.elapsed().as_secs_f64(), cpu() - c, proof.len(), rss()
	);
	let mut times = Vec::new();
	for _ in 0..3 {
		let t = Instant::now();
		let mut transcript = VerifierTranscript::new(StdChallenger::default(), proof.clone());
		transcript.bind_statement(message).expect("a proof opens with its proof salt");
		verifier.verify(witness.inout(), &mut transcript).unwrap();
		transcript.finalize().unwrap();
		times.push(t.elapsed().as_secs_f64() * 1e3);
	}
	println!("OUTER {label} verify {:.1} ms (best of {:?}), {} public words", times.iter().cloned().fold(f64::MAX, f64::min), times, witness.inout().len());
	let mut bad_public = witness.inout().to_vec();
	bad_public[0] = Word(bad_public[0].0 ^ 1);
	let mut transcript = VerifierTranscript::new(StdChallenger::default(), proof.clone());
	transcript.bind_statement(message).expect("a proof opens with its proof salt");
	assert!(verifier.verify(&bad_public, &mut transcript).is_err(), "a changed public word must be refused");
	let mut transcript = VerifierTranscript::new(StdChallenger::default(), proof.clone());
	transcript.bind_statement(b"another identifier").expect("a proof opens with its proof salt");
	assert!(verifier.verify(witness.inout(), &mut transcript).is_err(), "another identifier must be refused");
	let mut bad_proof = proof.clone();
	let at = bad_proof.len() / 2;
	bad_proof[at] ^= 1;
	let mut transcript = VerifierTranscript::new(StdChallenger::default(), bad_proof);
	transcript.bind_statement(message).expect("a proof opens with its proof salt");
	assert!(
		verifier.verify(witness.inout(), &mut transcript).and_then(|()| Ok(transcript.finalize()?)).is_err(),
		"a changed proof byte must be refused"
	);
	println!("OUTER {label} refusals: changed public word, another identifier, changed proof byte");
	proof
}

/// The statement identifier of a node circuit: its name, constraint system and rate.
fn node_id(name: &'static str, circuit: &Circuit, rate: usize) -> Vec<u8> {
	yugen_proof_b2::prove::StatementId::new(name, circuit.constraint_system(), rate, false).bytes()
}


type Cs = binius_core::constraint_system::ConstraintSystem;

fn read_words(path: &str) -> Vec<Word> {
	std::fs::read(path).unwrap().chunks(8).map(|c| Word::from_u64(u64::from_le_bytes(c.try_into().unwrap()))).collect()
}

fn write_words(path: &str, words: impl Iterator<Item = Word>) {
	std::fs::write(path, words.flat_map(|w| w.as_u64().to_le_bytes()).collect::<Vec<u8>>()).unwrap();
}

/// RECBENCH_GROUPED=1: the slots of <dir> are slots with query groups (`recbench qleaf`,
/// `recbench qslot`), so a node's block opens with the slot's private words and a reader of the
/// node's wiring shape reads one group, one residue and main (parameters section 15.4).
fn grouped_chain() -> bool {
	std::env::var_os("RECBENCH_GROUPED").is_some()
}
fn node_layout(main_cs: &Cs, slot_cs: &Cs, k: usize, links: &[yugen_proof_b2::stamp::Link]) -> yugen_proof_b2::stamp::Layout {
	yugen_proof_b2::stamp::Layout::with_shared(main_cs, slot_cs, k, links, &[], grouped_chain())
}
fn node_key(slot_digest: &[u8; 32], main_cs: &Cs, links: &[yugen_proof_b2::stamp::Link], k: usize) -> [u8; 32] {
	yugen_proof_b2::stamp::key_digest_of(slot_digest, main_cs, links, k, grouped_chain())
}

/// The stem of the files of the slot of level `l` (`<stem>.cs`; with query groups also
/// `<stem>.res.cs`, `<stem>.grp.cs`, `<stem>.lay`).
fn slot_stem(dir: &str, l: usize) -> String {
	if l == 0 { format!("{dir}/slot") } else { format!("{dir}/gslot{l}") }
}

/// Writes the parts of a slot with query groups beside its system: the residue's and the
/// group's constraint systems and the layout's words (`groups::Parts`).
fn write_grouped(stem: &str, residue: &Cs, group: &Cs, grouped: &yugen_proof_b2::groups::GroupedSlot) {
	use binius_utils::SerializeBytes;
	for (name, cs) in [("cs", &grouped.cs), ("res.cs", residue), ("grp.cs", group)] {
		let mut bytes = Vec::new();
		cs.serialize(&mut bytes).unwrap();
		std::fs::write(format!("{stem}.{name}"), &bytes).unwrap();
	}
	let words = yugen_proof_b2::groups::Parts::layout_words(grouped.groups.n_groups(), &grouped.links, &grouped.shared);
	std::fs::write(format!("{stem}.lay"), words.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>()).unwrap();
	println!("SLOT with query groups written: {stem}.cs, .res.cs, .grp.cs, .lay");
}

fn read_grouped(stem: &str) -> yugen_proof_b2::groups::Parts {
	let words = read_words(&format!("{stem}.lay")).iter().map(|w| w.as_u64()).collect::<Vec<_>>();
	yugen_proof_b2::groups::Parts::from_layout_words(load_cs(&format!("{stem}.res.cs")).0, load_cs(&format!("{stem}.grp.cs")).0, &words)
}

/// The wiring shape of a level's node as a reader reads it: with query groups one group, one
/// residue and main (`outer.pieces(main, grouped.pieces(residue))`); the plain slot's terms
/// once and main otherwise.
fn level_shape(dir: &str, l: usize, level: &Level) -> yugen_proof_b2::phased::Shape {
	if grouped_chain() {
		let parts = read_grouped(&slot_stem(dir, l));
		level.layout.shape_of(&level.main_cs, &level.slot_cs, level.layout.pieces(&level.main_cs, parts.pieces()))
	} else {
		level.layout.shape(&level.main_cs, &level.slot_cs)
	}
}

fn load_cs(path: &str) -> (Cs, [u8; 32]) {
	use binius_utils::DeserializeBytes;
	use digest::Digest;
	let bytes = file_bytes(path);
	let digest: [u8; 32] = <<StdHashSuite as binius_hash::HashSuite>::LeafHash as Digest>::digest(&bytes[..]).into();
	(Cs::deserialize(&mut &bytes[..]).unwrap(), digest)
}

fn leaf_layout(dir: &str) -> yugen_proof_b2::node::LeafLayout {
	let meta = read_words(&format!("{dir}/slot.meta")).iter().map(|w| w.as_u64() as usize).collect::<Vec<_>>();
	yugen_proof_b2::node::LeafLayout { n_inner_vars: meta[0], n_r_x: meta[1], n_point: [meta[2], meta[3], meta[4]] }
}

fn leaf_families(leaf: &yugen_proof_b2::node::LeafLayout) -> Vec<yugen_proof_b2::batch::Family> {
	use binius_spartan_frontend::constraint_system::WitnessSegment;
	use yugen_proof_b2::batch::Family;
	let (verifier, _) = leaf_key(std::env::var("RECBENCH_LEAF_RATE").ok().map_or(3, |r| r.parse().unwrap()));
	let cs = verifier.outer_iop_verifier().constraint_system();
	let mut families = vec![Family::of_wiring(verifier.inner_iop_verifier().wiring())];
	for (s, segment) in [WitnessSegment::Public, WitnessSegment::Precommit, WitnessSegment::Private].into_iter().enumerate() {
		families.push(Family::of_wrapper_segment(cs.mul_constraints(), segment, leaf.n_point[s], leaf.n_r_x));
	}
	families
}

/// The level-0 node circuit of capacity k over <dir>/slot.cs: its main constraint system, the
/// layout, the whole system and the statement identifier of its proofs at `rate`.
fn level0(dir: &str, k: usize, rate: usize) -> (Cs, yugen_proof_b2::stamp::Layout, Cs, Vec<u8>, Cs) {
	use yugen_proof_b2::{node, stamp};
	let (slot_cs, slot_digest) = load_cs(&format!("{dir}/slot.cs"));
	let main = node::NodeMain::build(node::Statement::SubBundle, 0, k, node::SlotKind::Leaf(leaf_layout(dir)));
	let main_cs = main.recorded.circuit.constraint_system().clone();
	let layout = node_layout(&main_cs, &slot_cs, k, &main.links());
	let whole = layout.system(&main_cs, &slot_cs, true);
	let key = node_key(&slot_digest, &main_cs, &main.links(), k);
	let id = yugen_proof_b2::prove::StatementId::from_digest("bundle/level0/mode0", key, rate).bytes();
	(main_cs, layout, whole, id, slot_cs)
}

/// One level of a chain of node circuits (the general mode, `lslot` and `lnode`).
struct Level {
	main: yugen_proof_b2::node::NodeMain,
	main_cs: Cs,
	slot_cs: Cs,
	layout: yugen_proof_b2::stamp::Layout,
	id: Vec<u8>,
	kind: yugen_proof_b2::node::SlotKind,
	/// The cells of the node this level proves: a sub-bundle of `caps[0]` leaves, or a merge of
	/// `caps[l]` copies of the level below.
	cells: yugen_proof_b2::node::Cells,
}

const LEVEL_NAMES: [&str; 4] = ["bundle/level0/mode0", "bundle/level1/mode0", "bundle/level2/mode0", "bundle/level3/mode0"];

/// Files of the general mode: the slot of level `l` (level 0: the leaf slot of `recbench slot`)
/// and the proof of the level-`l` node (level 0: `node0-<k>` of `recbench node0`).
fn slot_path(dir: &str, l: usize) -> String {
	if l == 0 { format!("{dir}/slot.cs") } else { format!("{dir}/gslot{l}.cs") }
}
fn node_path(dir: &str, l: usize, caps: &[usize]) -> String {
	if l == 0 { format!("{dir}/node0-{}", caps[0]) } else { format!("{dir}/g{l}") }
}

/// Level `l` of the chain `caps` (`caps[0]` leaves a sub-bundle, `caps[j]` children a level-`j`
/// merge), given the kind, the wiring family's variables and the cells of the level below.
fn chain_level(dir: &str, rate: usize, caps: &[usize], l: usize, lower: Option<&(yugen_proof_b2::node::SlotKind, usize, yugen_proof_b2::node::Cells)>) -> Level {
	use yugen_proof_b2::{node, stamp};
	let (slot_cs, slot_digest) = load_cs(&slot_path(dir, l));
	let (kind, statement, cells) = match lower {
		None => {
			let k = caps[0];
			let n_files = (0..4).take_while(|i| std::path::Path::new(&format!("{dir}/slot-{i}.wit")).exists()).count();
			let lpis = (0..k).map(|i| bundle::native::leaf_pi(&node::pi_of_words(&read_words(&format!("{dir}/slot-{}.wit", i % n_files))[1..1 + bundle::N_PUBLIC_WORDS]))).collect::<Vec<_>>();
			let cells = node::Cells { depth: 0, count: k as u16, content: bundle::native::hvar(bundle::id::BUNDLE_LIST, &lpis.concat()), attr: bundle::native::unclaimed_attr(), proofs: 1 + k as u32 };
			(node::SlotKind::Leaf(leaf_layout(dir)), node::Statement::SubBundle, cells)
		}
		Some((lower_kind, n_vars, child)) => {
			let kind = node::SlotKind::Node { carried: lower_kind.groups(), own: node::GroupSpec { kind: node::GroupKind::Wiring, n_vars: *n_vars } };
			let children = vec![child.digest(0); caps[l]];
			let proofs = 1 + caps[l] as u32 * child.proofs;
			let cells = node::Cells { depth: l as u8, count: caps[l] as u16, content: bundle::native::hvar(bundle::id::BUNDLE_KIDS, &children.concat()), attr: bundle::native::unclaimed_attr(), proofs };
			assert_eq!(cells.digest(0), bundle::native::merge_digest(l as u8, 0, &children, proofs));
			(kind, node::Statement::Merge, cells)
		}
	};
	assert_eq!(slot_cs.n_inout, kind.n_inout(), "the slot of level {l} has the kind's public words");
	let main = node::NodeMain::build(statement, 0, caps[l], kind.clone());
	let main_cs = main.recorded.circuit.constraint_system().clone();
	let layout = node_layout(&main_cs, &slot_cs, caps[l], &main.links());
	let key = node_key(&slot_digest, &main_cs, &main.links(), caps[l]);
	let id = yugen_proof_b2::prove::StatementId::from_digest(LEVEL_NAMES[l], key, rate).bytes();
	Level { main, main_cs, slot_cs, layout, id, kind, cells }
}

/// Variables of the wiring family of level `j` of a chain, kept in `<dir>/nvars-<j>` once a run
/// has built the family (it holds every term of the level's slot: 1.5 GB at category 1).
fn wiring_n_vars(dir: &str, j: usize, level: &Level) -> usize {
	let path = format!("{dir}/nvars-{j}");
	if let Ok(text) = std::fs::read_to_string(&path) {
		return text.trim().parse().unwrap();
	}
	// The family's variables without its terms: segment, low address, the words and the rows
	// of the whole system (main alone has the whole's counts).
	let main_only = level.layout.system(&level.main_cs, &level.slot_cs, false);
	let n_vars = 1 + yugen_proof_b2::wiring::LOG_TERM_BITS
		+ main_only.log_segment_words(binius_core::constraint_system::InoutSegment::Public)
		+ binius_verifier::reduction::log_constraint_point(&main_only);
	std::fs::write(&path, n_vars.to_string()).unwrap();
	n_vars
}

/// The verifying key of the mode-0 wallet leaf: the zero-knowledge verifier (the pin's wrapper
/// layout) and the statement identifier's bytes.
fn leaf_key(rate: usize) -> (binius_verifier::zk_config::ZKVerifier<StdHashSuite>, Vec<u8>) {
	let st = statement::build(None);
	let cs = st.circuit.constraint_system();
	let verifier = yugen_proof_b2::params::Row::of_build(rate).zk_verifier(cs.clone(), true);
	let mut id = yugen_proof_b2::prove::StatementId::new(WALLET_MODE0, cs, rate, true);
	id.wrapper_derives_public = true;
	(verifier, id.bytes())
}

/// The wiring evaluation of a node's whole system: the nested shape of a chain with query
/// groups, or the plain slot's table and main.
struct Evaluator {
	nested: Option<yugen_proof_b2::phased::Shape>,
	plain: Option<yugen_proof_b2::stamp::StampedWiring>,
}

impl Evaluator {
	fn call(&self, vals: &[binius_verifier::config::B128]) -> binius_verifier::config::B128 {
		match (&self.nested, &self.plain) {
			(Some(shape), _) => shape.evaluate(vals),
			(None, Some(table)) => table.call(vals),
			(None, None) => unreachable!(),
		}
	}
}

// ---------------------------------------------------------------------------------------------
// The one merge shape (parameters section 17): `uplan`, `unode0`, `uwit`, `unode`, `ufinal`.
// Files of <dir>: the leaf slot and its witnesses as `qleaf` writes them; `uslot.cs` with its
// parts (the merge slot); `upad.bin` (the variables of a wiring shape, the two capacities, the
// stated sizes and the constant table); `unode0.{proof,inout}`, `uslot-<l>.wit` (the merge
// slot's witness on the level `l - 1` proof), `ug<l>.{proof,inout}`.
// ---------------------------------------------------------------------------------------------

// The merge slot's circuit and the root's native checks are library code (`src/uroot.rs`,
// review G-1); `UNODE_NAME`, `u_id`, `USlot` and `u_record` are their names here.
use yugen_proof_b2::uroot::{NODE_NAME as UNODE_NAME, USlot, statement_id as u_id};

/// The two main circuits of a chain. A directory holding the file `sequential` is a chain whose
/// nodes use the sequential batching step (the form before parallel rounds; `uplan` with
/// RECBENCH_SEQUENTIAL=1 writes the file): kept for the counts before and after (PB-T7) and
/// for the cross-refusal test (PB-T5, `ucross`).
fn u_mains(dir: &str, k0: usize, cap: usize, uniform: yugen_proof_b2::node::Uniform) -> (yugen_proof_b2::node::NodeMain, yugen_proof_b2::node::NodeMain) {
	use yugen_proof_b2::node::{NodeMain, SlotKind, Statement};
	if std::path::Path::new(&format!("{dir}/sequential")).exists() {
		(
			NodeMain::build_sequential(Statement::SubBundle, 0, k0, SlotKind::Leaf(uniform.leaf), Some(uniform)),
			NodeMain::build_sequential(Statement::Merge, 0, cap, SlotKind::Uniform(uniform), None),
		)
	} else {
		(NodeMain::build_level0_uniform(0, k0, uniform), NodeMain::build(Statement::Merge, 0, cap, SlotKind::Uniform(uniform)))
	}
}

fn u_record(verifier: &binius_verifier::Verifier<StdHashSuite>, rate: usize) -> USlot {
	let row = yugen_proof_b2::params::Row::of_build(rate);
	let unit = std::env::var("RECBENCH_UNIT").ok().map_or(yugen_proof_b2::groups::default_unit(&row, false), |u| u.parse().unwrap());
	yugen_proof_b2::uroot::record(verifier, rate, unit)
}

/// What every step of the one merge shape reads: the plan's file, both main circuits, the
/// leaf slot's system, both layouts and the level-0 key.
struct UCtx {
	uniform: yugen_proof_b2::node::Uniform,
	pad: yugen_proof_b2::stamp::Pad,
	k0: usize,
	cap: usize,
	main0: yugen_proof_b2::node::NodeMain,
	main0_cs: Cs,
	slot0_cs: Cs,
	layout0: yugen_proof_b2::stamp::Layout,
	key0: [u8; 32],
	main_m: yugen_proof_b2::node::NodeMain,
	main_m_cs: Cs,
}

fn u_ctx(dir: &str) -> UCtx {
	use yugen_proof_b2::{node, stamp};
	let words = read_words(&format!("{dir}/upad.bin")).iter().map(|w| w.as_u64()).collect::<Vec<_>>();
	let (n_wiring, k0, cap) = (words[0] as usize, words[1] as usize, words[2] as usize);
	let pad = stamp::Pad::from_words(&words[3..]);
	let uniform = node::Uniform { leaf: leaf_layout(dir), n_wiring };
	let (slot0_cs, slot0_digest) = load_cs(&format!("{dir}/slot.cs"));
	let (mut main0, mut main_m) = u_mains(dir, k0, cap, uniform);
	let main0_cs = main0.recorded.circuit.constraint_system().clone();
	let layout0 = stamp::Layout::with_pad(&main0_cs, &slot0_cs, k0, &main0.links(), &[], true, Some(&pad));
	let key0 = stamp::key_digest_padded(&slot0_digest, &main0_cs, &main0.links(), k0, true, &pad);
	main0.level0_key = key0;
	main_m.level0_key = key0;
	let main_m_cs = main_m.recorded.circuit.constraint_system().clone();
	UCtx { uniform, pad, k0, cap, main0, main0_cs, slot0_cs, layout0, key0, main_m, main_m_cs }
}

impl UCtx {
	/// The merge slot's system, the merge layout and the merge key (which the merge main then holds).
	fn merge(&mut self, dir: &str) -> (Cs, yugen_proof_b2::stamp::Layout, [u8; 32]) {
		use yugen_proof_b2::stamp;
		let (slot_cs, slot_digest) = load_cs(&format!("{dir}/uslot.cs"));
		let layout = stamp::Layout::with_pad(&self.main_m_cs, &slot_cs, self.cap, &self.main_m.links(), &[], true, Some(&self.pad));
		let key = stamp::key_digest_padded(&slot_digest, &self.main_m_cs, &self.main_m.links(), self.cap, true, &self.pad);
		self.main_m.merge_key = key;
		(slot_cs, layout, key)
	}

	/// The cells of the level-`l` node of the chain: a sub-bundle of `k0` leaves, merges of `cap` children.
	fn cells(&self, dir: &str, l: usize) -> yugen_proof_b2::node::Cells {
		use yugen_proof_b2::node;
		let k = self.k0;
		let n_files = (0..4).take_while(|i| std::path::Path::new(&format!("{dir}/slot-{i}.wit")).exists()).count();
		let lpis = (0..k).map(|i| bundle::native::leaf_pi(&node::pi_of_words(&read_words(&format!("{dir}/slot-{}.wit", i % n_files))[1..1 + bundle::N_PUBLIC_WORDS]))).collect::<Vec<_>>();
		let mut cells = node::Cells { depth: 0, count: k as u16, content: bundle::native::hvar(bundle::id::BUNDLE_LIST, &lpis.concat()), attr: bundle::native::unclaimed_attr(), proofs: 1 + k as u32 };
		for depth in 1..=l {
			let children = vec![cells.digest(0); self.cap];
			let proofs = 1 + self.cap as u32 * cells.proofs;
			cells = node::Cells { depth: depth as u8, count: self.cap as u16, content: bundle::native::hvar(bundle::id::BUNDLE_KIDS, &children.concat()), attr: bundle::native::unclaimed_attr(), proofs };
		}
		cells
	}

	/// The wiring shape of the level-0 system as a reader reads it (one leaf group, the leaf residue, main).
	fn shape0(&self, dir: &str) -> yugen_proof_b2::phased::Shape {
		let parts = read_grouped(&format!("{dir}/slot"));
		self.layout0.shape_of(&self.main0_cs, &self.slot0_cs, self.layout0.pieces(&self.main0_cs, parts.pieces()))
	}

	/// A system of the stated sizes and constants: what a verifier that defers the wiring reads.
	fn sizes(&self) -> Cs {
		self.layout0.system(&self.main0_cs, &self.slot0_cs, false)
	}
}

/// What a verifier with the wiring deferred reads of a system: its row variables by
/// operation, private words, public words and constants.
fn u_verifier_inputs(cs: &Cs) -> ([usize; 4], usize, usize, Vec<u64>) {
	let log = |n: usize| if n == 0 { 0 } else { n.next_power_of_two().trailing_zeros() as usize };
	([log(cs.zero_constraints.len()), log(cs.and_constraints.len()), log(cs.imul_constraints.len()), log(cs.bmul_constraints.len())], cs.n_private, cs.n_inout, cs.constants.iter().map(|w| w.as_u64()).collect())
}

/// Proves a node of the one merge shape and writes `<out>.proof` and `<out>.inout`.
fn u_prove(label: &str, layout: &yugen_proof_b2::stamp::Layout, main_cs: &Cs, slot_cs: &Cs, whole: Cs, values: &binius_core::constraint_system::ValueVec, rate: usize, id: &[u8], out: &str) {
	let node_keys = stamped_keys(layout, main_cs, slot_cs);
	let (t, c) = (Instant::now(), cpu());
	let verifier = yugen_proof_b2::params::Row::of_build(rate).verifier_deferring_wiring(whole);
	let prover = if std::env::var_os("RECBENCH_KEYS").is_some() {
		Prover::<OptimalPackedChallenge, StdHashSuite>::setup_without_keys(verifier).unwrap()
	} else {
		Prover::<OptimalPackedChallenge, StdHashSuite>::setup(verifier).unwrap()
	};
	println!("OUTER {label} setup {:.2}s wall {:.2}s cpu, {} MB", t.elapsed().as_secs_f64(), cpu() - c, rss());
	let (t, c) = (Instant::now(), cpu());
	let mut transcript = ProverTranscript::new(StdChallenger::default());
	transcript.bind_statement(yugen_proof_b2::prove::fresh_salt(), id);
	prove_node(prover, values, &mut transcript, node_keys);
	let proof = transcript.finalize();
	let inout = values.inout();
	println!(
		"OUTER {label} rate 1/{}: prove {:.2}s wall, {:.2} core-seconds, proof {} bytes, {} public words ({} bytes); {} MB resident after",
		1 << rate, t.elapsed().as_secs_f64(), cpu() - c, proof.len(), inout.len(), 8 * inout.len(), rss()
	);
	std::fs::write(format!("{out}.proof"), &proof).unwrap();
	write_words(&format!("{out}.inout"), inout.iter().copied());
	println!("WROTE {out}.proof and .inout");
}

// ---------------------------------------------------------------------------------------------
// The virtual binary tree on the one shape with the 24-word head (parameters sections 21 to 24):
// `vplan`, `vstep`, `vfinal`. Four node circuits, each its own key: internal-0 (leaf slots, KI0),
// top-0 (slots of kind 3, K0), internal (slots of kinds 0 and 1, KI), top (slots of kind 2, KM).
// Files of <dir>: the leaf slot and its witnesses as `qleaf` writes them; `vpad.bin` (wiring
// variables and the pad); `vslot-{t0,i,t}.*` (the three uniform slots: Accept::Internal0,
// Published, Internal); per node `v-<name>.{proof,inout}`.
// ---------------------------------------------------------------------------------------------

/// The four kinds of the virtual tree, in the order of their wiring places (`f`).
const V_KINDS: [&str; 4] = ["t0", "t", "i", "i0"];

struct VCtx {
	uniform: yugen_proof_b2::node::Uniform,
	/// Per kind `f` (0 top-0, 1 top, 2 internal, 3 internal-0): main, its system, its slot's
	/// system, the slot's stem, the layout, the key.
	mains: Vec<yugen_proof_b2::node::NodeMain>,
	main_cs: Vec<Cs>,
	slot_cs: Vec<Cs>,
	stems: Vec<String>,
	layouts: Vec<yugen_proof_b2::stamp::Layout>,
	keys: Vec<[u8; 32]>,
}

fn v_mains(uniform: yugen_proof_b2::node::Uniform) -> Vec<yugen_proof_b2::node::NodeMain> {
	use yugen_proof_b2::node::{NodeMain, SlotKind, Statement};
	vec![
		NodeMain::build(Statement::Top0, 0, 2, SlotKind::Uniform(uniform)),
		NodeMain::build(Statement::Top, 0, 2, SlotKind::Uniform(uniform)),
		NodeMain::build(Statement::Internal, 0, 2, SlotKind::Uniform(uniform)),
		NodeMain::build_internal0(0, uniform),
	]
}

fn v_stem(dir: &str, f: usize) -> String {
	if f == 3 { format!("{dir}/slot") } else { format!("{dir}/vslot-{}", V_KINDS[f]) }
}

/// A virtual-tree step's base name and merge level: `iL3` is `("iL", 3)`; `t`, `iL`, `iR` are level 1.
fn v_level(step: &str) -> (&str, usize) {
	for base in ["iL", "iR", "t"] {
		if let Some(l) = step.strip_prefix(base).and_then(|d| d.parse::<usize>().ok()).filter(|&l| l >= 2) {
			return (base, l);
		}
	}
	(step, if step.ends_with('0') || step.starts_with("i0") { 0 } else { 1 })
}

/// The file name of a step at a merge level.
fn v_name(base: &str, level: usize) -> String {
	if level == 1 { base.to_string() } else { format!("{base}{level}") }
}

fn v_ctx(dir: &str) -> VCtx {
	use yugen_proof_b2::{node, stamp};
	let words = read_words(&format!("{dir}/vpad.bin")).iter().map(|w| w.as_u64()).collect::<Vec<_>>();
	let n_wiring = words[0] as usize;
	let pad = stamp::Pad::from_words(&words[1..]);
	let uniform = node::Uniform { leaf: leaf_layout(dir), n_wiring };
	let mut mains = v_mains(uniform);
	let main_cs = mains.iter().map(|m| m.recorded.circuit.constraint_system().clone()).collect::<Vec<_>>();
	let stems = (0..4).map(|f| v_stem(dir, f)).collect::<Vec<_>>();
	let loaded = stems.iter().map(|s| load_cs(&format!("{s}.cs"))).collect::<Vec<_>>();
	let layouts = (0..4).map(|f| stamp::Layout::with_pad(&main_cs[f], &loaded[f].0, 2, &mains[f].links(), &[], true, Some(&pad))).collect::<Vec<_>>();
	let keys = (0..4).map(|f| stamp::key_digest_padded(&loaded[f].1, &main_cs[f], &mains[f].links(), 2, true, &pad)).collect::<Vec<_>>();
	for m in &mut mains {
		(m.level0_key, m.merge_key, m.internal_key, m.internal0_key) = (keys[0], keys[1], keys[2], keys[3]);
	}
	let slot_cs = loaded.into_iter().map(|(cs, _)| cs).collect();
	VCtx { uniform, mains, main_cs, slot_cs, stems, layouts, keys }
}

impl VCtx {
	fn shape(&self, f: usize) -> yugen_proof_b2::phased::Shape {
		let parts = read_grouped(&self.stems[f]);
		self.layouts[f].shape_of(&self.main_cs[f], &self.slot_cs[f], self.layouts[f].pieces(&self.main_cs[f], parts.pieces()))
	}

	fn sizes(&self) -> Cs {
		self.layouts[3].system(&self.main_cs[3], &self.slot_cs[3], false)
	}

	/// The leaf `pi` digests of leaves `0..n` (one witness file a leaf: PC-2 refuses repeats).
	fn lpis(&self, dir: &str, n: usize) -> Vec<[u8; 32]> {
		(0..n).map(|i| bundle::native::leaf_pi(&yugen_proof_b2::node::pi_of_words(&read_words(&format!("{dir}/slot-{i}.wit"))[1..1 + bundle::N_PUBLIC_WORDS]))).collect()
	}

	/// The published sub-bundle of `n` leaves.
	fn sub_bundle(&self, dir: &str, n: usize) -> yugen_proof_b2::node::Cells {
		let lpis = self.lpis(dir, n);
		yugen_proof_b2::node::Cells { depth: 0, count: n as u16, content: bundle::native::hvar(bundle::id::BUNDLE_LIST, &lpis.concat()), attr: bundle::native::node_attr(&v_recs(n)), proofs: 1 + n as u32 }
	}

	/// Level `l` of merges: the sub-bundle at 0, at `l` the published merge of `k` copies of level `l - 1`.
	fn merge_at(&self, dir: &str, n: usize, k: usize, level: usize) -> yugen_proof_b2::node::Cells {
		let mut cells = self.sub_bundle(dir, n);
		for l in 1..=level {
			let digests = vec![cells.digest(0); k];
			cells = yugen_proof_b2::node::Cells { depth: l as u8, count: k as u16, content: bundle::native::hvar(bundle::id::BUNDLE_KIDS, &digests.concat()), attr: bundle::native::node_attr(&v_recs(k)), proofs: 1 + k as u32 * cells.proofs };
		}
		cells
	}

	/// The published merge of `k` copies of that sub-bundle.
	fn merge(&self, dir: &str, n: usize, k: usize) -> yugen_proof_b2::node::Cells {
		let child = self.sub_bundle(dir, n);
		let digests = vec![child.digest(0); k];
		yugen_proof_b2::node::Cells { depth: 1, count: k as u16, content: bundle::native::hvar(bundle::id::BUNDLE_KIDS, &digests.concat()), attr: bundle::native::node_attr(&v_recs(k)), proofs: 1 + k as u32 * child.proofs }
	}
}

/// The four record cells (slot order A, I1, I2, T; specification 0.5.1, BC-6) of every node of
/// the `vstep` tree over `inputs` leaves or children: unclaimed (zeros) by default; with
/// `RECBENCH_RECS` set, every proof is claimed by its own TX_PQPKH script (no I2 cell for 1 or 2
/// inputs). Every step of one chain must run with the same setting.
fn v_recs(inputs: usize) -> [[u8; 32]; 4] {
	if std::env::var_os("RECBENCH_RECS").is_none() {
		return [[0u8; 32]; 4];
	}
	let cell = |tag: u8| {
		let mut script = vec![0x20];
		script.extend([tag; 32]);
		script.extend([0x51, 0xc2]);
		bundle::native::rec_cell(&script)
	};
	[cell(0xa1), cell(0xb1), if inputs > 2 { cell(0xb2) } else { [0u8; 32] }, cell(0xc1)]
}

fn main() {
	// RECBENCH_DIRECT=1: large blocks are mapped and unmapped directly and stored constraint
	// systems are mapped; RECBENCH_MEM=1: the memory anatomy by phase (`memprof`), printed at the end.
	if std::env::var_os("RECBENCH_DIRECT").is_some() {
		yugen_proof_b2::memprof::direct_large();
	}
	let mem = std::env::var_os("RECBENCH_MEM").is_some().then(yugen_proof_b2::memprof::install);
	run();
	if let Some(m) = mem {
		m.report();
	}
	let (now, life) = yugen_proof_b2::memprof::footprint();
	println!("FOOTPRINT at exit {:.2} GiB, largest of the process {:.2} GiB", now as f64 / (1u64 << 30) as f64, life as f64 / (1u64 << 30) as f64);
}

fn run() {
	let a: Vec<String> = std::env::args().collect();
	// The fused circuit is the circuit that is proven (docs/parameters.md finding 9.1): every pass
	// stays on unless the caller names passes to switch off AND says the run is a deliberate
	// measurement of an unfused circuit.
	let off = std::env::var("ZKREC_PASSES").unwrap_or_else(|_| "none".into());
	if (off.contains("fusion") || off.contains("cse")) && std::env::var_os("RECBENCH_ALLOW_UNFUSED").is_none() {
		eprintln!("recbench: ZKREC_PASSES={off} switches fusion or common-subexpression elimination off; the figures of such a circuit are not the node's. Unset ZKREC_PASSES, or set RECBENCH_ALLOW_UNFUSED=1 to measure the unfused circuit on purpose.");
		std::process::exit(2);
	}
	// SAFETY: single-threaded here; nothing else reads the environment yet.
	unsafe { std::env::set_var("ZKREC_PASSES", &off) };
	println!("PASSES off: {off} (fused circuit: {})", !(off.contains("fusion") || off.contains("cse")));
	match a[1].as_str() {
		// recbench friinfo <log_inv_rate> <log2 committed words> ..: the opening's shape for a
		// transparent proof of a trace of that many words under the build's row at that rate:
		// queries, fold arities, the trees (leaf bytes : depth) and the cap layer the rule gives.
		"friinfo" => {
			let rate: usize = a[2].parse().unwrap();
			for log_words in a[3..].iter().map(|x| x.parse::<usize>().unwrap()) {
				let cs = Cs { constants: Vec::new(), n_inout: 1, n_private: (1usize << log_words) - 8, zero_constraints: Vec::new(), and_constraints: Vec::new(), imul_constraints: Vec::new(), bmul_constraints: Vec::new() };
				let row = yugen_proof_b2::params::Row::of_build(rate);
				let verifier = row.verifier_deferring_wiring(cs);
				let fri = verifier.iop_compiler().fri_params();
				let elem = row.field.bits() / 8;
				// The trace tree's leaves are cosets of 2^(log batch) symbols; the first fold
				// takes the batch, and the oracle after it is committed in cosets of the next
				// arity, and so on. The last fold's result is the terminal codeword, sent whole.
				let mut log_len = fri.log_len() - fri.log_batch_size();
				let mut trees = vec![format!("{}:{}", elem << fri.log_batch_size(), log_len)];
				for &arity in fri.fold_arities() {
					trees.push(format!("{}:{}", elem << arity, log_len - arity));
					log_len -= arity;
				}
				println!(
					"FRI rate 1/{} words 2^{log_words}: {} queries, log batch {}, fold arities {:?}, codeword 2^{} symbols; trees (leaf bytes:depth) {}; terminal codeword 2^{log_len}; the rule's cap layer {}, the row's cap {}",
					1 << rate, fri.n_test_queries(), fri.log_batch_size(), fri.fold_arities(), fri.log_len(), trees.join(" "),
					fri.n_test_queries().next_power_of_two().trailing_zeros(), row.layer_cap
				);
			}
		}
		// recbench csinfo <file> ..: the row counts, the committed words and the padded sizes of
		// stored constraint systems, with the margins to the next power of two.
		"csinfo" => {
			for path in &a[2..] {
				let _arena = yugen_proof_b2::memprof::arena();
				let (cs, _) = load_cs(path);
				let words = cs.n_inout + cs.n_private;
				let pad = |n: usize| n.max(1).next_power_of_two();
				let line = |name: &str, n: usize| format!("{name} {n} (2^{}, {:.1}% used)", pad(n).trailing_zeros(), 100.0 * n as f64 / pad(n) as f64);
				println!(
					"INFO {path}: {}; {}; {}; {}; inout {}; constants {}",
					line("AND", cs.and_constraints.len()), line("BMUL", cs.bmul_constraints.len()), line("ZERO", cs.zero_constraints.len()),
					line("words", words), cs.n_inout, cs.constants.len()
				);
			}
		}
		"leaf" => {
			let rate: usize = a[2].parse().unwrap();
			let outer_rate: Option<usize> = a.get(3).map(|s| s.parse().unwrap());
			let st = statement::build(None);
			let (public, witness) = vector("valid-shape-1");
			let values = fill(&st, &public, &witness.raw(&public)).unwrap();
			let leaf = ZkLeaf::setup(WALLET_MODE0, st.circuit.constraint_system(), rate);
			let proof = leaf.prove(&values);
			let inout = words(&public);
			leaf.verify_words(&inout, &proof).unwrap();
			// A proof of the same statement under another identifier.
			let other_id = {
				let other = ZkLeaf::setup("wallet/other", st.circuit.constraint_system(), rate);
				let p = other.prove(&values);
				other.verify_words(&inout, &p).unwrap();
				p
			};
			let fri = leaf.verifier.basefold_compiler().fri_params();
			println!("LEAF rate 1/{}: proof {} bytes, {} queries, {} MB", 1 << rate, proof.len(), fri.n_test_queries(), rss());
			let (verifier, id) = (leaf.verifier.clone(), leaf.id.bytes());
			drop(leaf);
			drop(st);

			let (t, c) = (Instant::now(), cpu());
			let recursive = ZkRecursiveCircuit::build(verifier, Some(&id), Discharge::Deferred).unwrap();
			println!("BUILD leaf verifier circuit {:.2}s wall {:.2}s cpu, {} MB", t.elapsed().as_secs_f64(), cpu() - c, rss());
			stat("leaf verifier (zero-knowledge leaf, four claims deferred)", recursive.circuit());
			println!("DEFERRED {} public words after the 44 statement words", recursive.n_deferred_words());

			let t = Instant::now();
			let value_vec = recursive.witness(&inout, proof.clone()).unwrap();
			println!("WITNESS {:.2}s, {} MB", t.elapsed().as_secs_f64(), rss());
			assert_eq!(&value_vec.inout()[..inout.len()], &inout[..]);
			let t = Instant::now();
			recursive.check_deferred(value_vec.inout()).unwrap();
			println!("DEFERRED claims checked natively in {:.1} ms", t.elapsed().as_secs_f64() * 1e3);

			// Refusals.
			let mut other = public.clone();
			other.fee += 1;
			assert!(recursive.witness(&words(&other), proof.clone()).is_err(), "wrong statement");
			assert!(recursive.witness(&inout, other_id).is_err(), "wrong identifier");
			let mut bad = value_vec.inout().to_vec();
			let last = bad.len() - 1;
			bad[last] = Word(bad[last].0 ^ 1);
			assert!(recursive.check_deferred(&bad).is_err(), "changed claim");
			let mut kinds = Vec::<&'static str>::new();
			for input in &recursive.recorded().inputs {
				if !kinds.contains(&input.kind) {
					kinds.push(input.kind);
				}
			}
			for kind in &kinds {
				let mut filler = recursive.fill(&inout, proof.clone()).unwrap();
				let wire = recursive.recorded().inputs.iter().find(|input| input.kind == *kind).unwrap().wire;
				filler[wire] = Word(filler[wire].0 ^ 1);
				assert!(recursive.circuit().populate_wire_witness(&mut filler).is_err(), "a flipped `{kind}` wire");
			}
			println!("REFUSED wrong statement, wrong identifier, changed claim, one flipped wire of each kind {kinds:?}");
			if let Some(outer_rate) = outer_rate {
				let id = node_id("bench/leaf-verifier", recursive.circuit(), outer_rate);
				let cs = recursive.circuit().constraint_system().clone();
				drop(recursive);
				outer("leaf verifier", cs, &value_vec, outer_rate, &id);
			}
		}
		// Gates of the leaf verifier by kind and by Merkle check, without compiling the circuit:
		//   recbench census <leaf log_inv_rate> [pub]     (`pub`: the pin's wrapper layout)
		"census" => {
			let rate: usize = a[2].parse().unwrap();
			let derive_public = a.get(3).is_some_and(|s| s == "pub");
			let st = statement::build(None);
			let leaf = ZkLeaf::setup_with_derivation(WALLET_MODE0, st.circuit.constraint_system(), rate, derive_public);
			let fri = leaf.verifier.basefold_compiler().fri_params();
			println!(
				"CENSUS rate 1/{} derive_public {derive_public}: {} queries, fold arities {:?}, log batch {}, log len {}",
				1 << rate, fri.n_test_queries(), fri.fold_arities(), fri.log_batch_size(), fri.log_len()
			);
			let shared = std::rc::Rc::new(binius_recursion::Shared::new());
			let recording = binius_recursion::ZkRecording::record(
				std::rc::Rc::clone(&shared), &leaf.verifier, Some(&leaf.id.bytes()), Discharge::Deferred,
			).unwrap();
			let census = shared.builder().gate_census();
			let get = |k: &str| census.get(k).copied().unwrap_or(0);
			println!(
				"CENSUS gates {census:?}; AND-row gates (Band + Iadd32) {}, BMUL-row gates (Select + Bmul) {}; {} MB",
				get("Band") + get("Iadd32"), get("Select") + get("Bmul"), rss()
			);
			drop(recording);
		}
		// recbench proofs <k> <leaf log_inv_rate> <dir>: writes k leaf proofs for `sub`.
		"proofs" => {
			let k: usize = a[2].parse().unwrap();
			let rate: usize = a[3].parse().unwrap();
			let st = statement::build(None);
			let leaf = ZkLeaf::setup(WALLET_MODE0, st.circuit.constraint_system(), rate);
			let names = ["valid-shape-1", "valid-shape-0", "valid-shape-2", "valid-shape-3"];
			for i in 0..k {
				let (public, witness) = vector(names[i % names.len()]);
				let values = fill(&st, &public, &witness.raw(&public)).unwrap();
				let proof = leaf.prove(&values);
				leaf.verify_words(&words(&public), &proof).unwrap();
				std::fs::write(format!("{}/leaf-{rate}-{i}.bin", a[4]), proof).unwrap();
			}
			println!("PROOFS {k} written");
		}
		// recbench slot <leaf log_inv_rate> <dir> <n>: builds and compiles the circuit that
		// verifies one zero-knowledge wallet leaf proof (the slot of a sub-bundle), writes its
		// constraint system to <dir>/slot.cs and, for the leaf proofs <dir>/leaf-<rate>-<i>.bin
		// (`recbench proofs`), the slot's witness words to <dir>/slot-<i>.wit.
		"slot" => {
			use binius_utils::SerializeBytes;
			let rate: usize = a[2].parse().unwrap();
			let dir = &a[3];
			let n: usize = a[4].parse().unwrap();
			let names = ["valid-shape-1", "valid-shape-0", "valid-shape-2", "valid-shape-3"];
			let (verifier, id) = {
				let st = statement::build(None);
				let cs = st.circuit.constraint_system();
				let verifier = yugen_proof_b2::params::Row::of_build(rate).zk_verifier(cs.clone(), true);
				let mut id = yugen_proof_b2::prove::StatementId::new(WALLET_MODE0, cs, rate, true);
				id.wrapper_derives_public = true;
				(verifier, id.bytes())
			};
			println!("LEAF verifier set up, {} MB", rss());
			let (t, c) = (Instant::now(), cpu());
			let recursive = ZkRecursiveCircuit::build(verifier, Some(&id), Discharge::Deferred).unwrap();
			println!("BUILD slot circuit {:.2}s wall {:.2}s cpu, {} MB", t.elapsed().as_secs_f64(), cpu() - c, rss());
			stat("slot (leaf verifier, pin's wrapper layout, four claims deferred)", recursive.circuit());
			println!("DEFERRED {} public words after the 44 statement words", recursive.n_deferred_words());
			let mut bytes = Vec::new();
			recursive.circuit().constraint_system().serialize(&mut bytes).unwrap();
			std::fs::write(format!("{dir}/slot.cs"), &bytes).unwrap();
			println!("SLOT constraint system {} bytes", bytes.len());
			drop(bytes);
			for i in 0..n {
				let public = vector(names[i % names.len()]).0;
				let proof = std::fs::read(format!("{dir}/leaf-{rate}-{i}.bin")).unwrap();
				let t = Instant::now();
				let values = recursive.witness(&words(&public), proof).unwrap();
				let secs = t.elapsed().as_secs_f64();
				if i == 0 {
					let t = Instant::now();
					recursive.check_deferred(values.inout()).unwrap();
					println!("DEFERRED claims checked natively in {:.1} ms", t.elapsed().as_secs_f64() * 1e3);
				}
				let mut out = Vec::with_capacity(8 * (1 + values.inout().len() + values.non_public().len()));
				out.extend_from_slice(&(values.inout().len() as u64).to_le_bytes());
				for word in values.inout().iter().chain(values.non_public()) {
					out.extend_from_slice(&word.as_u64().to_le_bytes());
				}
				std::fs::write(format!("{dir}/slot-{i}.wit"), out).unwrap();
				println!("WITNESS slot {i}: {secs:.2}s, {} MB", rss());
			}
		}
		// recbench stamped <k> <dir> <outer log_inv_rate> <n files> [check] [verify]: the
		// sub-bundle of capacity k as the slot of `recbench slot` stamped k times. Never holds a
		// circuit builder for a slot. `check` evaluates every constraint first; `verify` times
		// the verifier with the three wiring evaluators after the proof.
		"stamped" => {
			use binius_utils::DeserializeBytes;
			use digest::Digest;
			use yugen_proof_b2::stamp;
			let k: usize = a[2].parse().unwrap();
			let dir = &a[3];
			let outer_rate: usize = a[4].parse().unwrap();
			let n_files: usize = a[5].parse().unwrap();
			let flags = &a[6..];
			let load_slot = || {
				let bytes = std::fs::read(format!("{dir}/slot.cs")).unwrap();
				let digest: [u8; 32] = <<StdHashSuite as binius_hash::HashSuite>::LeafHash as Digest>::digest(&bytes).into();
				(binius_core::constraint_system::ConstraintSystem::deserialize(&mut &bytes[..]).unwrap(), digest)
			};
			let (slot_cs, slot_digest) = load_slot();
			println!("SLOT constraint system loaded, {} MB", rss());
			let (t, c) = (Instant::now(), cpu());
			let sub = bundle::StampedSub::build(&slot_cs, 0, k);
			println!("BUILD stamped sub-bundle k={k}: {:.2}s wall {:.2}s cpu, {} MB; main circuit {} AND rows", t.elapsed().as_secs_f64(), cpu() - c, rss(), sub.main.circuit.constraint_system().and_constraints.len());
			let key = stamp::key_digest(&slot_digest, sub.main.circuit.constraint_system(), &sub.main.links(), k);
			let id = yugen_proof_b2::prove::StatementId::from_digest("bundle/sub/mode0", key, outer_rate).bytes();
			let cs = &sub.whole;
			println!(
				"STAT stamped sub-bundle k={k}: AND {} BMUL {} ZERO {} rows(AND+BMUL+ZERO) {} words: const {} inout {} private {}; layout log_block {} log_rows {:?}",
				cs.and_constraints.len(), cs.bmul_constraints.len(), cs.zero_constraints.len(),
				cs.and_constraints.len() + cs.bmul_constraints.len() + cs.zero_constraints.len(),
				cs.constants.len(), cs.n_inout, cs.n_private, sub.layout.log_block, sub.layout.log_rows
			);
			drop(slot_cs);
			let t = Instant::now();
			let host_rec = bundle::native::unclaimed_attr();
			let files = (0..k.min(n_files))
				.map(|i| {
					let bytes = std::fs::read(format!("{dir}/slot-{i}.wit")).unwrap();
					let n_inout = u64::from_le_bytes(bytes[..8].try_into().unwrap()) as usize;
					let words = bytes[8..].chunks(8).map(|c| Word::from_u64(u64::from_le_bytes(c.try_into().unwrap()))).collect::<Vec<_>>();
					(n_inout, words)
				})
				.collect::<Vec<_>>();
			let slots = (0..k).map(|i| { let (n_inout, words) = &files[i % files.len()]; words.split_at(*n_inout) }).collect::<Vec<_>>();
			let value_vec = sub.witness(&slots, k, &host_rec).unwrap();
			let lpis = slots.iter().map(|(inout, _)| {
				let mut pi = Vec::new();
				for (i, word) in inout[..bundle::N_PUBLIC_WORDS].iter().enumerate() { pi.extend_from_slice(&word.as_u64().to_le_bytes()[..if i == bundle::AUTH_MODE_WORD { 1 } else { 8 }]); }
				bundle::native::leaf_pi(&pi.try_into().unwrap())
			}).collect::<Vec<_>>();
			let content = bundle::native::hvar(bundle::id::BUNDLE_LIST, &lpis.concat());
			assert_eq!(bundle::digest_of_words(&value_vec.inout()[..4]), bundle::native::sub_bundle_digest_of_lpis(0, &lpis, &host_rec), "public input is bstmt");
			drop(slots);
			drop(files);
			println!("WITNESS {:.2}s, {} MB; {} public words", t.elapsed().as_secs_f64(), rss(), value_vec.inout().len());
			if flags.iter().any(|f| f == "check") {
				sub.whole.verify(&value_vec).unwrap();
				let mut private = value_vec.non_public().to_vec();
				let at = ((k - 1) << sub.layout.log_block) + 1000;
				private[at] = Word(private[at].0 ^ 1);
				assert!(sub.whole.verify(&sub.whole.value_vec_from_data(value_vec.inout(), &private)).is_err());
				println!("CHECK every constraint of the stamped system holds; a changed word of the last block is refused");
			}
			let bundle::StampedSub { main, layout, whole } = sub;
			let main_cs = main.circuit.constraint_system().clone();
			drop(main);
			let (t, c) = (Instant::now(), cpu());
			let verifier = yugen_proof_b2::params::Row::of_build(outer_rate).verifier_deferring_wiring(whole);
			println!("OUTER verifier setup (no wiring matrix) {:.2}s wall {:.2}s cpu, {} MB", t.elapsed().as_secs_f64(), cpu() - c, rss());
			let (t, c) = (Instant::now(), cpu());
			let prover = Prover::<OptimalPackedChallenge, StdHashSuite>::setup(verifier).unwrap();
			println!("OUTER prover setup {:.2}s wall {:.2}s cpu, {} MB", t.elapsed().as_secs_f64(), cpu() - c, rss());
			let (t, c) = (Instant::now(), cpu());
			let mut transcript = ProverTranscript::new(StdChallenger::default());
			transcript.bind_statement(yugen_proof_b2::prove::fresh_salt(), &id);
			prove_node(prover, &value_vec, &mut transcript, None);
			let proof = transcript.finalize();
			println!(
				"OUTER stamped sub-bundle k={k} rate 1/{}: prove {:.2}s wall, {:.2} core-seconds, proof {} bytes, {} MB resident after",
				1 << outer_rate, t.elapsed().as_secs_f64(), cpu() - c, proof.len(), rss()
			);
			let inout = value_vec.inout().to_vec();
			
			drop(value_vec);
			std::fs::write(format!("{dir}/ssub-{k}.proof"), &proof).unwrap();
			std::fs::write(format!("{dir}/ssub-{k}.inout"), inout.iter().flat_map(|w| w.as_u64().to_le_bytes()).collect::<Vec<u8>>()).unwrap();
			std::fs::write(format!("{dir}/ssub-{k}.cells"), [content, host_rec].concat()).unwrap();
			let _ = (layout, main_cs);
		}
		// recbench sverify <k> <dir> <outer log_inv_rate>: verifies the proof `recbench stamped`
		// wrote, with the pinned wiring evaluator, the grouped one and the stamped one.
		"sverify" => {
			use binius_utils::DeserializeBytes;
			use digest::Digest;
			use yugen_proof_b2::{stamp, wiring};
			let k: usize = a[2].parse().unwrap();
			let dir = &a[3];
			let outer_rate: usize = a[4].parse().unwrap();
			{
				let bytes = std::fs::read(format!("{dir}/slot.cs")).unwrap();
				let slot_digest: [u8; 32] = <<StdHashSuite as binius_hash::HashSuite>::LeafHash as Digest>::digest(&bytes).into();
				let slot_cs = binius_core::constraint_system::ConstraintSystem::deserialize(&mut &bytes[..]).unwrap();
				drop(bytes);
				let bundle::StampedSub { main, layout, whole } = bundle::StampedSub::build(&slot_cs, 0, k);
				let main_cs = main.circuit.constraint_system().clone();
				let key = stamp::key_digest(&slot_digest, &main_cs, &main.links(), k);
				let id = yugen_proof_b2::prove::StatementId::from_digest("bundle/sub/mode0", key, outer_rate).bytes();
				let proof = std::fs::read(format!("{dir}/ssub-{k}.proof")).unwrap();
				let inout: Vec<Word> = std::fs::read(format!("{dir}/ssub-{k}.inout")).unwrap().chunks(8).map(|c| Word::from_u64(u64::from_le_bytes(c.try_into().unwrap()))).collect();
				let pinned = a[5..].iter().any(|f| f == "pinned");
				let t = Instant::now();
				let verifier = if pinned { yugen_proof_b2::params::Row::of_build(outer_rate).verifier(whole) } else { yugen_proof_b2::params::Row::of_build(outer_rate).verifier_deferring_wiring(whole) };
				println!("VERIFY k={k}: verifier (pinned matrix: {pinned}) set up in {:.2}s, {} MB; proof {} bytes, {} public words", t.elapsed().as_secs_f64(), rss(), proof.len(), inout.len());
				let run = |label: &str, threads: usize, eval: &(dyn Fn(&[binius_verifier::config::B128]) -> binius_verifier::config::B128 + Sync)| {
					let pool = binius_utils::rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
					let mut best = [f64::MAX; 4];
					for _ in 0..5 {
						let t = Instant::now();
						let mut transcript = VerifierTranscript::new(StdChallenger::default(), proof.clone());
						transcript.bind_statement(&id).expect("a proof opens with its proof salt");
						let parts = pool.install(|| wiring::verify_with(&verifier, &inout, &mut transcript, eval)).unwrap();
						transcript.finalize().unwrap();
						let total = t.elapsed().as_secs_f64();
						if total < best[3] { best = [parts[0], parts[1], parts[2], total]; }
					}
					println!("VERIFY k={k} {label}, {threads} thread(s): {:.1} ms = reduction {:.1} + wiring {:.1} + opening {:.1}", best[3] * 1e3, best[0] * 1e3, best[1] * 1e3, best[2] * 1e3);
				};
				if pinned {
					let info = verifier.iop_verifier().wiring();
					run("pinned evaluator", 1, &|vals| binius_field::util::FieldFn::call_native(info, vals));
				}
				let t = Instant::now();
				let fast = wiring::FastWiring::new(verifier.constraint_system());
				println!("VERIFY grouped table of {} terms built in {:.2}s, {} MB", fast.n_terms(), t.elapsed().as_secs_f64(), rss());
				for threads in [1, 4] { run("grouped evaluator", threads, &|vals| fast.call(vals)); }
				drop(fast);
				let t = Instant::now();
				let stamped = stamp::StampedWiring::new(&layout, &main_cs, &slot_cs);
				println!("VERIFY stamped table of {} terms built in {:.2}s, {} MB", stamped.n_terms(), t.elapsed().as_secs_f64(), rss());
				for threads in [1, 4] { run("one slot and main", threads, &|vals| stamped.call(vals)); }
				let mut bad = inout.clone();
				bad[0] = Word(bad[0].0 ^ 1);
				let mut transcript = VerifierTranscript::new(StdChallenger::default(), proof.clone());
				transcript.bind_statement(&id).expect("a proof opens with its proof salt");
				assert!(wiring::verify_with(&verifier, &bad, &mut transcript, |vals| stamped.call(vals)).is_err());
				let mut bad_proof = proof.clone();
				let at = bad_proof.len() / 2;
				bad_proof[at] ^= 1;
				let mut transcript = VerifierTranscript::new(StdChallenger::default(), bad_proof);
				transcript.bind_statement(&id).expect("a proof opens with its proof salt");
				assert!(wiring::verify_with(&verifier, &inout, &mut transcript, |vals| stamped.call(vals)).and_then(|_| transcript.finalize().map_err(|e| e.to_string())).is_err());
				println!("VERIFY refusals with the stamped evaluator: changed public word, changed proof byte");
			}
		}
		// recbench slotmeta <leaf log_inv_rate> <dir>: records the leaf verifier without compiling
		// it and writes where its claims sit (<dir>/slot.meta: five little-endian words).
		"slotmeta" => {
			let rate: usize = a[2].parse().unwrap();
			let (verifier, id) = leaf_key(rate);
			let shared = std::rc::Rc::new(binius_recursion::Shared::new());
			let recording = binius_recursion::ZkRecording::record(std::rc::Rc::clone(&shared), &verifier, Some(&id), Discharge::Deferred).unwrap();
			let (slot, _, _) = recording.finish(true);
			let (n_inner, n_r_x, n_point) = slot.claim_layout().unwrap();
			let meta = [n_inner, n_r_x, n_point[0], n_point[1], n_point[2]];
			std::fs::write(format!("{}/slot.meta", a[3]), meta.iter().flat_map(|&v| (v as u64).to_le_bytes()).collect::<Vec<u8>>()).unwrap();
			println!("SLOT claim layout: inner inputs {n_inner}, r_x {n_r_x}, points {n_point:?}; {} MB", rss());
		}
		// recbench node0 <k> <dir> <outer log_inv_rate> <n files> [verify]: the level-0 node (a
		// sub-bundle) with its claims batched: the slot of `recbench slot` stamped k times under
		// `node::NodeMain`. Writes <dir>/node0-<k>.{proof,inout}.
		"node0" => {
			use binius_utils::DeserializeBytes;
			use digest::Digest;
			use yugen_proof_b2::{batch::Family, node, stamp, wiring};
			let k: usize = a[2].parse().unwrap();
			let dir = &a[3];
			let outer_rate: usize = a[4].parse().unwrap();
			let n_files: usize = a[5].parse().unwrap();
			let verify = a[6..].iter().any(|f| f == "verify" || f == "verifyonly");
			let meta = std::fs::read(format!("{dir}/slot.meta")).unwrap().chunks(8).map(|c| u64::from_le_bytes(c.try_into().unwrap()) as usize).collect::<Vec<_>>();
			let leaf = node::LeafLayout { n_inner_vars: meta[0], n_r_x: meta[1], n_point: [meta[2], meta[3], meta[4]] };
			let t = Instant::now();
			let mut families = {
				let (verifier, _) = leaf_key(std::env::var("RECBENCH_LEAF_RATE").ok().map_or(3, |r| r.parse().unwrap()));
				let cs = verifier.outer_iop_verifier().constraint_system();
				let mut families = vec![Family::of_wiring(verifier.inner_iop_verifier().wiring())];
				for (s, segment) in [
					binius_spartan_frontend::constraint_system::WitnessSegment::Public,
					binius_spartan_frontend::constraint_system::WitnessSegment::Precommit,
					binius_spartan_frontend::constraint_system::WitnessSegment::Private,
				].into_iter().enumerate() {
					families.push(Family::of_wrapper_segment(cs.mul_constraints(), segment, leaf.n_point[s], leaf.n_r_x));
				}
				families
			};
			println!("BATCH families of the leaf key built in {:.2}s: terms {:?}, variables {:?}; {} MB", t.elapsed().as_secs_f64(), families.iter().map(Family::n_terms).collect::<Vec<_>>(), families.iter().map(|f| f.n_vars).collect::<Vec<_>>(), rss());
			// The constraint systems' small vectors are cut from the arena (memprof, R-4).
			let arena = yugen_proof_b2::memprof::arena();
			let phase = yugen_proof_b2::memprof::phase("load the slot's constraint system");
			let bytes = file_bytes(&format!("{dir}/slot.cs"));
			let slot_digest: [u8; 32] = <<StdHashSuite as binius_hash::HashSuite>::LeafHash as Digest>::digest(&bytes[..]).into();
			let slot_cs = binius_core::constraint_system::ConstraintSystem::deserialize(&mut &bytes[..]).unwrap();
			drop(bytes);
			drop(phase);
			let phase = yugen_proof_b2::memprof::phase("main circuit and the stamped whole system");
			let t = Instant::now();
			let main = node::NodeMain::build(node::Statement::SubBundle, 0, k, node::SlotKind::Leaf(leaf));
			let mut main_cs = main.recorded.circuit.constraint_system().clone();
			let layout = node_layout(&main_cs, &slot_cs, k, &main.links());
			let node_keys = if a[6..].iter().any(|f| f == "verifyonly") { None } else { stamped_keys(&layout, &main_cs, &slot_cs) };
			let whole = layout.system(&main_cs, &slot_cs, true);
			let key = node_key(&slot_digest, &main_cs, &main.links(), k);
			let id = yugen_proof_b2::prove::StatementId::from_digest("bundle/level0/mode0", key, outer_rate).bytes();
			println!(
				"BUILD node0 k={k}: {:.2}s, {} MB; main circuit rows AND {} BMUL {} ZERO {}; whole AND {} BMUL {} ZERO {}; public words {}",
				t.elapsed().as_secs_f64(), rss(), main_cs.and_constraints.len(), main_cs.bmul_constraints.len(), main_cs.zero_constraints.len(),
				whole.and_constraints.len(), whole.bmul_constraints.len(), whole.zero_constraints.len(), whole.n_inout
			);
			drop(phase);
			drop(arena);
			// (A conditional move would keep the system alive to the end of the arm.)
			let slot_cs = if verify { Some(slot_cs) } else { drop(slot_cs); None };
			let verify_only = a[6..].iter().any(|f| f == "verifyonly");
			let verify = verify || verify_only;
			let (proof, inout) = if verify_only {
				let whole_n_inout = whole.n_inout;
				drop(whole);
				let proof = std::fs::read(format!("{dir}/node0-{k}.proof")).unwrap();
				let inout: Vec<Word> = std::fs::read(format!("{dir}/node0-{k}.inout")).unwrap().chunks(8).map(|c| Word::from_u64(u64::from_le_bytes(c.try_into().unwrap()))).collect();
				assert_eq!(inout.len(), whole_n_inout);
				(proof, inout)
			} else {
			let host_rec = bundle::native::unclaimed_attr();
			let files = (0..k.min(n_files))
				.map(|i| {
					let bytes = std::fs::read(format!("{dir}/slot-{i}.wit")).unwrap();
					let n_inout = u64::from_le_bytes(bytes[..8].try_into().unwrap()) as usize;
					(n_inout, bytes[8..].chunks(8).map(|c| Word::from_u64(u64::from_le_bytes(c.try_into().unwrap()))).collect::<Vec<_>>())
				})
				.collect::<Vec<_>>();
			let slots = (0..k).map(|i| { let (n_inout, words) = &files[i % files.len()]; words.split_at(*n_inout) }).collect::<Vec<_>>();
			let slot_inouts = slots.iter().map(|(inout, _)| *inout).collect::<Vec<_>>();
			let family_refs = families.iter().collect::<Vec<_>>();
			let phase = yugen_proof_b2::memprof::phase("main witness, batching sumchecks, values");
			let (t, c) = (Instant::now(), cpu());
			let (main_values, digest) = main.witness(&slot_inouts, &family_refs, &node::Inputs::SubBundle { n: k, attr: host_rec }).unwrap();
			println!("BATCH main witness with the four batching sumchecks over {k} slots: {:.2}s wall, {:.2} core-seconds, {} MB", t.elapsed().as_secs_f64(), cpu() - c, rss());
			// Refused: a false claim in the last slot.
			{
				let mut bad = slot_inouts.iter().map(|s| s.to_vec()).collect::<Vec<_>>();
				let last = bad[k - 1].len() - 1;
				bad[k - 1][last] = Word(bad[k - 1][last].0 ^ 1);
				let refs = bad.iter().map(Vec::as_slice).collect::<Vec<_>>();
				assert!(main.witness(&refs, &family_refs, &node::Inputs::SubBundle { n: k, attr: host_rec }).is_err());
			}
			let value_vec = layout.values(&whole, &main_values, &slots);
			assert_eq!(bundle::digest_of_words(&value_vec.inout()[..4]), digest, "public input is bstmt");
			let carried = node::carried_claims(&main.kind, value_vec.inout());
			let t = Instant::now();
			for (claim, family) in carried.iter().zip(&families) {
				assert!(claim.holds(family), "a carried claim holds");
			}
			println!("BATCH the four carried claims hold; checked natively in {:.1} ms (family evaluation, all threads); REFUSED a false claim in the last slot", t.elapsed().as_secs_f64() * 1e3);
			drop(slots);
			drop((files, main_values));
			let inout = value_vec.inout().to_vec();
			drop(phase);
			// What the outer prover does not read is freed before it starts, unless the
			// verification below needs it: main's circuit, the leaf families.
			if !verify {
				drop(family_refs);
				families = Vec::new();
				main_cs = Cs { constants: Vec::new(), n_inout: 0, n_private: 0, zero_constraints: Vec::new(), and_constraints: Vec::new(), imul_constraints: Vec::new(), bmul_constraints: Vec::new() };
			}
			drop(main);
			let phase = yugen_proof_b2::memprof::phase("prover set-up (keys)");
			let (t, c) = (Instant::now(), cpu());
			let arena = yugen_proof_b2::memprof::arena_all();
			let verifier = yugen_proof_b2::params::Row::of_build(outer_rate).verifier_deferring_wiring(whole);
			let prover = if std::env::var_os("RECBENCH_KEYS").is_some() {
				Prover::<OptimalPackedChallenge, StdHashSuite>::setup_without_keys(verifier).unwrap()
			} else {
				Prover::<OptimalPackedChallenge, StdHashSuite>::setup(verifier).unwrap()
			};
			drop(arena);
			drop(phase);
			println!("OUTER node0 setup {:.2}s wall {:.2}s cpu, {} MB", t.elapsed().as_secs_f64(), cpu() - c, rss());
			let (t, c) = (Instant::now(), cpu());
			let mut transcript = ProverTranscript::new(StdChallenger::default());
			transcript.bind_statement(yugen_proof_b2::prove::fresh_salt(), &id);
			prove_node(prover, &value_vec, &mut transcript, node_keys);
			let proof = transcript.finalize();
			println!(
				"OUTER node0 k={k} rate 1/{}: prove {:.2}s wall, {:.2} core-seconds, proof {} bytes, {} public words ({} bytes); {} MB resident after",
				1 << outer_rate, t.elapsed().as_secs_f64(), cpu() - c, proof.len(), inout.len(), 8 * inout.len(), rss()
			);
			drop(value_vec);
			std::fs::write(format!("{dir}/node0-{k}.proof"), &proof).unwrap();
			std::fs::write(format!("{dir}/node0-{k}.inout"), inout.iter().flat_map(|w| w.as_u64().to_le_bytes()).collect::<Vec<u8>>()).unwrap();
			(proof, inout)
			};
			if verify {
				// The node's work for this proof as a final proof: the proof itself with the wiring
				// claim settled from one slot and main, and the carried claims.
				let slot_cs = slot_cs.expect("kept for the verifier");
				let whole = layout.system(&main_cs, &slot_cs, true);
				let verifier = yugen_proof_b2::params::Row::of_build(outer_rate).verifier_deferring_wiring(whole);
				let stamped = stamp::StampedWiring::new(&layout, &main_cs, &slot_cs);
				let leaf_tables = families.iter().map(|f| f.n_terms()).sum::<usize>();
				println!("VERIFY tables: one slot and main {} terms, leaf families {leaf_tables} terms; {} MB", stamped.n_terms(), rss());
				for threads in [1, 4] {
					let pool = binius_utils::rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
					let mut best = [f64::MAX; 5];
					for _ in 0..5 {
						let t = Instant::now();
						let mut transcript = VerifierTranscript::new(StdChallenger::default(), proof.clone());
						transcript.bind_statement(&id).expect("a proof opens with its proof salt");
						// BR-1 on a node proof: one batched opening, over the proof's one commitment
						// (the census is a record of the thread that verifies).
						let (parts, census) = pool.install(|| {
							binius_iop::basefold::channel::opening_census::take();
							let parts = wiring::verify_with(&verifier, &inout, &mut transcript, |vals| stamped.call(vals));
							(parts, binius_iop::basefold::channel::opening_census::take())
						});
						let parts = parts.unwrap();
						assert!(census.len() == 1 && census[0].0 == 1, "one batched opening a node proof, over its one commitment");
						if threads == 1 { println!("BR-1 node proof of level 0: batched openings {census:?}"); }
						transcript.finalize().unwrap();
						let t_claims = Instant::now();
						pool.install(|| for (claim, family) in node::carried_claims(&node::SlotKind::Leaf(leaf), &inout).iter().zip(&families) { assert!(claim.holds(family)); });
						let claims = t_claims.elapsed().as_secs_f64();
						let total = t.elapsed().as_secs_f64();
						if total < best[4] { best = [parts[0], parts[1], parts[2], claims, total]; }
					}
					println!("VERIFY node0 k={k} as a final proof, {threads} thread(s): {:.1} ms = reduction {:.1} + own wiring {:.1} + opening {:.1} + four carried claims {:.1}", best[4] * 1e3, best[0] * 1e3, best[1] * 1e3, best[2] * 1e3, best[3] * 1e3);
				}
				let mut bad = inout.clone();
				let last = bad.len() - 1;
				bad[last] = Word(bad[last].0 ^ 1);
				let mut transcript = VerifierTranscript::new(StdChallenger::default(), proof.clone());
				transcript.bind_statement(&id).expect("a proof opens with its proof salt");
				assert!(wiring::verify_with(&verifier, &bad, &mut transcript, |vals| stamped.call(vals)).is_err());
				println!("VERIFY refused: a changed carried claim word");
			}
		}
		// recbench mslot <child k> <child log_inv_rate> <dir>: builds and compiles the level-1
		// slot: the circuit that verifies one level-0 node proof of capacity <child k>, public
		// input `[the child's public words | the child proof's wiring claim]`. Writes
		// <dir>/slot1.cs and, from <dir>/node0-<k>.{proof,inout}, <dir>/slot1-0.wit.
		"mslot" => {
			use binius_utils::SerializeBytes;
			let k: usize = a[2].parse().unwrap();
			let rate: usize = a[3].parse().unwrap();
			let dir = &a[4];
			let (child, child_id) = {
				let (_, _, whole, id, _) = level0(dir, k, rate);
				(yugen_proof_b2::params::Row::of_build(rate).verifier_deferring_wiring(whole), id)
			};
			println!("CHILD verifier (no wiring matrix) set up, {} MB", rss());
			let (t, c) = (Instant::now(), cpu());
			let shared = std::rc::Rc::new(binius_recursion::Shared::new());
			let recording = binius_recursion::PlainRecording::record(std::rc::Rc::clone(&shared), &child, Some(&child_id)).unwrap();
			let statement = recording.statement_wires();
			let public = {
				let b = shared.builder().subcircuit("statement");
				statement.iter().enumerate().map(|(i, &word)| { let public = b.add_inout(); b.assert_eq(format!("{i}"), word, public); public }).collect::<Vec<_>>()
			};
			drop(shared);
			let (slot, shared) = recording.finish();
			let recorded = binius_recursion::build_shared(shared);
			println!("BUILD level-1 slot circuit {:.2}s wall {:.2}s cpu, {} MB", t.elapsed().as_secs_f64(), cpu() - c, rss());
			stat("level-1 slot (verifier of a level-0 node proof, wiring claim deferred)", &recorded.circuit);
			let mut bytes = Vec::new();
			recorded.circuit.constraint_system().serialize(&mut bytes).unwrap();
			std::fs::write(format!("{dir}/slot1.cs"), &bytes).unwrap();
			println!("SLOT constraint system {} bytes; {} claim words after the child's {} public words", bytes.len(), slot.n_deferred_words(), public.len());
			drop(bytes);
			let child_inout = read_words(&format!("{dir}/node0-{k}.inout"));
			let proof = std::fs::read(format!("{dir}/node0-{k}.proof")).unwrap();
			let fill = |inout: &[Word], proof: Vec<u8>| {
				let mut filler = recorded.circuit.new_witness_filler();
				for (&wire, &word) in public.iter().zip(inout) { filler[wire] = word; }
				slot.fill(&child, Some(&child_id), &recorded.inputs, &mut filler, inout, proof)?;
				recorded.circuit.populate_wire_witness(&mut filler).map_err(binius_recursion::Error::Unsatisfied)?;
				Ok::<_, binius_recursion::Error>(filler.into_value_vec())
			};
			let t = Instant::now();
			let values = fill(&child_inout, proof.clone()).unwrap();
			println!("WITNESS slot 0: {:.2}s, {} MB", t.elapsed().as_secs_f64(), rss());
			let mut bad = child_inout.clone();
			bad[7] = Word(bad[7].0 ^ 1);
			assert!(fill(&bad, proof.clone()).is_err(), "a changed carried claim");
			let mut bad_proof = proof.clone();
			bad_proof[9] ^= 1;
			assert!(fill(&child_inout, bad_proof).is_err(), "a changed child proof");
			println!("REFUSED by the slot: a changed carried claim of the child, a changed child proof");
			write_words(&format!("{dir}/slot1-0.wit"), [Word::from_u64(values.inout().len() as u64)].into_iter().chain(values.inout().iter().copied()).chain(values.non_public().iter().copied()));
		}
		// recbench node1 <a> <child k> <child log_inv_rate> <dir> <outer log_inv_rate> [lift]:
		// the level-1 node of capacity a over the slot of `mslot`: a merge of a children (the
		// same level-0 proof in every slot), or with `lift` the child proven again at level 1.
		"node1" => {
			use yugen_proof_b2::{batch::Family, node, stamp, wiring};
			let cap: usize = a[2].parse().unwrap();
			let k: usize = a[3].parse().unwrap();
			let child_rate: usize = a[4].parse().unwrap();
			let dir = &a[5];
			let outer_rate: usize = a[6].parse().unwrap();
			let lift = a[7..].iter().any(|f| f == "lift");
			let leaf = leaf_layout(dir);
			let mut families = leaf_families(&leaf);
			// The level-0 circuit's wiring: for the batching prover as a family, for the final
			// verifier as one slot and main.
			let (stamped0, n_vars0) = {
				let (main_cs, layout, whole, _, slot_cs) = level0(dir, k, child_rate);
				// Task C-4: the family holds one slot's terms once (`expanded` in the arguments
				// builds the K-fold family from the wiring matrix, for comparison).
				if a[7..].iter().any(|f| f == "expanded") {
					let info = binius_verifier::protocols::shift::WiringInfo::new(&whole, binius_core::constraint_system::InoutSegment::Public);
					drop(whole);
					families.push(Family::of_wiring(&info));
				} else {
					drop(whole);
					families.push(layout.family(&main_cs, &slot_cs));
				}
				(stamp::StampedWiring::new(&layout, &main_cs, &slot_cs), families[4].n_vars)
			};
			println!("BATCH families: terms {:?}, variables {:?}; {} MB", families.iter().map(Family::n_terms).collect::<Vec<_>>(), families.iter().map(|f| f.n_vars).collect::<Vec<_>>(), rss());
			let kind = node::SlotKind::Node { carried: node::SlotKind::Leaf(leaf).groups(), own: node::GroupSpec { kind: node::GroupKind::Wiring, n_vars: n_vars0 } };
			let (slot_cs, slot_digest) = load_cs(&format!("{dir}/slot1.cs"));
			assert_eq!(slot_cs.n_inout, kind.n_inout());
			let main = node::NodeMain::build(node::Statement::Merge, 0, cap, kind.clone());
			let main_cs = main.recorded.circuit.constraint_system().clone();
			let layout = stamp::Layout::new(&main_cs, &slot_cs, cap, &main.links());
			let whole = layout.system(&main_cs, &slot_cs, true);
			let key = stamp::key_digest(&slot_digest, &main_cs, &main.links(), cap);
			let id = yugen_proof_b2::prove::StatementId::from_digest("bundle/level1/mode0", key, outer_rate).bytes();
			println!(
				"BUILD node1 a={cap}: {} MB; main circuit rows AND {} BMUL {} ZERO {}; whole AND {} BMUL {} ZERO {}; public words {}",
				rss(), main_cs.and_constraints.len(), main_cs.bmul_constraints.len(), main_cs.zero_constraints.len(),
				whole.and_constraints.len(), whole.bmul_constraints.len(), whole.zero_constraints.len(), whole.n_inout
			);
			let file = read_words(&format!("{dir}/slot1-0.wit"));
			let n_inout = file[0].as_u64() as usize;
			let (slot_inout, slot_private) = file[1..].split_at(n_inout);
			// The child's six cells: a sub-bundle of k leaves with the empty host record.
			let lpis = (0..k).map(|i| bundle::native::leaf_pi(&node::pi_of_words(&read_words(&format!("{dir}/slot-{}.wit", i % 4))[1..1 + bundle::N_PUBLIC_WORDS]))).collect::<Vec<_>>();
			let host_rec = bundle::native::unclaimed_attr();
			let child = node::Cells { depth: 0, count: k as u16, content: bundle::native::hvar(bundle::id::BUNDLE_LIST, &lpis.concat()), attr: host_rec, proofs: 1 + k as u32 };
			assert_eq!(bundle::digest_of_words(&slot_inout[..4]), child.digest(0), "the child proof is for the digest of these cells");
			let children = vec![child; cap];
			let inputs = if lift { node::Inputs::Lift { child } } else { node::Inputs::Merge { k: cap, children: &children } };
			let slot_inouts = vec![slot_inout; cap];
			let family_refs = families.iter().collect::<Vec<_>>();
			let (t, c) = (Instant::now(), cpu());
			let (main_values, digest) = main.witness(&slot_inouts, &family_refs, &inputs).unwrap();
			println!("BATCH main witness with five batching sumchecks over {cap} slots: {:.2}s wall, {:.2} core-seconds, {} MB", t.elapsed().as_secs_f64(), cpu() - c, rss());
			let expected = if lift { child.digest(0) } else { bundle::native::merge_digest(1, 0, &vec![child.digest(0); cap], 1 + (cap * (1 + k)) as u32) };
			assert_eq!(digest, expected, "the public digest is the statement's");
			// Refused: cells of another node, a depth cell of 1 for a sub-bundle, a false wiring claim.
			{
				let mut wrong = children.clone();
				wrong[0].proofs += 1;
				assert!(main.witness(&slot_inouts, &family_refs, &node::Inputs::Merge { k: cap, children: &wrong }).is_err());
				let mut wrong = children.clone();
				wrong[0].depth = 1;
				assert!(main.witness(&slot_inouts, &family_refs, &node::Inputs::Merge { k: cap, children: &wrong }).is_err());
				let mut bad = slot_inout.to_vec();
				let last = bad.len() - 1;
				bad[last] = Word(bad[last].0 ^ 1);
				let mut refs = slot_inouts.clone();
				refs[cap - 1] = &bad;
				assert!(main.witness(&refs, &family_refs, &inputs).is_err());
				println!("REFUSED by main: a changed proof-count cell, a changed depth cell, a false wiring claim of the child proof");
			}
			let value_vec = layout.values(&whole, &main_values, &vec![(slot_inout, slot_private); cap]);
			assert_eq!(bundle::digest_of_words(&value_vec.inout()[..4]), digest);
			let inout = value_vec.inout().to_vec();
			drop((main_values, file.clone()));
			let (t, c) = (Instant::now(), cpu());
			let prover = Prover::<OptimalPackedChallenge, StdHashSuite>::setup(yugen_proof_b2::params::Row::of_build(outer_rate).verifier_deferring_wiring(whole)).unwrap();
			println!("OUTER node1 setup {:.2}s wall {:.2}s cpu, {} MB", t.elapsed().as_secs_f64(), cpu() - c, rss());
			let (t, c) = (Instant::now(), cpu());
			let mut transcript = ProverTranscript::new(StdChallenger::default());
			transcript.bind_statement(yugen_proof_b2::prove::fresh_salt(), &id);
			prove_node(prover, &value_vec, &mut transcript, None);
			let proof = transcript.finalize();
			println!(
				"OUTER node1 a={cap} lift={lift} rate 1/{}: prove {:.2}s wall, {:.2} core-seconds, proof {} bytes, {} public words ({} bytes); {} MB resident after",
				1 << outer_rate, t.elapsed().as_secs_f64(), cpu() - c, proof.len(), inout.len(), 8 * inout.len(), rss()
			);
			drop(value_vec);
			// The node's work for this proof as a final proof.
			let whole = layout.system(&main_cs, &slot_cs, true);
			let verifier = yugen_proof_b2::params::Row::of_build(outer_rate).verifier_deferring_wiring(whole);
			let stamped1 = stamp::StampedWiring::new(&layout, &main_cs, &slot_cs);
			for threads in [1, 4] {
				let pool = binius_utils::rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
				let mut best = [f64::MAX; 4];
				for _ in 0..5 {
					let t = Instant::now();
					let mut transcript = VerifierTranscript::new(StdChallenger::default(), proof.clone());
					transcript.bind_statement(&id).expect("a proof opens with its proof salt");
					let parts = pool.install(|| wiring::verify_with(&verifier, &inout, &mut transcript, |vals| stamped1.call(vals))).unwrap();
					transcript.finalize().unwrap();
					let t_claims = Instant::now();
					let claims = node::carried_claims(&kind, &inout);
					let t_leaf = pool.install(|| { for (claim, family) in claims[..4].iter().zip(&families) { assert!(claim.holds(family)); } t_claims.elapsed().as_secs_f64() });
					let t0 = Instant::now();
					pool.install(|| assert!(stamped0.call(&claims[4].point) == claims[4].value, "the level-0 wiring claim"));
					let level0_claim = t0.elapsed().as_secs_f64();
					let total = t.elapsed().as_secs_f64();
					if total < best[3] { best = [parts[1], t_leaf, level0_claim, total]; }
				}
				println!("VERIFY node1 a={cap} as a final proof, {threads} thread(s): {:.1} ms, of which own wiring {:.1}, four leaf claims {:.1}, level-0 wiring claim {:.1}", best[3] * 1e3, best[0] * 1e3, best[1] * 1e3, best[2] * 1e3);
			}
			let mut bad = inout.clone();
			let last = bad.len() - 1;
			bad[last] = Word(bad[last].0 ^ 1);
			let claims = node::carried_claims(&kind, &bad);
			assert!(stamped0.call(&claims[4].point) != claims[4].value);
			println!("VERIFY refused: a changed level-0 claim word");
		}
		// The general mode (levels 1 to 3). The chain is `<k0> <a1> .. `: a sub-bundle of k0
		// leaves, then merges of a1, a2, .. copies of the node below.
		//
		// recbench lslot <L> <dir> <log_inv_rate> <k0> <a1> .. <a(L-1)>: builds and compiles
		// the slot of level L, the circuit that verifies one level-(L-1) node proof of the
		// chain; writes <dir>/gslot<L>.cs and, from the child's proof, <dir>/gslot<L>.wit.
		"lslot" => {
			use binius_utils::SerializeBytes;
			let l: usize = a[2].parse().unwrap();
			let dir = &a[3];
			let rate: usize = a[4].parse().unwrap();
			let caps = a[5..].iter().map(|c| c.parse().unwrap()).collect::<Vec<usize>>();
			assert!((1..=3).contains(&l) && caps.len() == l, "lslot <L> <dir> <rate> <k0> .. <a(L-1)>");
			let mut lower = None;
			let mut child = None;
			for j in 0..l {
				let level = chain_level(dir, rate, &caps, j, lower.as_ref());
				// The level above the child does not exist yet: its kind is not needed here.
				let n_vars = if j + 1 < l { wiring_n_vars(dir, j, &level) } else { 0 };
				lower = Some((level.kind.clone(), n_vars, level.cells));
				child = Some(level);
			}
			let child = child.unwrap();
			let (verifier, child_id) = {
				let whole = child.layout.system(&child.main_cs, &child.slot_cs, true);
				(yugen_proof_b2::params::Row::of_build(rate).verifier_deferring_wiring(whole), child.id.clone())
			};
			drop(child);
			println!("CHILD verifier of level {} (no wiring matrix) set up, {} MB", l - 1, rss());
			let (t, c) = (Instant::now(), cpu());
			let shared = std::rc::Rc::new(binius_recursion::Shared::new());
			binius_iop::basefold::channel::opening_census::take();
			let recording = binius_recursion::PlainRecording::record(std::rc::Rc::clone(&shared), &verifier, Some(&child_id)).unwrap();
			// BR-5 on a merge slot: the recorded verifier of a node proof opens once, over the
			// node proof's one commitment.
			let census = binius_iop::basefold::channel::opening_census::take();
			println!("BR-5 level-{l} slot: batched openings recorded {census:?}");
			assert!(census.len() == 1 && census[0].0 == 1, "one opening a recorded node verification");
			let statement = recording.statement_wires();
			let public = {
				let b = shared.builder().subcircuit("statement");
				statement.iter().enumerate().map(|(i, &word)| { let public = b.add_inout(); b.assert_eq(format!("{i}"), word, public); public }).collect::<Vec<_>>()
			};
			drop(shared);
			let (slot, shared) = recording.finish();
			let recorded = binius_recursion::build_shared(shared);
			println!("BUILD level-{l} slot circuit {:.2}s wall {:.2}s cpu, {} MB", t.elapsed().as_secs_f64(), cpu() - c, rss());
			stat(&format!("level-{l} slot (verifier of a level-{} node proof, wiring claim deferred)", l - 1), &recorded.circuit);
			let mut bytes = Vec::new();
			recorded.circuit.constraint_system().serialize(&mut bytes).unwrap();
			std::fs::write(slot_path(dir, l), &bytes).unwrap();
			println!("SLOT constraint system {} bytes; {} claim words after the child's {} public words", bytes.len(), slot.n_deferred_words(), public.len());
			drop(bytes);
			let from = node_path(dir, l - 1, &caps);
			let child_inout = read_words(&format!("{from}.inout"));
			let proof = std::fs::read(format!("{from}.proof")).unwrap();
			let fill = |inout: &[Word], proof: Vec<u8>| {
				let mut filler = recorded.circuit.new_witness_filler();
				for (&wire, &word) in public.iter().zip(inout) { filler[wire] = word; }
				slot.fill(&verifier, Some(&child_id), &recorded.inputs, &mut filler, inout, proof)?;
				recorded.circuit.populate_wire_witness(&mut filler).map_err(binius_recursion::Error::Unsatisfied)?;
				Ok::<_, binius_recursion::Error>(filler.into_value_vec())
			};
			let values = fill(&child_inout, proof.clone()).unwrap();
			println!("WITNESS level-{l} slot: {} MB", rss());
			let mut bad = child_inout.clone();
			bad[7] = Word(bad[7].0 ^ 1);
			assert!(fill(&bad, proof.clone()).is_err(), "a changed carried claim");
			let mut bad_proof = proof.clone();
			bad_proof[9] ^= 1;
			assert!(fill(&child_inout, bad_proof).is_err(), "a changed child proof");
			println!("REFUSED by the slot: a changed carried claim of the child, a changed child proof");
			write_words(&format!("{dir}/gslot{l}.wit"), [Word::from_u64(values.inout().len() as u64)].into_iter().chain(values.inout().iter().copied()).chain(values.non_public().iter().copied()));
		}
		// recbench qslot <L> <dir> <log_inv_rate> <k0> <a1> .. <aL>: the level-L slot (the
		// verifier of the level-(L-1) node proof of the chain) recorded with QUERY GROUPS
		// (parameters section 14): a residue and one group circuit of two queries. Counts
		// both; replays the child proof into the slot's system and checks it holds (and the
		// refusals); builds the wiring shape of a level-L node of aL such slots from one
		// group, one residue and main, checks it against the whole system's at a point,
		// times its evaluation (the final verifier's cost for this shape) and the batching
		// of 1 and 4 claims on it (the cost a child at the level above). With
		// RECBENCH_QPROVE=1 the slot's system alone is proven and verified by the pinned
		// prover and verifier.
		"qslot" => {
			use yugen_proof_b2::{batch, groups::GroupedSlot, node, phased::Shape, stamp};
			let l: usize = a[2].parse().unwrap();
			let dir = &a[3];
			let rate: usize = a[4].parse().unwrap();
			let caps = a[5..].iter().map(|c| c.parse().unwrap()).collect::<Vec<usize>>();
			assert!((1..=3).contains(&l) && caps.len() == l + 1, "qslot <L> <dir> <rate> <k0> .. <aL>");
			let mut lower = None;
			let mut child = None;
			for j in 0..l {
				let level = chain_level(dir, rate, &caps, j, lower.as_ref());
				let n_vars = wiring_n_vars(dir, j, &level);
				lower = Some((level.kind.clone(), n_vars, level.cells));
				child = Some(level);
			}
			let child = child.unwrap();
			let (child_kind, child_n_vars, _) = lower.clone().unwrap();
			// RECBENCH_QUERIES=<n>[,<cap>]: the child's proofs are taken to be made under the
			// build's row at this rate with another query count (a candidate row) and cap
			// layer. No such proof is stored: the slot is recorded and counted, not replayed.
			let custom = std::env::var("RECBENCH_QUERIES").ok().map(|v| v.split(',').map(|x| x.parse::<usize>().unwrap()).collect::<Vec<_>>());
			let row = {
				let row = yugen_proof_b2::params::Row::of_build(rate);
				match &custom {
					Some(v) => yugen_proof_b2::params::Row { n_queries: v[0] as u16, layer_cap: v.get(1).map_or(row.layer_cap, |&c| c as u8), ..row },
					None => row,
				}
			};
			// A count below the build's row is a candidate row's (list regime, m = 10): the
			// circuit's shape follows the count and the cap layer only.
			let row = if (row.n_queries as f64) * row.bits_per_query() < row.round_centibits as f64 / 100.0 {
				// The candidate row's own need (calculator revision 9), where it has one.
				let round_centibits = if matches!(rate, 3 | 4) { yugen_proof_b2::params::JOHNSON_ROUND_CENTIBITS[rate - 3] } else { row.round_centibits };
				yugen_proof_b2::params::Row { level: yugen_proof_b2::params::Level::Cat1Johnson, proximity_m: 10, round_centibits, ..row }
			} else {
				row
			};
			println!("QROW rate 1/{}: {} queries, cap layer {}{}", 1 << rate, row.n_queries, row.layer_cap, if custom.is_some() { " (counted, not replayed)" } else { "" });
			let (verifier, child_id, child_constants) = {
				let whole = child.layout.system(&child.main_cs, &child.slot_cs, true);
				let constants = whole.constants.iter().map(|word| word.as_u64()).collect::<std::collections::BTreeSet<u64>>();
				(row.verifier_deferring_wiring(whole), child.id.clone(), constants)
			};
			drop(child);
			{
				let f = verifier.iop_compiler().fri_params();
				println!("BR-4 node shape at rate 1/{}: {} queries, log_terminal_dim {}, fold arities {:?}, index bits {}", 1 << rate, f.n_test_queries(), f.n_final_challenges(), f.fold_arities(), f.index_bits());
				assert!(f.n_final_challenges() >= 1, "the terminal dimension is at least 2 (referee condition C-4)");
			}
			let (t, c) = (Instant::now(), cpu());
			let shared = std::rc::Rc::new(binius_recursion::Shared::new());
			binius_iop::basefold::channel::opening_census::take();
			let unit: usize = std::env::var("RECBENCH_UNIT").ok().map_or(yugen_proof_b2::groups::default_unit(&row, false), |u| u.parse().unwrap());
			let mut recording = binius_recursion::PlainRecording::record_with(std::rc::Rc::clone(&shared), &verifier, Some(&child_id), Some(unit)).unwrap();
			// BR-5 on a slot with query groups (referee condition C-6 (c)): the recorded
			// verifier opens once, over the node proof's one commitment; the one terminal
			// vector is received there and its first coset is what every group reads.
			let census = binius_iop::basefold::channel::opening_census::take();
			println!("BR-5 level-{l} slot with query groups: batched openings recorded {census:?}");
			assert!(census.len() == 1 && census[0].0 == 1, "one opening a recorded node verification");
			let groups = recording.take_query_groups().expect("the query phase is recorded as groups");
			let statement = recording.statement_wires();
			let public = {
				let b = shared.builder().subcircuit("statement");
				statement.iter().enumerate().map(|(i, &word)| { let public = b.add_inout(); b.assert_eq(format!("{i}"), word, public); public }).collect::<Vec<_>>()
			};
			drop(shared);
			let (slot, shared) = recording.finish();
			let recorded = binius_recursion::build_shared(shared);
			println!("QBUILD level-{l} slot with query groups: {:.2}s wall {:.2}s cpu, {} MB", t.elapsed().as_secs_f64(), cpu() - c, rss());
			stat(&format!("level-{l} residue (transcript, sumchecks, cap layers, terminal codeword)"), &recorded.circuit);
			stat(&format!("level-{l} query group ({unit} queries)"), &groups.recorded.circuit);
			let residue_cs = recorded.circuit.constraint_system().clone();
			let group_cs = groups.recorded.circuit.constraint_system().clone();
			let grouped = GroupedSlot::new(&recorded.circuit, groups);
			let terms_of = |cs: &Cs| stamp::plain_pieces(cs).iter().map(|piece| piece.terms.len()).sum::<usize>();
			{
				// The shared constant table (parameters section 16.5): the slot's constants
				// that are not the verified system's. The table closes when this set does
				// not depend on the verified system's constants: its digest is printed.
				use digest::Digest;
				let own = grouped.cs.constants.iter().map(|word| word.as_u64()).collect::<std::collections::BTreeSet<u64>>();
				let base = own.difference(&child_constants).copied().collect::<Vec<u64>>();
				let digest = <<StdHashSuite as binius_hash::HashSuite>::LeafHash as Digest>::digest(base.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>());
				if let Ok(path) = std::env::var("RECBENCH_QCONST_DUMP") {
					std::fs::write(path, base.iter().map(|w| format!("{w:016x}\n")).collect::<String>()).unwrap();
				}
				println!(
					"QCONST level-{l} slot: {} constants; the verified system has {}, of which the slot holds {}; the slot's others: {} (digest {})",
					own.len(), child_constants.len(), own.intersection(&child_constants).count(), base.len(), hex::encode(&digest[..8])
				);
			}
			println!(
				"QSLOT level-{l}: {} queries in {} groups; shared words {}; group block 2^{} words, rows 2^{:?}; slot AND {} BMUL {} ZERO {} words {} (inout {}); terms: group {} residue {}",
				grouped.groups.n_queries, grouped.groups.n_groups(), grouped.groups.shared_wires.len(), grouped.layout.log_block, grouped.layout.log_rows,
				grouped.cs.and_constraints.len(), grouped.cs.bmul_constraints.len(), grouped.cs.zero_constraints.len(), grouped.cs.n_private, grouped.cs.n_inout,
				terms_of(&group_cs), terms_of(&residue_cs)
			);
			if custom.is_some() {
				let pad = |n: usize| n.max(1).next_power_of_two();
				let (g, r) = (&group_cs, &residue_cs);
				let n = grouped.groups.n_groups();
				println!(
					"QCOUNT rate 1/{} {} queries cap {} unit {unit}: residue AND {} BMUL {} words {}; group AND {} (pad {}) BMUL {} (pad {}) words {} (pad {}); slot AND {} (2^{}) BMUL {} (2^{}) words {} (2^{}); terms group {} residue {}",
					1 << rate, row.n_queries, row.layer_cap, r.and_constraints.len(), r.bmul_constraints.len(), r.n_private,
					g.and_constraints.len(), pad(g.and_constraints.len()), g.bmul_constraints.len(), pad(g.bmul_constraints.len()), g.n_private + unit, pad(g.n_private + unit),
					grouped.cs.and_constraints.len(), pad(grouped.cs.and_constraints.len()).trailing_zeros(), grouped.cs.bmul_constraints.len(), pad(grouped.cs.bmul_constraints.len()).trailing_zeros(),
					grouped.cs.n_private + grouped.cs.n_inout, pad(grouped.cs.n_private + grouped.cs.n_inout).trailing_zeros(), terms_of(g), terms_of(r)
				);
				let _ = n;
				return;
			}
			let from = node_path(dir, l - 1, &caps);
			let child_inout = read_words(&format!("{from}.inout"));
			let proof = std::fs::read(format!("{from}.proof")).unwrap();
			let fill = |inout: &[Word], proof: Vec<u8>| {
				let mut filler = recorded.circuit.new_witness_filler();
				for (&wire, &word) in public.iter().zip(inout) { filler[wire] = word; }
				let kept = slot.fill_groups(&verifier, Some(&child_id), &recorded.inputs, &mut filler, inout, proof, unit)?;
				recorded.circuit.populate_wire_witness(&mut filler).map_err(binius_recursion::Error::Unsatisfied)?;
				grouped.values(filler, &kept)
			};
			let (t, c) = (Instant::now(), cpu());
			let values = fill(&child_inout, proof.clone()).unwrap();
			println!("QWITNESS level-{l} slot (residue replay and {} group witnesses): {:.2}s wall, {:.2} core-seconds, {} MB", grouped.groups.n_groups(), t.elapsed().as_secs_f64(), cpu() - c, rss());
			grouped.cs.verify(&values).unwrap();
			let mut bad = child_inout.clone();
			bad[7] = Word(bad[7].0 ^ 1);
			assert!(fill(&bad, proof.clone()).is_err(), "a changed carried claim");
			let mut bad_proof = proof.clone();
			bad_proof[9] ^= 1;
			assert!(fill(&child_inout, bad_proof).is_err(), "a changed child proof");
			let mut bad_proof = proof.clone();
			let at = bad_proof.len() * 2 / 3;
			bad_proof[at] ^= 1;
			assert!(fill(&child_inout, bad_proof).is_err(), "a changed opening");
			println!("QSLOT holds on the replayed child proof; REFUSED: a changed carried claim, a changed proof byte, a changed opening byte");
			drop(verifier);
			// The slot's files for the level above (`lnode` with RECBENCH_GROUPED=1): its
			// system, its parts, and its witness on the stored child proof.
			write_grouped(&slot_stem(dir, l), &residue_cs, &group_cs, &grouped);
			write_words(&format!("{dir}/gslot{l}.wit"), std::iter::once(Word::from_u64(values.inout().len() as u64)).chain(values.inout().iter().copied()).chain(values.non_public().iter().copied()));
			if std::env::var_os("RECBENCH_QWRITE_ONLY").is_some() {
				return;
			}
			// The level-L node of aL such slots: its wiring shape from one group, one residue, main.
			let cap = caps[l];
			let kind = node::SlotKind::Node { carried: child_kind.groups(), own: node::GroupSpec { kind: node::GroupKind::Wiring, n_vars: child_n_vars } };
			assert_eq!(grouped.cs.n_inout, kind.n_inout(), "the slot has the kind's public words");
			let main = node::NodeMain::build(node::Statement::Merge, 0, cap, kind);
			let main_cs = main.recorded.circuit.constraint_system().clone();
			let outer_layout = stamp::Layout::with_shared(&main_cs, &grouped.cs, cap, &main.links(), &[], true);
			let (t, c) = (Instant::now(), cpu());
			let shape = outer_layout.shape_of(&main_cs, &grouped.cs, outer_layout.pieces(&main_cs, grouped.pieces(&residue_cs)));
			println!(
				"QSHAPE level-{l} node a={cap}: built {:.2}s wall {:.2} core-seconds; {} variables (words 2^{}, rows 2^{}); terms read {} = group {} + residue {} + main {}; block 2^{} words, rows 2^{:?}; main rows AND {} BMUL {} ZERO {}",
				t.elapsed().as_secs_f64(), cpu() - c, shape.n_vars(), shape.log_words, shape.log_rows, shape.n_terms(), terms_of(&group_cs), terms_of(&residue_cs), terms_of(&main_cs),
				outer_layout.log_block, outer_layout.log_rows, main_cs.and_constraints.len(), main_cs.bmul_constraints.len(), main_cs.zero_constraints.len()
			);
			let mut rng = rand::rngs::StdRng::seed_from_u64(14);
			let random = |rng: &mut rand::rngs::StdRng| (0..shape.n_vars()).map(|_| <binius_verifier::config::B128 as binius_field::Random>::random(&mut *rng)).collect::<Vec<_>>();
			if std::env::var_os("RECBENCH_QCHECK").is_some() {
				let whole = outer_layout.system(&main_cs, &grouped.cs, true);
				let plain = Shape::of_system(&whole);
				let point = random(&mut rng);
				assert!(shape.evaluate(&point) == plain.evaluate(&point), "the nested shape is the whole system's wiring");
				println!("QCHECK the nested shape equals the whole system's wiring at a random point ({} terms against {})", shape.n_terms(), plain.n_terms());
			}
			let mut times = Vec::new();
			let points = (0..5).map(|_| random(&mut rng)).collect::<Vec<_>>();
			let mut vals = Vec::new();
			for point in &points {
				let t = Instant::now();
				vals.push(shape.evaluate(point));
				times.push(t.elapsed().as_secs_f64() * 1e3);
			}
			println!("QEVAL level-{l} node shape, {} threads: {:.1} ms best of {:?}", std::env::var("RAYON_NUM_THREADS").unwrap_or_default(), times.iter().cloned().fold(f64::MAX, f64::min), times);
			let family = batch::Family::of_shape(shape);
			for n_claims in [1usize, 4] {
				let claims = points.iter().zip(&vals).take(n_claims).map(|(point, &value)| batch::Claim { point: point.clone(), weights: vec![<binius_verifier::config::B128 as binius_field::Field>::ONE], value }).collect::<Vec<_>>();
				let (t, c) = (Instant::now(), cpu());
				let mut channel = VerifierTranscript::new(StdChallenger::default(), Vec::new());
				let reduced = batch::reduce_native(&mut channel, &family, &claims).unwrap();
				let (wall, core) = (t.elapsed().as_secs_f64(), cpu() - c);
				assert!(family.evaluate(&reduced.point) == vec![reduced.value]);
				println!("QBATCH level-{l} node shape, {n_claims} claims: {wall:.3}s wall, {core:.3} core-seconds ({:.3} a claim)", core / n_claims as f64);
			}
			if std::env::var_os("RECBENCH_QPROVE").is_some() {
				outer(&format!("level-{l} slot with query groups, proven alone"), grouped.cs.clone(), &values, rate, b"qslot");
			}
		}
		// recbench qleaf <dir> <leaf log_inv_rate> [n]: the leaf slot (the verifier of a
		// zero-knowledge leaf proof) recorded with query groups (VENDOR.md change 43): counts;
		// then, for n stored leaf proofs <dir>/leaf-<rate>-<i>.bin, the replay, the check of the
		// slot's whole system and the refusals. RECBENCH_QUERIES=<n>[,<cap>] counts the slot
		// for another query count and cap layer of the row (not replayed). RECBENCH_UNIT=<u>.
		"qleaf" => {
			use yugen_proof_b2::{groups::GroupedSlot, stamp};
			let dir = &a[2];
			let rate: usize = a[3].parse().unwrap();
			let n: usize = a.get(4).map_or(0, |n| n.parse().unwrap());
			let custom = std::env::var("RECBENCH_QUERIES").ok().map(|v| v.split(',').map(|x| x.parse::<usize>().unwrap()).collect::<Vec<_>>());
			let row = {
				let row = yugen_proof_b2::params::Row::of_build(rate);
				match &custom {
					Some(v) => yugen_proof_b2::params::Row { n_queries: v[0] as u16, layer_cap: v.get(1).map_or(row.layer_cap, |&c| c as u8), ..row },
					None => row,
				}
			};
			// A count below the build's row is a candidate row's (list regime, m = 10): the
			// circuit's shape follows the count and the cap layer only.
			let row = if (row.n_queries as f64) * row.bits_per_query() < row.round_centibits as f64 / 100.0 {
				// The candidate row's own need (calculator revision 9), where it has one.
				let round_centibits = if matches!(rate, 3 | 4) { yugen_proof_b2::params::JOHNSON_ROUND_CENTIBITS[rate - 3] } else { row.round_centibits };
				yugen_proof_b2::params::Row { level: yugen_proof_b2::params::Level::Cat1Johnson, proximity_m: 10, round_centibits, ..row }
			} else {
				row
			};
			let unit: usize = std::env::var("RECBENCH_UNIT").ok().map_or(yugen_proof_b2::groups::default_unit(&row, true), |u| u.parse().unwrap());
			println!("QROW leaf rate 1/{}: {} queries, cap layer {}, unit {unit}{}", 1 << rate, row.n_queries, row.layer_cap, if custom.is_some() { " (counted, not replayed)" } else { "" });
			let (verifier, id) = {
				let st = statement::build(None);
				let cs = st.circuit.constraint_system();
				let verifier = row.zk_verifier(cs.clone(), true);
				let mut id = yugen_proof_b2::prove::StatementId::new(WALLET_MODE0, cs, rate, true);
				id.wrapper_derives_public = true;
				(verifier, id.bytes())
			};
			if std::env::var_os("RECBENCH_SINGLE").is_some() {
				// The same slot as one circuit (no groups), for the comparison: counted only.
				let shared = std::rc::Rc::new(binius_recursion::Shared::new());
				let recording = binius_recursion::ZkRecording::record(shared, &verifier, Some(&id), Discharge::Deferred).unwrap();
				let (_, _, shared) = recording.finish(true);
				let recorded = binius_recursion::build_shared(shared);
				stat(&format!("leaf slot as a single circuit, {} queries, cap {}", row.n_queries, row.layer_cap), &recorded.circuit);
				return;
			}
			let (t, c) = (Instant::now(), cpu());
			let shared = std::rc::Rc::new(binius_recursion::Shared::new());
			binius_iop::basefold::channel::opening_census::take();
			let mut recording = binius_recursion::ZkRecording::record_with(std::rc::Rc::clone(&shared), &verifier, Some(&id), Discharge::Deferred, Some(unit)).unwrap();
			let census = binius_iop::basefold::channel::opening_census::take();
			println!("BR-5 leaf slot with query groups: batched openings recorded {census:?}");
			assert!(census.len() == 1, "one batched opening a recorded leaf verification");
			let groups = recording.take_query_groups().expect("the query phase is recorded as groups");
			drop(shared);
			let (slot, statement, shared) = recording.finish(true);
			let recorded = binius_recursion::build_shared(shared);
			println!("QBUILD leaf slot with query groups: {:.2}s wall {:.2}s cpu, {} MB", t.elapsed().as_secs_f64(), cpu() - c, rss());
			stat("leaf residue (transcript, both verifiers' sumchecks, cap layers, terminal codeword)", &recorded.circuit);
			stat(&format!("leaf query group ({unit} queries)"), &groups.recorded.circuit);
			let residue_cs = recorded.circuit.constraint_system().clone();
			let group_cs = groups.recorded.circuit.constraint_system().clone();
			let grouped = GroupedSlot::new(&recorded.circuit, groups);
			let terms_of = |cs: &Cs| stamp::plain_pieces(cs).iter().map(|piece| piece.terms.len()).sum::<usize>();
			let pad = |n: usize| n.max(1).next_power_of_two();
			let (g, r) = (&group_cs, &residue_cs);
			println!(
				"QCOUNT leaf rate 1/{} {} queries cap {} unit {unit}: {} groups; residue AND {} BMUL {} words {}; group AND {} (pad {}) BMUL {} (pad {}) words {} (pad {}); slot AND {} (2^{}) BMUL {} (2^{}) ZERO {} words {} (2^{}), inout {}; terms group {} residue {}",
				1 << rate, row.n_queries, row.layer_cap, grouped.groups.n_groups(), r.and_constraints.len(), r.bmul_constraints.len(), r.n_private,
				g.and_constraints.len(), pad(g.and_constraints.len()), g.bmul_constraints.len(), pad(g.bmul_constraints.len()), g.n_private + g.n_inout, pad(g.n_private + g.n_inout),
				grouped.cs.and_constraints.len(), pad(grouped.cs.and_constraints.len()).trailing_zeros(), grouped.cs.bmul_constraints.len(), pad(grouped.cs.bmul_constraints.len()).trailing_zeros(),
				grouped.cs.zero_constraints.len(), grouped.cs.n_private + grouped.cs.n_inout, pad(grouped.cs.n_private + grouped.cs.n_inout).trailing_zeros(), grouped.cs.n_inout, terms_of(g), terms_of(r)
			);
			{
				// The level-0 node of K such slots as a reader of its wiring shape sees it: one
				// group, the leaf residue, main (K = RECBENCH_K0, default 1).
				use yugen_proof_b2::{node, phased::Shape};
				let k: usize = std::env::var("RECBENCH_K0").ok().map_or(1, |k| k.parse().unwrap());
				let (n_inner, n_r_x, n_point) = slot.claim_layout().unwrap();
				let kind = node::SlotKind::Leaf(node::LeafLayout { n_inner_vars: n_inner, n_r_x, n_point });
				assert_eq!(grouped.cs.n_inout, kind.n_inout(), "the slot has the leaf kind's public words");
				let main = node::NodeMain::build(node::Statement::SubBundle, 0, k, kind);
				let main_cs = main.recorded.circuit.constraint_system().clone();
				let outer = stamp::Layout::with_shared(&main_cs, &grouped.cs, k, &main.links(), &[], true);
				let shape: Shape = outer.shape_of(&main_cs, &grouped.cs, outer.pieces(&main_cs, grouped.pieces(&residue_cs)));
				println!(
					"QSHAPE level-0 node k={k}: {} variables (words 2^{}, rows 2^{}); terms read {} = group {} + residue {} + main {}; main rows AND {} BMUL {} ZERO {}",
					shape.n_vars(), shape.log_words, shape.log_rows, shape.n_terms(), terms_of(g), terms_of(r), terms_of(&main_cs),
					main_cs.and_constraints.len(), main_cs.bmul_constraints.len(), main_cs.zero_constraints.len()
				);
				let mut rng = rand::rngs::StdRng::seed_from_u64(15);
				let mut times = Vec::new();
				for _ in 0..5 {
					let point = (0..shape.n_vars()).map(|_| <binius_verifier::config::B128 as binius_field::Random>::random(&mut rng)).collect::<Vec<_>>();
					let t = Instant::now();
					std::hint::black_box(shape.evaluate(&point));
					times.push(t.elapsed().as_secs_f64() * 1e3);
				}
				println!("QEVAL level-0 node shape, {} threads: {:.1} ms best of {:?}", std::env::var("RAYON_NUM_THREADS").unwrap_or_default(), times.iter().cloned().fold(f64::MAX, f64::min), times);
			}
			if custom.is_some() || n == 0 {
				return;
			}
			{
				write_grouped(&slot_stem(dir, 0), &residue_cs, &group_cs, &grouped);
				let (n_inner, n_r_x, n_point) = slot.claim_layout().unwrap();
				let meta = [n_inner, n_r_x, n_point[0], n_point[1], n_point[2]];
				std::fs::write(format!("{dir}/slot.meta"), meta.iter().flat_map(|&v| (v as u64).to_le_bytes()).collect::<Vec<u8>>()).unwrap();
				println!("SLOT meta written: {dir}/slot.meta");
			}
			let names = ["valid-shape-1", "valid-shape-0", "valid-shape-2", "valid-shape-3"];
			for i in 0..n {
				let public = words(&vector(names[i % names.len()]).0);
				let proof = std::fs::read(format!("{dir}/leaf-{rate}-{i}.bin")).unwrap();
				let fill = |inout: &[Word], proof: Vec<u8>| {
					let mut filler = recorded.circuit.new_witness_filler();
					for (&wire, &word) in statement.iter().zip(inout) { filler[wire] = word; }
					let kept = slot.fill_groups(&verifier, Some(&id), &recorded.inputs, &mut filler, inout, proof, unit)?;
					recorded.circuit.populate_wire_witness(&mut filler).map_err(binius_recursion::Error::Unsatisfied)?;
					grouped.values(filler, &kept)
				};
				let t = Instant::now();
				let values = fill(&public, proof.clone()).unwrap();
				grouped.cs.verify(&values).unwrap();
				println!("QWITNESS leaf slot {i} (residue replay and {} group witnesses): {:.2}s, {} MB; the slot's system holds", grouped.groups.n_groups(), t.elapsed().as_secs_f64(), rss());
				// The slot's witness in the format of `recbench slot`, for `node0` (with
				// RECBENCH_GROUPED=1) and the levels above.
				let mut out = Vec::with_capacity(8 * (1 + values.inout().len() + values.non_public().len()));
				out.extend_from_slice(&(values.inout().len() as u64).to_le_bytes());
				for word in values.inout().iter().chain(values.non_public()) {
					out.extend_from_slice(&word.as_u64().to_le_bytes());
				}
				std::fs::write(format!("{dir}/slot-{i}.wit"), out).unwrap();
				if i == 0 {
					let mut bad = public.clone();
					bad[3] = Word(bad[3].0 ^ 1);
					assert!(fill(&bad, proof.clone()).is_err(), "a changed statement word");
					let mut bad_proof = proof.clone();
					bad_proof[9] ^= 1;
					assert!(fill(&public, bad_proof).is_err(), "a changed proof byte");
					let mut bad_proof = proof.clone();
					let at = bad_proof.len() * 2 / 3;
					bad_proof[at] ^= 1;
					assert!(fill(&public, bad_proof).is_err(), "a changed opening");
					println!("QSLOT leaf: REFUSED a changed statement word, a changed proof byte, a changed opening byte");
				}
			}
		}
		// recbench lnode <L> <dir> <log_inv_rate> <k0> <a1> .. <aL>: the level-L node, a merge
		// of aL copies of the level-(L-1) node of the chain, over the slot of `lslot`. Proves
		// it, verifies the proof natively as a final proof (its own wiring claim from one slot
		// and main, then every carried claim, one table at a time), checks the refusals, and
		// writes <dir>/g<L>.{proof,inout}.
		"lnode" => {
			use yugen_proof_b2::{node, stamp, wiring};
			let l: usize = a[2].parse().unwrap();
			let dir = &a[3];
			let rate: usize = a[4].parse().unwrap();
			let caps = a[5..].iter().map(|c| c.parse().unwrap()).collect::<Vec<usize>>();
			assert!((1..=3).contains(&l) && caps.len() == l + 1, "lnode <L> <dir> <rate> <k0> .. <aL>");
			let cap = caps[l];
			let leaf = leaf_layout(dir);
			let mut families = leaf_families(&leaf);
			let mut lower = None;
			for j in 0..l {
				let (t, c) = (Instant::now(), cpu());
				let level = chain_level(dir, rate, &caps, j, lower.as_ref());
				let (t1, c1) = (t.elapsed().as_secs_f64(), cpu() - c);
				// The phased prover's shape (parameters section 13); RECBENCH_BATCH_OLD keeps the
				// chunked prover's family, for the comparison.
				let family = if std::env::var("RECBENCH_BATCH_OLD").is_ok() {
					level.layout.family(&level.main_cs, &level.slot_cs)
				} else {
					yugen_proof_b2::batch::Family::of_shape(level_shape(dir, j, &level))
				};
				println!("BATCHPROF level {j}: slot system read and main built {t1:.2} s wall, {c1:.2} core-seconds; family built {:.2} s wall, {:.2} core-seconds", t.elapsed().as_secs_f64() - t1, cpu() - c - c1);
				std::fs::write(format!("{dir}/nvars-{j}"), family.n_vars.to_string()).unwrap();
				lower = Some((level.kind.clone(), family.n_vars, level.cells));
				families.push(family);
			}
			let child = lower.as_ref().unwrap().2;
			let level = chain_level(dir, rate, &caps, l, lower.as_ref());
			println!("BATCH families: terms {:?}, variables {:?}; {} MB", families.iter().map(yugen_proof_b2::batch::Family::n_terms).collect::<Vec<_>>(), families.iter().map(|f| f.n_vars).collect::<Vec<_>>(), rss());
			let file = read_words(&format!("{dir}/gslot{l}.wit"));
			let n_inout = file[0].as_u64() as usize;
			let (slot_inout, slot_private) = file[1..].split_at(n_inout);
			assert_eq!(bundle::digest_of_words(&slot_inout[..4]), child.digest(0), "the child proof is for the digest of these cells");
			let children = vec![child; cap];
			let inputs = node::Inputs::Merge { k: cap, children: &children };
			let slot_inouts = vec![slot_inout; cap];
			let family_refs = families.iter().collect::<Vec<_>>();
			let (t, c) = (Instant::now(), cpu());
			if std::env::var("RECBENCH_BATCH_PROFILE").is_ok() { yugen_proof_b2::batch::profile::enable(); }
			let (main_values, digest) = level.main.witness(&slot_inouts, &family_refs, &inputs).unwrap();
			println!("BATCH main witness with {} batching sumchecks over {cap} slots: {:.2}s wall, {:.2} core-seconds, {} MB", families.len(), t.elapsed().as_secs_f64(), cpu() - c, rss());
			for (label, wall, cpu) in yugen_proof_b2::batch::profile::take() { println!("BATCHPROF {label}: {wall:.3} s wall, {cpu:.3} core-seconds"); }
			if std::env::var("RECBENCH_BATCH_ONLY").is_ok() { return; }
			// The whole system is the outer prover's: built after the batching, which reads the
			// lower levels' shapes only.
			let whole = level.layout.system(&level.main_cs, &level.slot_cs, true);
			println!(
				"BUILD level-{l} node a={cap}: {} MB; main circuit rows AND {} BMUL {} ZERO {}; whole AND {} BMUL {} ZERO {}; public words {}",
				rss(), level.main_cs.and_constraints.len(), level.main_cs.bmul_constraints.len(), level.main_cs.zero_constraints.len(),
				whole.and_constraints.len(), whole.bmul_constraints.len(), whole.zero_constraints.len(), whole.n_inout
			);
			assert_eq!(digest, level.cells.digest(0), "the public digest is the statement's");
			{
				let mut wrong = children.clone();
				wrong[0].proofs += 1;
				assert!(level.main.witness(&slot_inouts, &family_refs, &node::Inputs::Merge { k: cap, children: &wrong }).is_err());
				let mut wrong = children.clone();
				wrong[0].depth += 1;
				assert!(level.main.witness(&slot_inouts, &family_refs, &node::Inputs::Merge { k: cap, children: &wrong }).is_err());
				let mut bad = slot_inout.to_vec();
				let last = bad.len() - 1;
				bad[last] = Word(bad[last].0 ^ 1);
				let mut refs = slot_inouts.clone();
				refs[cap - 1] = &bad;
				assert!(level.main.witness(&refs, &family_refs, &inputs).is_err());
				println!("REFUSED by main: a changed proof-count cell, a changed depth cell, a false wiring claim of the child proof");
			}
			let value_vec = level.layout.values(&whole, &main_values, &vec![(slot_inout, slot_private); cap]);
			assert_eq!(bundle::digest_of_words(&value_vec.inout()[..4]), digest);
			let inout = value_vec.inout().to_vec();
			drop(main_values);
			// The families (every term of every lower level's slot) are the batching prover's;
			// the outer prover does not need them.
			drop(family_refs);
			drop(families);
			let (id, cells_digest) = (level.id.clone(), level.cells.digest(0));
			assert_eq!(digest, cells_digest);
			let node_keys = stamped_keys(&level.layout, &level.main_cs, &level.slot_cs);
			drop(level);
			let (t, c) = (Instant::now(), cpu());
			let verifier = yugen_proof_b2::params::Row::of_build(rate).verifier_deferring_wiring(whole);
			let prover = if std::env::var_os("RECBENCH_KEYS").is_some() {
				Prover::<OptimalPackedChallenge, StdHashSuite>::setup_without_keys(verifier).unwrap()
			} else {
				Prover::<OptimalPackedChallenge, StdHashSuite>::setup(verifier).unwrap()
			};
			println!("OUTER level-{l} setup {:.2}s wall {:.2}s cpu, {} MB", t.elapsed().as_secs_f64(), cpu() - c, rss());
			let (t, c) = (Instant::now(), cpu());
			let mut transcript = ProverTranscript::new(StdChallenger::default());
			transcript.bind_statement(yugen_proof_b2::prove::fresh_salt(), &id);
			prove_node(prover, &value_vec, &mut transcript, node_keys);
			let proof = transcript.finalize();
			println!(
				"OUTER level-{l} a={cap} rate 1/{}: prove {:.2}s wall, {:.2} core-seconds, proof {} bytes, {} public words ({} bytes); {} MB resident after",
				1 << rate, t.elapsed().as_secs_f64(), cpu() - c, proof.len(), inout.len(), 8 * inout.len(), rss()
			);
			drop((value_vec, file));
			let out = node_path(dir, l, &caps);
			std::fs::write(format!("{out}.proof"), &proof).unwrap();
			write_words(&format!("{out}.inout"), inout.iter().copied());
			println!("WROTE {out}.proof and .inout; verify with `recbench lverify`");
		}
		// recbench lverify <L> <dir> <log_inv_rate> <k0> <a1> .. <aL>: verifies the level-L node
		// proof of `lnode` natively as a final proof, in a process of its own (the tables of a
		// final verifier and the prover's families do not fit one 12 GB process at category 1):
		// the proof with its own wiring claim settled from one slot and main, BR-1, two
		// refusals, then every carried claim, the wiring tables of the levels below built one
		// at a time.
		"lverify" => {
			use yugen_proof_b2::{node, stamp, wiring};
			let l: usize = a[2].parse().unwrap();
			let dir = &a[3];
			let rate: usize = a[4].parse().unwrap();
			let caps = a[5..].iter().map(|c| c.parse().unwrap()).collect::<Vec<usize>>();
			assert!((1..=3).contains(&l) && caps.len() == l + 1, "lverify <L> <dir> <rate> <k0> .. <aL>");
			let cap = caps[l];
			let families = leaf_families(&leaf_layout(dir));
			let mut lower = None;
			let mut n_vars = Vec::new();
			for j in 0..l {
				let below = chain_level(dir, rate, &caps, j, lower.as_ref());
				n_vars.push(wiring_n_vars(dir, j, &below));
				lower = Some((below.kind.clone(), n_vars[j], below.cells));
			}
			let level = chain_level(dir, rate, &caps, l, lower.as_ref());
			let out = node_path(dir, l, &caps);
			let proof = std::fs::read(format!("{out}.proof")).unwrap();
			let inout = read_words(&format!("{out}.inout"));
			assert_eq!(bundle::digest_of_words(&inout[..4]), level.cells.digest(0), "the proof's public digest is the chain's statement");
			// Native verification as a final proof.
			binius_iop::basefold::channel::opening_census::take();
			// With query groups the verifier reads the nested shape (one group, one residue,
			// main) and needs the whole system's sizes and constants only: main at its places.
			let whole = level.layout.system(&level.main_cs, &level.slot_cs, !grouped_chain());
			let verifier = yugen_proof_b2::params::Row::of_build(rate).verifier_deferring_wiring(whole);
			let stamped = {
				let nested = grouped_chain().then(|| level_shape(dir, l, &level));
				let plain = (!grouped_chain()).then(|| stamp::StampedWiring::new(&level.layout, &level.main_cs, &level.slot_cs));
				Evaluator { nested, plain }
			};
			let t = Instant::now();
			let mut transcript = VerifierTranscript::new(StdChallenger::default(), proof.clone());
			transcript.bind_statement(&level.id).expect("a proof opens with its proof salt");
			wiring::verify_with(&verifier, &inout, &mut transcript, |vals| stamped.call(vals)).unwrap();
			transcript.finalize().unwrap();
			let own = t.elapsed().as_secs_f64();
			// BR-1 on a node proof: one batched opening, over the proof's one commitment.
			let census = binius_iop::basefold::channel::opening_census::take();
			println!("BR-1 node proof of level {l}: batched openings {:?}", census);
			assert!(census.len() == 1 && census[0].0 == 1, "one batched opening a node proof, over its one commitment");
			let mut bad = inout.clone();
			let last = bad.len() - 1;
			bad[last] = Word(bad[last].0 ^ 1);
			let mut transcript = VerifierTranscript::new(StdChallenger::default(), proof.clone());
			transcript.bind_statement(&level.id).expect("salt");
			assert!(wiring::verify_with(&verifier, &bad, &mut transcript, |vals| stamped.call(vals)).is_err());
			let mut bad_proof = proof.clone();
			let mid = bad_proof.len() / 2;
			bad_proof[mid] ^= 1;
			let mut transcript = VerifierTranscript::new(StdChallenger::default(), bad_proof);
			transcript.bind_statement(&level.id).expect("salt");
			let refused = wiring::verify_with(&verifier, &inout, &mut transcript, |vals| stamped.call(vals)).is_err() || transcript.finalize().is_err();
			assert!(refused, "a changed proof byte");
			drop((stamped, verifier));
			let claims = node::carried_claims(&level.kind, &inout);
			assert_eq!(claims.len(), 4 + l);
			let t = Instant::now();
			for (claim, family) in claims[..4].iter().zip(&families) { assert!(claim.holds(family), "a leaf claim"); }
			drop(level);
			// The wiring claims of the levels below, one table at a time.
			let mut lower = None;
			for j in 0..l {
				let below = chain_level(dir, rate, &caps, j, lower.as_ref());
				let table = Evaluator {
					nested: grouped_chain().then(|| level_shape(dir, j, &below)),
					plain: (!grouped_chain()).then(|| stamp::StampedWiring::new(&below.layout, &below.main_cs, &below.slot_cs)),
				};
				assert!(table.call(&claims[4 + j].point) == claims[4 + j].value, "the level-{j} wiring claim");
				lower = Some((below.kind.clone(), n_vars[j], below.cells));
			}
			println!("VERIFY level-{l} a={cap} as a final proof: accepted (own proof {:.1} ms, {} carried claims {:.1} ms, tables built one at a time: not a timing); REFUSED a changed claim word, a changed proof byte; {} MB", own * 1e3, claims.len(), t.elapsed().as_secs_f64() * 1e3, rss());
		}
		// recbench lfinal <L> <dir> <log_inv_rate> <k0> <a1> .. <aL>: the final verifier of the
		// level-L root of a chain with query groups (RECBENCH_GROUPED=1), timed as a whole
		// (parameters decision D-6): every table a verifier holds (the leaf families and one
		// nested shape a level) is built first and is not part of the time; then, five times,
		// the proof is verified with its own wiring claim settled from the level-L shape and
		// every carried claim is checked (four leaf claims, one wiring claim a level below).
		// L = 0 is the level-0 node of `node0`.
		"lfinal" => {
			use yugen_proof_b2::{node, wiring};
			let l: usize = a[2].parse().unwrap();
			let dir = &a[3];
			let rate: usize = a[4].parse().unwrap();
			let caps = a[5..].iter().map(|c| c.parse().unwrap()).collect::<Vec<usize>>();
			assert!(l <= 3 && caps.len() == l + 1 && grouped_chain(), "RECBENCH_GROUPED=1 lfinal <L> <dir> <rate> <k0> .. <aL>");
			let families = leaf_families(&leaf_layout(dir));
			let mut lower = None;
			let mut shapes = Vec::new();
			let mut top = None;
			for j in 0..=l {
				let level = chain_level(dir, rate, &caps, j, lower.as_ref());
				let shape = level_shape(dir, j, &level);
				let (parts, widths, copies) = shape.census();
				println!("FINAL shape of level {j}: {} terms, {} variables, {parts} parts of {widths} table widths, {copies} copies; {} MB", shape.n_terms(), shape.n_vars(), rss());
				lower = Some((level.kind.clone(), shape.n_vars(), level.cells));
				shapes.push(shape);
				if j == l {
					top = Some((level.layout.system(&level.main_cs, &level.slot_cs, false), level.id.clone(), level.kind.clone(), level.cells.digest(0)));
				}
			}
			let (main_only, id, kind, digest) = top.unwrap();
			let out = node_path(dir, l, &caps);
			let proof = std::fs::read(format!("{out}.proof")).unwrap();
			let inout = read_words(&format!("{out}.inout"));
			assert_eq!(bundle::digest_of_words(&inout[..4]), digest, "the proof's public digest is the chain's statement");
			let verifier = yugen_proof_b2::params::Row::of_build(rate).verifier_deferring_wiring(main_only);
			let verify = |inout: &[Word], proof: Vec<u8>| -> Result<[f64; 5], String> {
				let mut transcript = VerifierTranscript::new(StdChallenger::default(), proof);
				transcript.bind_statement(&id).map_err(|e| format!("{e:?}"))?;
				let [reduction, own, opening] = wiring::verify_with(&verifier, inout, &mut transcript, |vals| shapes[l].evaluate(vals))?;
				transcript.finalize().map_err(|e| format!("{e:?}"))?;
				let t1 = Instant::now();
				let claims = node::carried_claims(&kind, inout);
				assert_eq!(claims.len(), 4 + l);
				for (claim, family) in claims[..4].iter().zip(&families) {
					if !claim.holds(family) { return Err("a leaf claim".into()); }
				}
				let t2 = Instant::now();
				for j in 0..l {
					if shapes[j].evaluate(&claims[4 + j].point) != claims[4 + j].value { return Err(format!("the level-{j} wiring claim")); }
				}
				Ok([reduction, own, opening, (t2 - t1).as_secs_f64(), t2.elapsed().as_secs_f64()].map(|s| s * 1e3))
			};
			let mut runs = Vec::new();
			for _ in 0..5 {
				let t = Instant::now();
				let parts = verify(&inout, proof.clone()).unwrap();
				runs.push((t.elapsed().as_secs_f64() * 1e3, parts));
			}
			let best = runs.iter().cloned().fold((f64::MAX, [0.0; 5]), |b, r| if r.0 < b.0 { r } else { b });
			println!(
				"FINAL level-{l} root verified, {} threads, {} terms in {} shapes: {:.1} ms best of {:?} = reduction {:.1} + own wiring {:.1} + opening {:.1} + four leaf claims {:.1} + {l} wiring claims below {:.1}; proof {} bytes; {} MB",
				std::env::var("RAYON_NUM_THREADS").unwrap_or_default(), shapes.iter().map(|s| s.n_terms()).sum::<usize>(), shapes.len(), best.0,
				runs.iter().map(|r| (r.0 * 10.0).round() / 10.0).collect::<Vec<_>>(), best.1[0], best.1[1], best.1[2], best.1[3], best.1[4], proof.len(), rss()
			);
			let mut bad = inout.clone();
			let last = bad.len() - 1;
			bad[last] = Word(bad[last].0 ^ 1);
			assert!(verify(&bad, proof.clone()).is_err(), "a changed claim word");
			let mut bad = inout.clone();
			bad[5] = Word(bad[5].0 ^ 1);
			assert!(verify(&bad, proof.clone()).is_err(), "a changed carried leaf claim");
			let mut bad_proof = proof.clone();
			let mid = bad_proof.len() / 2;
			bad_proof[mid] ^= 1;
			assert!(verify(&inout, bad_proof).is_err(), "a changed proof byte");
			println!("FINAL REFUSED: a changed claim word, a changed carried leaf claim, a changed proof byte");
		}
		// recbench uplan <dir> <log_inv_rate> <k0> <a>: the plan of the one merge shape
		// (parameters section 17.2). From the leaf slot of <dir>: the variables of a wiring
		// shape, the stated sizes, and the constant table, reached by recording the merge
		// slot until its constants are all in the table; then the check that the level-0
		// system and the merge system give a verifier the same inputs. Writes upad.bin and
		// the merge slot (uslot.cs and its parts).
		"uplan" => {
			use binius_core::constraint_system::InoutSegment;
			use yugen_proof_b2::{node, stamp};
			let dir = &a[2];
			let rate: usize = a[3].parse().unwrap();
			let (k0, cap): (usize, usize) = (a[4].parse().unwrap(), a[5].parse().unwrap());
			let leaf = leaf_layout(dir);
			let (slot0_cs, slot0_digest) = load_cs(&format!("{dir}/slot.cs"));
			if std::env::var_os("RECBENCH_SEQUENTIAL").is_some() {
				std::fs::write(format!("{dir}/sequential"), b"the nodes of this chain use the sequential batching step\n").unwrap();
			}
			let pow2 = |n: usize| if n == 0 { 0 } else { n.next_power_of_two() };
			// The sizes: every operation's rows to the power of two the level-0 system
			// fills, the private words to the next multiple of 2^16. The variables of a
			// wiring shape follow from the sizes; main is built for a count and the count
			// is checked against the sizes main then gives.
			let mut n_wiring = 64;
			let (uniform, main0, main0_cs, rows, n_private) = loop {
				let uniform = node::Uniform { leaf, n_wiring };
				let main0 = u_mains(dir, k0, cap, uniform).0;
				let main0_cs = main0.recorded.circuit.constraint_system().clone();
				let natural = stamp::Layout::with_shared(&main0_cs, &slot0_cs, k0, &main0.links(), &[], true).system(&main0_cs, &slot0_cs, false);
				let mut rows = [natural.zero_constraints.len(), natural.and_constraints.len(), natural.imul_constraints.len(), natural.bmul_constraints.len()].map(pow2);
				let mut n_private = natural.n_private.next_multiple_of(1 << 16);
				// RECBENCH_PAD_LOG=r,b,p (parameters section 21): state ZERO and AND rows 2^r, BMUL
				// rows 2^b and 2^p private words, at least the natural sizes, so that the arity-2
				// node of the virtual tree is planned on one shape at its fixed point.
				if let Ok(v) = std::env::var("RECBENCH_PAD_LOG") {
					let l = v.split(',').map(|x| x.parse::<u32>().unwrap()).collect::<Vec<_>>();
					rows[0] = rows[0].max(1 << l[0]);
					rows[1] = rows[1].max(1 << l[0]);
					rows[3] = rows[3].max(1 << l[1]);
					n_private = n_private.max(1 << l[2]);
				}
				let pad = stamp::Pad { rows, n_private, constants: natural.constants.clone() };
				let sized = stamp::Layout::with_pad(&main0_cs, &slot0_cs, k0, &main0.links(), &[], true, Some(&pad)).system(&main0_cs, &slot0_cs, false);
				let n = 1 + yugen_proof_b2::wiring::LOG_TERM_BITS + sized.log_segment_words(InoutSegment::Public) + binius_verifier::reduction::log_constraint_point(&sized);
				println!("UPLAN level-0 system, main built for {n_wiring} wiring variables: natural rows ZERO {} AND {} IMUL {} BMUL {}, private words {}; stated rows {rows:?}, private words {n_private}; wiring variables {n}", natural.zero_constraints.len(), natural.and_constraints.len(), natural.imul_constraints.len(), natural.bmul_constraints.len(), natural.n_private);
				if n == n_wiring { break (uniform, main0, main0_cs, rows, n_private); }
				n_wiring = n;
			};
			let main_m = u_mains(dir, k0, cap, uniform).1;
			let main_m_cs = main_m.recorded.circuit.constraint_system().clone();
			println!("UPLAN level-0 main k={k0}: rows AND {} BMUL {} ZERO {}, private words {}", main0_cs.and_constraints.len(), main0_cs.bmul_constraints.len(), main0_cs.zero_constraints.len(), main0_cs.n_private);
			println!("UPLAN merge main a={cap}: rows AND {} BMUL {} ZERO {}, private words {}, public words {} (level-0 main: {})", main_m_cs.and_constraints.len(), main_m_cs.bmul_constraints.len(), main_m_cs.zero_constraints.len(), main_m_cs.n_private, main_m_cs.n_inout, main0_cs.n_inout);
			assert_eq!(main_m_cs.n_inout, main0_cs.n_inout, "one public layout");
			assert_eq!(main0_cs.n_inout, uniform.n_public());
			// The table: the constants of both mains and of the leaf slot, then whatever the
			// merge slot adds, until it adds nothing. Its length is stated (zeros fill it),
			// so the public length does not move while it fills.
			let mut table = Vec::<Word>::new();
			let mut seen = std::collections::HashSet::<u64>::new();
			for word in main0_cs.constants.iter().chain(&slot0_cs.constants).chain(&main_m_cs.constants) {
				if seen.insert(word.as_u64()) { table.push(*word); }
			}
			let mut length = (table.len() + 4096).next_multiple_of(1024);
			let mut round = 0;
			let (pad, uslot) = loop {
				round += 1;
				let mut constants = table.clone();
				constants.resize(length, Word::ZERO);
				let pad = stamp::Pad { rows, n_private, constants };
				let layout0 = stamp::Layout::with_pad(&main0_cs, &slot0_cs, k0, &main0.links(), &[], true, Some(&pad));
				let verifier = yugen_proof_b2::params::Row::of_build(rate).verifier_deferring_wiring(layout0.system(&main0_cs, &slot0_cs, false));
				let (t, c) = (Instant::now(), cpu());
				let uslot = u_record(&verifier, rate);
				let new = uslot.grouped.cs.constants.iter().filter(|word| !seen.contains(&word.as_u64()) && word.as_u64() != 0).copied().collect::<Vec<_>>();
				println!("UPLAN round {round}: table {} of {length} words; merge slot recorded in {:.2}s wall {:.2}s cpu, {} constants, {} not in the table; {} MB", table.len(), t.elapsed().as_secs_f64(), cpu() - c, uslot.grouped.cs.constants.len(), new.len(), rss());
				if new.is_empty() { break (pad, uslot); }
				for word in new { seen.insert(word.as_u64()); table.push(word); }
				if table.len() > length { length = table.len().next_multiple_of(256) + 256; }
				assert!(round < 6, "the constant table does not close");
			};
			stat("merge residue (transcript, sumchecks, cap layers, terminal codeword)", &uslot.recorded.circuit);
			stat(&format!("merge query group ({} queries)", uslot.unit), &uslot.grouped.groups.recorded.circuit);
			let s = &uslot.grouped.cs;
			println!(
				"USLOT merge slot: {} queries in {} groups of {}; AND {} BMUL {} ZERO {} words {} (inout {})",
				uslot.grouped.groups.n_queries, uslot.grouped.groups.n_groups(), uslot.unit, s.and_constraints.len(), s.bmul_constraints.len(), s.zero_constraints.len(), s.n_private, s.n_inout
			);
			assert_eq!(s.n_inout, uniform.n_slot_inout(), "the merge slot has the uniform slot's public words");
			// The two systems as a verifier reads them.
			let layout0 = stamp::Layout::with_pad(&main0_cs, &slot0_cs, k0, &main0.links(), &[], true, Some(&pad));
			let layout_m = stamp::Layout::with_pad(&main_m_cs, s, cap, &main_m.links(), &[], true, Some(&pad));
			let (w0, wm) = (layout0.system(&main0_cs, &slot0_cs, false), layout_m.system(&main_m_cs, s, false));
			assert!(u_verifier_inputs(&w0) == u_verifier_inputs(&wm), "the level-0 system and the merge system give a verifier the same inputs");
			let natural_m = stamp::Layout::with_shared(&main_m_cs, s, cap, &main_m.links(), &[], true).system(&main_m_cs, s, false);
			println!(
				"UPLAN merge system a={cap}: natural rows ZERO {} AND {} BMUL {}, private words {}; both systems: rows 2^{:?}, {} private words, {} public words, {} constants ({} in use): THE SAME VERIFIER INPUTS",
				natural_m.zero_constraints.len(), natural_m.and_constraints.len(), natural_m.bmul_constraints.len(), natural_m.n_private,
				u_verifier_inputs(&w0).0, w0.n_private, w0.n_inout, w0.constants.len(), table.len()
			);
			write_grouped(&format!("{dir}/uslot"), &uslot.residue_cs, &uslot.group_cs, &uslot.grouped);
			write_words(&format!("{dir}/upad.bin"), [n_wiring as u64, k0 as u64, cap as u64].into_iter().chain(pad.words()).map(Word::from_u64));
			let key0 = stamp::key_digest_padded(&slot0_digest, &main0_cs, &main0.links(), k0, true, &pad);
			let (_, slot_digest) = load_cs(&format!("{dir}/uslot.cs"));
			let key_m = stamp::key_digest_padded(&slot_digest, &main_m_cs, &main_m.links(), cap, true, &pad);
			println!("UPLAN keys: level 0 {}, merge {}; wiring variables {n_wiring}; WROTE {dir}/upad.bin and {dir}/uslot.*", hex::encode(key0), hex::encode(key_m));
		}
		// recbench unode0 <dir> <log_inv_rate>: the level-0 node in the uniform layout, at
		// the stated sizes and constants; writes unode0.{proof,inout}.
		"unode0" => {
			use yugen_proof_b2::node;
			let dir = &a[2];
			let rate: usize = a[3].parse().unwrap();
			let ctx = u_ctx(dir);
			let k = ctx.k0;
			let families = leaf_families(&ctx.uniform.leaf);
			let n_files = (0..4).take_while(|i| std::path::Path::new(&format!("{dir}/slot-{i}.wit")).exists()).count();
			let files = (0..k).map(|i| read_words(&format!("{dir}/slot-{}.wit", i % n_files))).collect::<Vec<_>>();
			let slots = files.iter().map(|file| file[1..].split_at(file[0].as_u64() as usize)).collect::<Vec<_>>();
			let slot_inouts = slots.iter().map(|(inout, _)| *inout).collect::<Vec<_>>();
			let (t, c) = (Instant::now(), cpu());
			let (main_values, digest) = ctx.main0.witness(&slot_inouts, &families.iter().collect::<Vec<_>>(), &node::Inputs::SubBundle { n: k, attr: bundle::native::unclaimed_attr() }).unwrap();
			println!("BATCH level-0 main witness with 4 batching sumchecks over {k} slots: {:.2}s wall, {:.2} core-seconds, {} MB", t.elapsed().as_secs_f64(), cpu() - c, rss());
			assert_eq!(digest, ctx.cells(dir, 0).digest(0), "the public digest is the statement's");
			drop(families);
			let whole = ctx.layout0.system(&ctx.main0_cs, &ctx.slot0_cs, true);
			println!(
				"BUILD uniform level-0 node k={k}: main rows AND {} BMUL {} ZERO {}; whole AND {} BMUL {} ZERO {} private words {}; public words {}",
				ctx.main0_cs.and_constraints.len(), ctx.main0_cs.bmul_constraints.len(), ctx.main0_cs.zero_constraints.len(),
				whole.and_constraints.len(), whole.bmul_constraints.len(), whole.zero_constraints.len(), whole.n_private, whole.n_inout
			);
			let value_vec = ctx.layout0.values(&whole, &main_values, &slots);
			drop(main_values);
			u_prove(&format!("uniform level-0 k={k}"), &ctx.layout0, &ctx.main0_cs, &ctx.slot0_cs, whole, &value_vec, rate, &u_id(ctx.key0, rate), &format!("{dir}/unode0"));
		}
		// recbench uwit <dir> <log_inv_rate> <l>: the merge slot's witness on the proof of
		// level l - 1 (the level-0 node for l = 1, kind 0; a merge node above, kind 1), with
		// the refusals; writes uslot-<l>.wit.
		"uwit" => {
			use binius_utils::SerializeBytes;
			use digest::Digest;
			let dir = &a[2];
			let rate: usize = a[3].parse().unwrap();
			let l: usize = a[4].parse().unwrap();
			assert!(l >= 1);
			let mut ctx = u_ctx(dir);
			let verifier = yugen_proof_b2::params::Row::of_build(rate).verifier_deferring_wiring(ctx.sizes());
			let uslot = u_record(&verifier, rate);
			{
				// The recording is the stored slot: the same constraint system, byte for byte.
				let mut bytes = Vec::new();
				uslot.grouped.cs.serialize(&mut bytes).unwrap();
				let digest: [u8; 32] = <<StdHashSuite as binius_hash::HashSuite>::LeafHash as Digest>::digest(&bytes).into();
				assert_eq!(digest, load_cs(&format!("{dir}/uslot.cs")).1, "the merge slot recorded now is the stored one");
			}
			let (_, _, key_m) = ctx.merge(dir);
			let (from, f, key) = if l == 1 { (format!("{dir}/unode0"), 0u64, ctx.key0) } else { (format!("{dir}/ug{}", l - 1), 1u64, key_m) };
			let id = u_id(key, rate);
			let child_inout = read_words(&format!("{from}.inout"));
			let proof = std::fs::read(format!("{from}.proof")).unwrap();
			let (t, c) = (Instant::now(), cpu());
			let values = uslot.fill(&verifier, &id, &child_inout, proof.clone(), f).unwrap();
			println!("UWITNESS merge slot on the level-{} proof (kind {f}): {:.2}s wall, {:.2} core-seconds, {} MB", l - 1, t.elapsed().as_secs_f64(), cpu() - c, rss());
			uslot.grouped.cs.verify(&values).unwrap();
			assert_eq!(values.inout()[values.inout().len() - 1].as_u64(), f, "the slot's last public word is the kind");
			// Refusals: the other kind (the identifier then carries the other key word), the
			// other key in the identifier, a changed public word, proof byte and opening byte.
			assert!(uslot.fill(&verifier, &id, &child_inout, proof.clone(), 1 - f).is_err(), "the other kind");
			assert!(uslot.fill(&verifier, &u_id(if f == 1 { ctx.key0 } else { key_m }, rate), &child_inout, proof.clone(), f).is_err(), "the other key");
			let mut bad = child_inout.clone();
			bad[20] = Word(bad[20].0 ^ 1);
			assert!(uslot.fill(&verifier, &id, &bad, proof.clone(), f).is_err(), "a changed carried claim");
			let mut bad = child_inout.clone();
			bad[yugen_proof_b2::node::UNIFORM_K0] = Word(bad[yugen_proof_b2::node::UNIFORM_K0].0 ^ 1);
			assert!(uslot.fill(&verifier, &id, &bad, proof.clone(), f).is_err(), "a changed key word");
			let mut bad_proof = proof.clone();
			bad_proof[9] ^= 1;
			assert!(uslot.fill(&verifier, &id, &child_inout, bad_proof, f).is_err(), "a changed child proof");
			let mut bad_proof = proof.clone();
			let at = bad_proof.len() * 2 / 3;
			bad_proof[at] ^= 1;
			assert!(uslot.fill(&verifier, &id, &child_inout, bad_proof, f).is_err(), "a changed opening");
			println!("USLOT holds on the level-{} proof; REFUSED: the other kind, the other key, a changed carried claim, a changed key word, a changed proof byte, a changed opening byte", l - 1);
			write_words(&format!("{dir}/uslot-{l}.wit"), std::iter::once(Word::from_u64(values.inout().len() as u64)).chain(values.inout().iter().copied()).chain(values.non_public().iter().copied()));
		}
		// recbench unode <dir> <log_inv_rate> <l>: the merge node of level l (its `a` slots
		// hold the level l - 1 proof of uslot-<l>.wit); writes ug<l>.{proof,inout}.
		"unode" => {
			panic!("recbench unode: retired by parameters 24.1 (one folded wiring place needs the four kinds' shapes; the two-kind chain has two); use vplan, vstep, vfinal");
		}
		// recbench vplan <dir> <log_inv_rate>: the four circuits of the virtual tree on one shape
		// (RECBENCH_PAD_LOG states the sizes, as for `uplan`); the three uniform slots recorded
		// until the constant table closes; writes vpad.bin and vslot-{t0,t,i}.*; prints the keys.
		"vplan" => {
			use binius_core::constraint_system::InoutSegment;
			use yugen_proof_b2::{bvirt::Accept, node, stamp};
			let dir = &a[2];
			let rate: usize = a[3].parse().unwrap();
			let leaf = leaf_layout(dir);
			let (slot0_cs, _) = load_cs(&format!("{dir}/slot.cs"));
			let pow2 = |n: usize| if n == 0 { 0 } else { n.next_power_of_two() };
			let mut n_wiring = 64;
			let (uniform, mains, main_cs, rows, n_private) = loop {
				let uniform = node::Uniform { leaf, n_wiring };
				let mains = v_mains(uniform);
				let main_cs = mains.iter().map(|m| m.recorded.circuit.constraint_system().clone()).collect::<Vec<_>>();
				let natural = stamp::Layout::with_shared(&main_cs[3], &slot0_cs, 2, &mains[3].links(), &[], true).system(&main_cs[3], &slot0_cs, false);
				let mut rows = [natural.zero_constraints.len(), natural.and_constraints.len(), natural.imul_constraints.len(), natural.bmul_constraints.len()].map(pow2);
				let mut n_private = natural.n_private.next_multiple_of(1 << 16);
				if let Ok(v) = std::env::var("RECBENCH_PAD_LOG") {
					let l = v.split(',').map(|x| x.parse::<u32>().unwrap()).collect::<Vec<_>>();
					rows[0] = rows[0].max(1 << l[0]);
					rows[1] = rows[1].max(1 << l[0]);
					rows[3] = rows[3].max(1 << l[1]);
					n_private = n_private.max(1 << l[2]);
				}
				let pad = stamp::Pad { rows, n_private, constants: natural.constants.clone() };
				let sized = stamp::Layout::with_pad(&main_cs[3], &slot0_cs, 2, &mains[3].links(), &[], true, Some(&pad)).system(&main_cs[3], &slot0_cs, false);
				let n = 1 + yugen_proof_b2::wiring::LOG_TERM_BITS + sized.log_segment_words(InoutSegment::Public) + binius_verifier::reduction::log_constraint_point(&sized);
				println!("VPLAN internal-0 system for {n_wiring} wiring variables: natural rows ZERO {} AND {} BMUL {}, private {}; stated rows {rows:?}, private {n_private}; wiring variables {n}", natural.zero_constraints.len(), natural.and_constraints.len(), natural.bmul_constraints.len(), natural.n_private);
				if n == n_wiring { break (uniform, mains, main_cs, rows, n_private); }
				n_wiring = n;
			};
			for (f, cs) in main_cs.iter().enumerate() {
				println!("VPLAN main {}: AND {} BMUL {} ZERO {}, private {}, public {}", V_KINDS[f], cs.and_constraints.len(), cs.bmul_constraints.len(), cs.zero_constraints.len(), cs.n_private, cs.n_inout);
				assert_eq!(cs.n_inout, uniform.n_public(), "one public layout");
			}
			let mut table = Vec::<Word>::new();
			let mut seen = std::collections::HashSet::<u64>::new();
			for word in main_cs.iter().flat_map(|cs| cs.constants.iter()).chain(&slot0_cs.constants) {
				if seen.insert(word.as_u64()) { table.push(*word); }
			}
			let mut length = (table.len() + 4096).next_multiple_of(1024);
			let accepts = [Accept::Internal0, Accept::Internal, Accept::Published];
			let mut round = 0;
			let (pad, slots) = loop {
				round += 1;
				let mut constants = table.clone();
				constants.resize(length, Word::ZERO);
				let pad = stamp::Pad { rows, n_private, constants };
				let sized = stamp::Layout::with_pad(&main_cs[3], &slot0_cs, 2, &mains[3].links(), &[], true, Some(&pad)).system(&main_cs[3], &slot0_cs, false);
				let verifier = yugen_proof_b2::params::Row::of_build(rate).verifier_deferring_wiring(sized);
				let row = yugen_proof_b2::params::Row::of_build(rate);
				let unit = std::env::var("RECBENCH_UNIT").ok().map_or(yugen_proof_b2::groups::default_unit(&row, false), |u| u.parse().unwrap());
				let slots = accepts.map(|accept| yugen_proof_b2::uroot::record_for(&verifier, rate, unit, accept));
				let new = slots.iter().flat_map(|s| s.grouped.cs.constants.iter()).filter(|w| !seen.contains(&w.as_u64()) && w.as_u64() != 0).copied().collect::<Vec<_>>();
				println!("VPLAN round {round}: table {} of {length}; three slots recorded, {} new constants; {} MB", table.len(), new.len(), rss());
				if new.is_empty() { break (pad, slots); }
				for w in new { if seen.insert(w.as_u64()) { table.push(w); } }
				if table.len() > length { length = table.len().next_multiple_of(256) + 256; }
				assert!(round < 6, "the constant table does not close");
			};
			for (f, slot) in slots.iter().enumerate() {
				write_grouped(&v_stem(dir, f), &slot.residue_cs, &slot.group_cs, &slot.grouped);
				assert_eq!(slot.grouped.cs.n_inout, uniform.n_slot_inout());
			}
			drop(slots);
			write_words(&format!("{dir}/vpad.bin"), [n_wiring as u64].into_iter().chain(pad.words()).map(Word::from_u64));
			let ctx = v_ctx(dir);
			// One whole system at a time (parameters 32: the four held together were 18.6 GB of
			// footprint in the 0.5.0 run's log, above the heavy slot): each kind's verifier inputs
			// and wiring variables are read, compared with kind 3's, and the system is dropped.
			let inputs_of = |f: usize| {
				let system = ctx.layouts[f].system(&ctx.main_cs[f], &ctx.slot_cs[f], false);
				let n = 1 + yugen_proof_b2::wiring::LOG_TERM_BITS + system.log_segment_words(InoutSegment::Public) + binius_verifier::reduction::log_constraint_point(&system);
				(u_verifier_inputs(&system), n)
			};
			let (reference, n3) = inputs_of(3);
			for f in 0..4 {
				let n = if f == 3 { n3 } else {
					let (inputs, n) = inputs_of(f);
					assert!(inputs == reference, "kind {}: the same verifier inputs", V_KINDS[f]);
					n
				};
				println!("VPLAN kind {} wiring variables {n} (rows padded to the stated powers of two, private words to the stated multiple, one constant table); {} MB", V_KINDS[f], rss());
				assert_eq!(n, n_wiring, "one n_wiring for all four kinds (fold referee condition 1)");
			}
			{
				// Fold referee condition 5: the node's batching on the one-place NodeMain, measured.
				let shapes = ctx.mains[1].groups().iter().map(|g| yugen_proof_b2::pbatch::GroupShape { n_vars: g.n_vars, n_sets: g.n_sets() }).collect::<Vec<_>>();
				let schedule = yugen_proof_b2::pbatch::Schedule::of(&shapes);
				let folded = ctx.uniform.folded();
				println!("VPLAN batching (top main): {} groups, variables {:?}, n_max {}, mu {}, verifier messages {}, prover elements {}; folded group {} variables: {} round coefficients + 1 final = {} transcript elements, 4 claims (2 slots x carried + own); all groups {} coefficients",
					shapes.len(), shapes.iter().map(|s| s.n_vars).collect::<Vec<_>>(), schedule.n_max, schedule.mu, schedule.verifier_messages(), schedule.prover_elements(), folded.n_vars, 2 * folded.n_vars, 2 * folded.n_vars + 1, shapes.iter().map(|s| 2 * s.n_vars + s.n_sets).sum::<usize>());
			}
			println!("VPLAN one shape: rows 2^{:?}, {} private words, {} public words; wiring variables {n_wiring}", reference.0, reference.1, reference.2);
			println!("VPLAN keys: K0 (top-0) {}, KM (top) {}, KI (internal) {}, KI0 (internal-0) {}", hex::encode(ctx.keys[0]), hex::encode(ctx.keys[1]), hex::encode(ctx.keys[2]), hex::encode(ctx.keys[3]));
		}
		// recbench vstep <dir> <log_inv_rate> <n> <k> <step>: one node of the virtual tree of a
		// published merge of k (1 to 4) copies of a sub-bundle of n (1 to 4) leaves. Steps in
		// order: i0L, i0R (when n > 2), t0, iL, iR (when k > 2), t. Writes v-<step>.{proof,inout}.
		"vstep" => {
			use yugen_proof_b2::{batch::Family, bvirt, node};
			let dir = &a[2];
			let rate: usize = a[3].parse().unwrap();
			let (n, k): (usize, usize) = (a[4].parse().unwrap(), a[5].parse().unwrap());
			let full_step = a[6].as_str();
			// Merge levels past the first (parameters 27): iL<l>, iR<l>, t<l> for l >= 2, over the
			// level l - 1 tops (kind 1; Accept::Published takes kind 0 or 1).
			let (step, level) = v_level(full_step);
			let mut ctx = v_ctx(dir);
			let (nl, nr) = bvirt::native::split(n);
			let (kl, kr) = bvirt::native::split(k);
			let (f, inputs_kind) = match step { "i0L" | "i0R" => (3, 0), "t0" => (0, 1), "iL" | "iR" => (2, 2), "t" => (1, 3), _ => panic!("step") };
			let leaves_files = (0..n).map(|i| read_words(&format!("{dir}/slot-{i}.wit"))).collect::<Vec<_>>();
			let sub = ctx.sub_bundle(dir, n);
			let lpis = ctx.lpis(dir, n);
			// The slots: (public words, private words) a slot.
			let mut owned: Vec<(Vec<Word>, Vec<Word>)> = Vec::new();
			if f == 3 {
				let range = if step == "i0L" { 0..nl } else { nl..n };
				let mut idx = range.collect::<Vec<_>>();
				if idx.len() == 1 { idx.push(idx[0]); }
				for i in idx {
					let file = &leaves_files[i];
					let (inout, private) = file[1..].split_at(file[0].as_u64() as usize);
					owned.push((inout.to_vec(), private.to_vec()));
				}
			} else {
				// Child kind and files of each slot.
				let (child_f, files): (u64, Vec<String>) = match step {
					"t0" => (3, if nr > 0 { vec!["i0L".into(), "i0R".into()] } else { vec!["i0L".into(), "i0L".into()] }),
					"iL" | "iR" if level == 1 => (0, vec!["t0".to_string(), "t0".to_string()]),
					"iL" | "iR" => (1, vec![v_name("t", level - 1); 2]),
					_ => (2, if kr > 0 && k > 2 { vec![v_name("iL", level), v_name("iR", level)] } else { vec![v_name("iL", level); 2] }),
				};
				let verifier = yugen_proof_b2::params::Row::of_build(rate).verifier_deferring_wiring(ctx.sizes());
				let accept = [yugen_proof_b2::bvirt::Accept::Internal0, yugen_proof_b2::bvirt::Accept::Internal, yugen_proof_b2::bvirt::Accept::Published][f];
				let row = yugen_proof_b2::params::Row::of_build(rate);
				let unit = std::env::var("RECBENCH_UNIT").ok().map_or(yugen_proof_b2::groups::default_unit(&row, false), |u| u.parse().unwrap());
				let uslot = yugen_proof_b2::uroot::record_for(&verifier, rate, unit, accept);
				assert_eq!(uslot.grouped.cs.n_inout, ctx.slot_cs[f].n_inout, "the slot recorded now is the planned one");
				let id = u_id(ctx.keys[child_f as usize], rate);
				for name in files {
					let inout = read_words(&format!("{dir}/v-{name}.inout"));
					let proof = std::fs::read(format!("{dir}/v-{name}.proof")).unwrap();
					let (t, c) = (Instant::now(), cpu());
					let values = uslot.fill(&verifier, &id, &inout, proof.clone(), child_f).unwrap();
					println!("VWITNESS slot of {step} on v-{name} (kind {child_f}): {:.2}s wall, {:.2} core-seconds, {} MB", t.elapsed().as_secs_f64(), cpu() - c, rss());
					uslot.grouped.cs.verify(&values).unwrap();
					assert!(uslot.fill(&verifier, &id, &inout, proof, (child_f + 1) % 4).is_err(), "another kind");
					owned.push((values.inout().to_vec(), values.non_public().to_vec()));
				}
			}
			// Families: the leaf's four, and the wiring shapes of the places a slot uses.
			let mut families = leaf_families(&ctx.uniform.leaf);
			if f != 3 {
				// The one folded place (parameters 24.1): `W*` stacks the four kinds' shapes.
				let (t, c) = (Instant::now(), cpu());
				let star = yugen_proof_b2::fold::stacked_shape(std::array::from_fn(|w| ctx.shape(w)));
				assert_eq!(star.n_vars(), ctx.uniform.folded().n_vars, "W* has the folded place's variables");
				families.push(Family::of_shape(star));
				println!("VBATCH folded place W*: {} terms, {} variables, built in {:.2}s wall {:.2} core-seconds; {} MB", families[4].n_terms(), families[4].n_vars, t.elapsed().as_secs_f64(), cpu() - c, rss());
			}
			// The other kinds' slot systems are needed only for the keys and W* (just built): freed
			// before the prove (parameters 25: the node fits the 12 GiB slot at 2^23).
			for g in 0..4 {
				if g != f { ctx.slot_cs[g] = ctx.main_cs[g].clone(); }
			}
			let refs = families.iter().collect::<Vec<_>>();
			// The slot's public words as main links them (a leaf slot's public segment is padded
			// past its 36 + claim words).
			let n_linked = ctx.mains[f].kind.n_inout();
			let slot_inouts = owned.iter().map(|(io, _)| &io[..n_linked]).collect::<Vec<_>>();
			let below = ctx.merge_at(dir, n, k, level.saturating_sub(1));
			let kids_l = vec![below; kl.max(1)];
			let kids_r = vec![below; kr.max(1)];
			let kids = vec![below; k];
			let inputs = match (inputs_kind, step) {
				// BC-6: each Internal step states its own prover's cell, each Top step the node's four.
				(0, "i0L") => node::Inputs::Internal0 { n: nl, cell: v_recs(n)[bundle::SLOT_I1] },
				(0, _) => node::Inputs::Internal0 { n: nr, cell: v_recs(n)[bundle::SLOT_I2] },
				(1, _) => node::Inputs::Top0 { n, lpis: &lpis, recs: v_recs(n) },
				(2, "iL") => node::Inputs::Internal { k: kl, children: &kids_l, cell: v_recs(k)[bundle::SLOT_I1] },
				(2, _) => node::Inputs::Internal { k: kr, children: &kids_r, cell: v_recs(k)[bundle::SLOT_I2] },
				_ => node::Inputs::Top { k, children: &kids, recs: v_recs(k) },
			};
			if std::env::var_os("RECBENCH_FORGE").is_some() {
				// BC-6 negatives on the real Internal proofs in the slots (specification 0.5.1): a Top
				// step whose record list names another cell for the left Internal proof, puts that
				// proof's cell in slot A, or names a cell for an absent right proof, has no witness.
				// Nothing is proven; the step ends here.
				assert!(matches!(inputs_kind, 1 | 3), "RECBENCH_FORGE is for the top steps (t0, t)");
				assert!(std::env::var_os("RECBENCH_RECS").is_some(), "RECBENCH_FORGE needs claimed records (RECBENCH_RECS)");
				let count = if inputs_kind == 1 { n } else { k };
				let honest = v_recs(count);
				let other = bundle::native::rec_cell(&[0xa9, 0x14, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0x87]);
				let mut forged = vec![("another cell for the left Internal proof", [honest[0], other, honest[2], honest[3]]), ("the left Internal proof's cell in slot A", [honest[1], honest[0], honest[2], honest[3]])];
				if count <= 2 {
					forged.push(("a non-zero cell for the absent right proof", [honest[0], honest[1], other, honest[3]]));
				} else {
					forged.push(("the Internal cells exchanged", [honest[0], honest[2], honest[1], honest[3]]));
				}
				for (what, recs) in forged {
					let inputs = if inputs_kind == 1 { node::Inputs::Top0 { n, lpis: &lpis, recs } } else { node::Inputs::Top { k, children: &kids, recs } };
					match ctx.mains[f].witness(&slot_inouts, &refs, &inputs) {
						Ok(_) => panic!("{step}: {what}: a witness exists"),
						Err(error) => println!("VFORGE {step}: {what}: refused, no witness ({})", format!("{error:?}").chars().take(160).collect::<String>()),
					}
				}
				let (_, public) = ctx.mains[f].witness(&slot_inouts, &refs, &inputs).unwrap();
				println!("VFORGE {step}: the honest list has a witness, digest {}", hex::encode(public));
				return;
			}
			if std::env::var_os("RECBENCH_BATCH_PROFILE").is_some() { yugen_proof_b2::batch::profile::enable(); }
			let (t, c) = (Instant::now(), cpu());
			let (main_values, public) = ctx.mains[f].witness(&slot_inouts, &refs, &inputs).unwrap();
			println!("VBATCH {step} main witness: {:.2}s wall, {:.2} core-seconds, {} MB", t.elapsed().as_secs_f64(), cpu() - c, rss());
			for (label, wall, cpu) in yugen_proof_b2::batch::profile::take() { println!("BATCHPROF {label}: {wall:.3} s wall, {cpu:.3} core-seconds"); }
			if let Ok(path) = std::env::var("RECBENCH_WITNESS_DIGEST") {
				// A digest of the main witness (byte-identity checks of batching changes).
				let mut bytes = Vec::new();
				for w in main_values.combined_witness() { bytes.extend_from_slice(&w.as_u64().to_le_bytes()); }
				let d: [u8; 32] = <<StdHashSuite as binius_hash::HashSuite>::LeafHash as digest::Digest>::digest(&bytes).into();
				std::fs::write(&path, hex::encode(d)).unwrap();
				println!("VBATCH witness digest {}", hex::encode(d));
			}
			if std::env::var_os("RECBENCH_WITNESS_ONLY").is_some() { return; }
			match step {
				"t0" => assert_eq!(public, sub.digest(0), "top-0 states the published sub-bundle digest"),
				"t" => assert_eq!(public, ctx.merge_at(dir, n, k, level).digest(0), "top states the published merge digest"),
				_ => {}
			}
			drop(refs);
			drop(families);
			let whole = ctx.layouts[f].system(&ctx.main_cs[f], &ctx.slot_cs[f], true);
			let pairs = owned.iter().map(|(io, p)| (io.as_slice(), p.as_slice())).collect::<Vec<_>>();
			let value_vec = ctx.layouts[f].values(&whole, &main_values, &pairs);
			drop(main_values);
			u_prove(&format!("virtual {step} (kind {})", V_KINDS[f]), &ctx.layouts[f], &ctx.main_cs[f], &ctx.slot_cs[f], whole, &value_vec, rate, &u_id(ctx.keys[f], rate), &format!("{dir}/v-{full_step}"));
		}
		// recbench vfinal <dir> <log_inv_rate> <n> <k>: the final verifier of the virtual tree's
		// root (the top node, v-t) with the four real keys and the four wiring places, timed
		// (D-6, best of five; shapes built first), then refusals.
		"vfinal" => {
			use yugen_proof_b2::{bundle::words_of_digest, wiring};
			let dir = &a[2];
			let rate: usize = a[3].parse().unwrap();
			let (n, k): (usize, usize) = (a[4].parse().unwrap(), a[5].parse().unwrap());
			let ctx = v_ctx(dir);
			let families = leaf_families(&ctx.uniform.leaf);
			let leaf_shape = {
				let (verifier, _) = leaf_key(std::env::var("RECBENCH_LEAF_RATE").ok().map_or(3, |r| r.parse().unwrap()));
				yugen_proof_b2::phased::Shape::of_system(verifier.inner_iop_verifier().constraint_system())
			};
			let shapes = {
				// The discharge `sum_k eq(s, k) W_k(r)` is the stacked shape's polynomial: checked
				// at a random point before anything is timed. `W*` is built from the four shapes
				// and split back (`fold::unstack_shape`), so they are held once (parameters 26).
				let kinds: [_; 4] = std::array::from_fn(|f| ctx.shape(f));
				let counts = kinds.each_ref().map(|s| s.parts.len());
				let star = yugen_proof_b2::fold::stacked_shape(kinds);
				let mut rng = rand::rngs::StdRng::seed_from_u64(24);
				let point = (0..star.n_vars()).map(|_| <binius_verifier::config::B128 as binius_field::Random>::random(&mut rng)).collect::<Vec<_>>();
				let star_value = star.evaluate(&point);
				let n_terms = star.n_terms();
				let shapes = Vec::from(yugen_proof_b2::fold::unstack_shape(star, counts));
				let sh = &shapes;
				let ev = |f: usize| move |p: &[binius_verifier::config::B128]| sh[f].evaluate(p);
				let (e0, e1, e2, e3) = (ev(0), ev(1), ev(2), ev(3));
				assert_eq!(star_value, yugen_proof_b2::fold::evaluate(&point, &[&e0, &e1, &e2, &e3]), "W* is the discharge");
				println!("VFINAL W* = sum_k eq(s, k) W_k at a random point; {} terms in four shapes", n_terms);
				shapes
			};
			if std::env::var_os("RECBENCH_ROOT_PROFILE").is_some() {
				// Where the root rule's time goes: each evaluation at a random point, best of five.
				let mut rng = rand::rngs::StdRng::seed_from_u64(25);
				let mut rand_point = |n: usize| (0..n).map(|_| <binius_verifier::config::B128 as binius_field::Random>::random(&mut rng)).collect::<Vec<_>>();
				let best = |f: &dyn Fn()| (0..5).map(|_| { let t = Instant::now(); f(); t.elapsed().as_secs_f64() * 1e3 }).fold(f64::MAX, f64::min);
				let p = rand_point(leaf_shape.n_vars());
				println!("ROOTPROF leaf wiring shape ({} terms): {:.1} ms", leaf_shape.n_terms(), best(&|| { leaf_shape.evaluate(&p); }));
				for (o, fam) in families.iter().enumerate().skip(1) {
					let p = rand_point(fam.n_vars);
					println!("ROOTPROF leaf family {o} ({} terms): {:.1} ms", fam.n_terms(), best(&|| { fam.evaluate(&p); }));
				}
				let mut seen = std::collections::HashMap::<(u64, bool), usize>::new();
				for (f, sh) in shapes.iter().enumerate() {
					let mut widths = std::collections::BTreeMap::<(usize, usize), (usize, usize)>::new();
					let mut shared = 0;
					for part in &sh.parts {
						let e = widths.entry((part.table.log_words(), part.table.log_rows())).or_default();
						e.0 += 1; e.1 += part.table.n_terms();
						let key = (part.table.fingerprint(), part.hidden);
						if seen.contains_key(&key) { shared += part.table.n_terms(); }
						*seen.entry(key).or_default() += 1;
					}
					println!("ROOTPROF kind {f}: terms in tables seen in an earlier kind {shared}; (y bits, x bits) -> (parts, terms) {widths:?}");
				}
				for (f, sh) in shapes.iter().enumerate() {
					let p = rand_point(sh.n_vars());
					println!("ROOTPROF kind {f} shape ({} terms, census {:?}): {:.1} ms", sh.n_terms(), sh.census(), best(&|| { sh.evaluate(&p); }));
				}
			}
			// `W*` with the kinds' shared tables once, built with the keys (not timed); checked
			// against the four evaluators at a random point.
			let stacked = yugen_proof_b2::phased::Stacked::new([&shapes[0], &shapes[1], &shapes[2], &shapes[3]]);
			{
				let mut rng = rand::rngs::StdRng::seed_from_u64(26);
				let point = (0..stacked.n_vars()).map(|_| <binius_verifier::config::B128 as binius_field::Random>::random(&mut rng)).collect::<Vec<_>>();
				let sh = &shapes;
				let ev = |f: usize| move |p: &[binius_verifier::config::B128]| sh[f].evaluate(p);
				let (e0, e1, e2, e3) = (ev(0), ev(1), ev(2), ev(3));
				let t = Instant::now();
				let one = stacked.evaluate(&point);
				let ms = t.elapsed().as_secs_f64() * 1e3;
				assert_eq!(one, yugen_proof_b2::fold::evaluate(&point, &[&e0, &e1, &e2, &e3]), "the stacked evaluator is the discharge");
				println!("VFINAL stacked W* evaluator = the discharge at a random point; terms read {:?} (once, in the four shapes); {ms:.1} ms", stacked.n_terms());
			}
			// RECBENCH_ROOT_LEVEL=l: the root is the level-l top (v-t<l>; parameters 27).
			let level = std::env::var("RECBENCH_ROOT_LEVEL").ok().map_or(1, |l| l.parse::<usize>().unwrap());
			let proof = std::fs::read(format!("{dir}/v-{}.proof", v_name("t", level))).unwrap();
			let inout = read_words(&format!("{dir}/v-{}.inout", v_name("t", level)));
			assert_eq!(bundle::digest_of_words(&inout[..4]), ctx.merge_at(dir, n, k, level).digest(0), "the root states the published merge digest");
			println!("VFINAL root: level-{level} top (merge depth {level})");
			let id = u_id(ctx.keys[1], rate);
			let verifier = yugen_proof_b2::params::Row::of_build(rate).verifier_deferring_wiring(ctx.sizes());
			let kw = ctx.keys.iter().map(|k| words_of_digest(k)).collect::<Vec<_>>();
			let verify = |inout: &[Word], proof: Vec<u8>, id: &[u8]| -> Result<[f64; 2], String> {
				let mut transcript = VerifierTranscript::new(StdChallenger::default(), proof);
				transcript.bind_statement(id).map_err(|e| format!("{e:?}"))?;
				let t0 = Instant::now();
				wiring::verify_with(&verifier, inout, &mut transcript, |vals| shapes[1].evaluate(vals))?;
				transcript.finalize().map_err(|e| format!("{e:?}"))?;
				let own = t0.elapsed().as_secs_f64();
				let t1 = Instant::now();
				let shapes = &shapes;
				let ev = |f: usize| move |p: &[binius_verifier::config::B128]| shapes[f].evaluate(p);
				let (e0, e1, e2, e3) = (ev(0), ev(1), ev(2), ev(3));
				let leaf_wiring = |p: &[binius_verifier::config::B128]| leaf_shape.evaluate(p);
				let star = |p: &[binius_verifier::config::B128]| stacked.evaluate(p);
				let rule = yugen_proof_b2::uroot::RootRule {
					key0: kw[0], key_m: kw[1], key_i: kw[2], key_i0: kw[3],
					leaf_wiring: &leaf_wiring, leaf_families: &families,
					level0_wiring: &e0, merge_wiring: Some(&e1), internal_wiring: Some(&e2), internal0_wiring: Some(&e3),
					folded_wiring: if std::env::var_os("RECBENCH_ROOT_UNSHARED").is_some() { None } else { Some(&star) },
				};
				yugen_proof_b2::uroot::check_root(&ctx.uniform, inout, &rule).map_err(String::from)?;
				Ok([own * 1e3, t1.elapsed().as_secs_f64() * 1e3])
			};
			let mut runs = Vec::new();
			for _ in 0..5 {
				let t = Instant::now();
				let parts = verify(&inout, proof.clone(), &id).unwrap();
				runs.push((t.elapsed().as_secs_f64() * 1e3, parts));
			}
			let best = runs.iter().cloned().fold((f64::MAX, [0.0; 2]), |b, r| if r.0 < b.0 { r } else { b });
			let r = ctx.uniform.read(&inout).unwrap();
			println!("VFINAL root (n {n}, k {k}) verified, {} threads, flag fW {}: {:.1} ms best of {:?} = proof with own wiring {:.1} + keys, leaf claims and the folded wiring claim {:.1}; proof {} bytes; {} MB",
				std::env::var("RAYON_NUM_THREADS").unwrap_or_default(), r.fw, best.0, runs.iter().map(|r| (r.0 * 10.0).round() / 10.0).collect::<Vec<_>>(), best.1[0], best.1[1], proof.len(), rss());
			let flip = |at: usize| { let mut bad = inout.clone(); bad[at] = Word(bad[at].0 ^ 1); bad };
			for (at, what) in [(0, "digest"), (yugen_proof_b2::node::UNIFORM_K0, "K0"), (yugen_proof_b2::node::UNIFORM_KM, "KM"), (yugen_proof_b2::node::UNIFORM_KI, "KI"), (yugen_proof_b2::node::UNIFORM_KI0, "KI0"), (yugen_proof_b2::node::UNIFORM_FW, "fW"), (inout.len() - 1, "last claim word")] {
				assert!(verify(&flip(at), proof.clone(), &id).is_err(), "{what}");
			}
			for f in [0, 2, 3] {
				assert!(verify(&inout, proof.clone(), &u_id(ctx.keys[f], rate)).is_err(), "the root under kind {f}'s identifier");
			}
			println!("VFINAL REFUSED: digest, K0, KM, KI, KI0, fW, last claim word; the root under the other three identifiers");
		}
		// recbench ufinal <dir> <log_inv_rate> <l>: the final verifier of the level-l root
		// on the one merge shape, timed as a whole (decision D-6): the leaf families and the
		// two shapes (level 0, merge) are built first and are no part of the time; then,
		// five times: the proof under its identifier with its own wiring claim from its
		// shape, the two key words against the real keys, the four leaf claims, and the
		// wiring claim of each place whose flag is set. Then the refusals.
		"ufinal" => {
			panic!("recbench ufinal: retired by parameters 24.1 (one folded wiring place needs the four kinds' shapes; the two-kind chain has two); use vplan, vstep, vfinal");
		}
		// recbench ucross <dir> <other dir> <log_inv_rate> <l>: test PB-T5 on real node proofs.
		// The level-l root of <other dir> (a chain whose nodes were made with another batching
		// step, so with other main circuits) is refused by the verifier of <dir>, and
		// conversely; the statement identifiers differ.
		"ucross" => {
			use yugen_proof_b2::wiring;
			let rate: usize = a[4].parse().unwrap();
			let l: usize = a[5].parse().unwrap();
			assert!(l >= 1);
			let mut keys = Vec::new();
			for (verifier_dir, proof_dir) in [(&a[2], &a[3]), (&a[3], &a[2])] {
				let mut ctx = u_ctx(verifier_dir);
				let (slot_cs, layout, key_m) = ctx.merge(verifier_dir);
				let shape = layout.shape_of(&ctx.main_m_cs, &slot_cs, layout.pieces(&ctx.main_m_cs, read_grouped(&format!("{verifier_dir}/uslot")).pieces()));
				let verifier = yugen_proof_b2::params::Row::of_build(rate).verifier_deferring_wiring(ctx.sizes());
				let id = u_id(key_m, rate);
				let run = |dir: &str| {
					let proof = std::fs::read(format!("{dir}/ug{l}.proof")).unwrap();
					let inout = read_words(&format!("{dir}/ug{l}.inout"));
					if inout.len() != verifier.constraint_system().n_inout { return false; }
					let mut transcript = VerifierTranscript::new(StdChallenger::default(), proof);
					transcript.bind_statement(&id).unwrap();
					wiring::verify_with(&verifier, &inout, &mut transcript, |vals| shape.evaluate(vals)).is_ok() && transcript.finalize().is_ok()
				};
				assert!(run(verifier_dir), "the verifier of {verifier_dir} accepts its own level-{l} root");
				assert!(!run(proof_dir), "the verifier of {verifier_dir} refuses the level-{l} root of {proof_dir}");
				keys.push((key_m, id));
			}
			assert!(keys[0].0 != keys[1].0 && keys[0].1 != keys[1].1, "the two forms have different key digests and statement identifiers");
			println!("UCROSS level-{l}: each chain's verifier accepts its own root and REFUSED the other's; merge keys {} and {}", hex::encode(&keys[0].0[..8]), hex::encode(&keys[1].0[..8]));
		}
		_ => panic!("usage: see the head of examples/recbench.rs"),
	}
}
