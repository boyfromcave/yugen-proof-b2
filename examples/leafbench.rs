//! Measurements of the wallet leaf. Run under `bench/guard.sh` (see `bench/run.sh`).
//!
//!   leafbench prove <log_inv_rate> <plain|zk> <reps>   (YUGEN_STATEMENT=0.4: the 0.4 statement)
//!   leafbench stages <log_inv_rate>            resident memory of the zero-knowledge prover by stage
//!   leafbench artefact <log_inv_rate> <dir>    writes the serialized prover and one witness
//!   leafbench wallet <dir>                     proves from the artefacts only (no circuit builder)
//!   leafbench rec <log_inv_rate> <tiny|falcon|wallet>   rows of the circuit that verifies a plain proof

use std::time::Instant;

use binius_core::{constraint_system::ValueVec, word::Word};
use binius_field::arch::OptimalPackedChallenge;
use binius_frontend::{Circuit, CircuitStat};
use binius_hash::StdHashSuite;
use binius_prover::zk_config::ZKProver;
#[cfg(feature = "recursion")]
use binius_recursion::{Discharge, RecursiveCircuit};
use binius_transcript::ProverTranscript;
#[cfg(feature = "recursion")]
use binius_transcript::VerifierTranscript;
use binius_utils::{DeserializeBytes, SerializeBytes};
use binius_verifier::config::StdChallenger;
use yugen_proof_b2::{
	cx::Config,
	falcon::build_falcon_only,
	prove::{PlainLeaf, StatementId, WALLET_MODE0, ZkLeaf},
	statement,
	witness::{Public, Witness, fill},
};

#[cfg(target_family = "wasm")]
fn rss() -> u64 {
	0 // no process table under WASI
}

#[cfg(not(target_family = "wasm"))]
fn rss() -> u64 {
	std::process::Command::new("ps")
		.args(["-o", "rss=", "-p", &std::process::id().to_string()])
		.output()
		.ok()
		.and_then(|out| String::from_utf8_lossy(&out.stdout).trim().parse::<u64>().ok())
		.unwrap_or(0) / 1024
}

fn instance() -> (Public, Witness) {
	let dir = std::env::var("YUGEN_VECTORS").unwrap_or_else(|_| format!("{}/vectors", env!("CARGO_MANIFEST_DIR")));
	let path = format!("{dir}/statement.json");
	let v: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
	let v = v["vectors"].as_array().unwrap().iter().find(|v| v["name"] == "valid-shape-1").unwrap().clone();
	(Public::from_json(&v["public"]).unwrap(), Witness::from_json(&v["witness"]).unwrap())
}

fn stat(name: &str, c: &Circuit) -> usize {
	let s = CircuitStat::collect(c);
	let rows = s.n_and_constraints + s.n_bmul_constraints + s.n_zero_constraints;
	println!(
		"STAT {name}: AND {} IMUL {} BMUL {} ZERO {} rows(AND+BMUL+ZERO) {} words: const {} inout {} witness {} internal {}",
		s.n_and_constraints, s.n_imul_constraints, s.n_bmul_constraints, s.n_zero_constraints, rows,
		s.n_const, s.n_inout, s.n_witness, s.n_internal
	);
	rows
}

fn median(mut v: Vec<f64>) -> f64 {
	v.sort_by(|a, b| a.partial_cmp(b).unwrap());
	v[v.len() / 2]
}

fn main() {
	let a: Vec<String> = std::env::args().collect();
	let threads = std::env::var("RAYON_NUM_THREADS").unwrap_or_else(|_| "all".into());
	match a[1].as_str() {
		"prove" => {
			let (rate, zk, reps): (usize, bool, usize) = (a[2].parse().unwrap(), a[3].starts_with("zk"), a[4].parse().unwrap());
			// "zkpub": the pin's wrapper layout (derived wires public), for comparison.
			let derive_public = a[3] == "zkpub";
			// YUGEN_STATEMENT=0.4: the 0.4 statement (`statement04`) on 0.4.5's vector
			// `valid-shape-1` (`vectors/0.4.5`).
			let v04 = std::env::var("YUGEN_STATEMENT").is_ok_and(|s| s == "0.4");
			let t = Instant::now();
			let (cs, values, words, build, fill_t) = if v04 {
				use yugen_proof_b2::{statement04, witness04};
				let path = format!("{}/vectors/0.4.5/statement.json", env!("CARGO_MANIFEST_DIR"));
				let v: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
				let v = v["vectors"].as_array().unwrap().iter().find(|v| v["name"] == "valid-shape-1").unwrap().clone();
				let (public, witness) = (witness04::Public::from_json(&v["public"]).unwrap(), witness04::Witness::from_json(&v["witness"]).unwrap());
				let st = statement04::build(None);
				let build = t.elapsed().as_secs_f64();
				stat("wallet/mode0/0.4", &st.circuit);
				let t = Instant::now();
				let values = witness04::fill(&st, &public, &witness.raw(&public)).unwrap();
				let fill_t = t.elapsed().as_secs_f64();
				let words: Vec<Word> = public.words().into_iter().map(Word::from_u64).collect();
				(st.circuit.constraint_system().clone(), values, words, build, fill_t)
			} else {
				let (public, witness) = instance();
				let st = statement::build(None);
				let build = t.elapsed().as_secs_f64();
				stat("wallet/mode0", &st.circuit);
				let t = Instant::now();
				let values = fill(&st, &public, &witness.raw(&public)).unwrap();
				let fill_t = t.elapsed().as_secs_f64();
				let words: Vec<Word> = public.words().into_iter().map(Word::from_u64).collect();
				(st.circuit.constraint_system().clone(), values, words, build, fill_t)
			};
			let cs = &cs;
			let t = Instant::now();
			let (mut prove_t, mut verify_t, mut size) = (Vec::new(), Vec::new(), 0);
			let mut census = (0, 0);
			if zk {
				let leaf = ZkLeaf::setup_with_derivation(WALLET_MODE0, cs, rate, derive_public);
				let setup = t.elapsed().as_secs_f64();
				{
					let outer = leaf.verifier.outer_iop_verifier().constraint_system();
					let layout = leaf.verifier.outer_layout();
					println!(
						"WRAPPER derive_public {derive_public}: mul constraints {} (log {}), public 2^{} (constants {}, inout {}, derived {}), precommit {} (2^{}), private {} (2^{})",
						outer.mul_constraints().len(),
						outer.mul_constraints().len().next_power_of_two().trailing_zeros(),
						layout.log_public(), layout.n_constants(), layout.n_inout(), layout.n_derived(),
						layout.n_precommit(), layout.log_precommit(), layout.n_private(), layout.log_private()
					);
				}
				for _ in 0..reps {
					let t = Instant::now();
					let proof = leaf.prove(&values);
					prove_t.push(t.elapsed().as_secs_f64());
					let t = Instant::now();
					binius_transcript::sample_census::take();
					binius_transcript::sample_census::take_phases();
					leaf.verify_words(&words, &proof).unwrap();
					verify_t.push(t.elapsed().as_secs_f64());
					census = binius_transcript::sample_census::take();
					size = proof.len();
				}
				println!("SETUP build {build:.3}s fill {fill_t:.3}s setup {setup:.3}s");
			} else {
				let leaf = PlainLeaf::setup(WALLET_MODE0, cs, rate);
				let setup = t.elapsed().as_secs_f64();
				let fri = leaf.verifier.fri_params();
				println!("FRI plain: oracles {} index_bits {}", fri.n_oracles(), fri.index_bits());
				for _ in 0..reps {
					let t = Instant::now();
					let proof = leaf.prove(&values);
					prove_t.push(t.elapsed().as_secs_f64());
					let t = Instant::now();
					binius_transcript::sample_census::take();
					binius_transcript::sample_census::take_phases();
					leaf.verify_words(&words, &proof).unwrap();
					verify_t.push(t.elapsed().as_secs_f64());
					census = binius_transcript::sample_census::take();
					size = proof.len();
				}
				println!("SETUP build {build:.3}s fill {fill_t:.3}s setup {setup:.3}s");
			}
			let row = yugen_proof_b2::params::Row::of_build(rate);
			for (name, elems, indices) in binius_transcript::sample_census::take_phases() {
				println!("ROW phase {name}: {elems} elements, {indices} indices");
			}
			println!("ROW {:?} queries {} field {} bits; verifier sampled {} field elements and {} query indices", row.level, row.n_queries, row.field.bits(), census.0, census.1);
			println!(
				"PROVE rate 1/{} {} threads {threads}: prove median {:.3}s (first {:.3}s, min {:.3}s) verify median {:.2}ms proof {size} B rss-end {} MB",
				1 << rate,
				if zk { "zk" } else { "plain" },
				median(prove_t.clone()),
				prove_t[0],
				prove_t.iter().cloned().fold(f64::MAX, f64::min),
				median(verify_t) * 1e3,
				rss()
			);
		}
		"stages" => {
			let rate: usize = a[2].parse().unwrap();
			println!("STAGE start {} MB", rss());
			let (public, witness) = instance();
			let st = statement::build(None);
			println!("STAGE circuit built {} MB", rss());
			let values = fill(&st, &public, &witness.raw(&public)).unwrap();
			println!("STAGE witness filled {} MB", rss());
			let cs = st.circuit.constraint_system().clone();
			let id = StatementId::new(WALLET_MODE0, &cs, rate, true);
			drop(st);
			println!("STAGE circuit dropped {} MB", rss());
			let verifier = yugen_proof_b2::params::Row::of_build(rate).zk_verifier(cs, false);
			println!("STAGE zk verifier set up (wrapper circuit built) {} MB", rss());
			let prover = ZKProver::<OptimalPackedChallenge, StdHashSuite>::setup(&verifier).unwrap();
			println!("STAGE zk prover set up (key collection, NTT domain) {} MB", rss());
			for i in 0..3 {
				let mut t = ProverTranscript::new(StdChallenger::default());
				prover.prove_sig(&values, &id.bytes(), rand::rng(), &mut t).unwrap();
				let proof = t.finalize();
				println!("STAGE proof {i} done ({} B) {} MB", proof.len(), rss());
			}
		}
		"artefact" => {
			let rate: usize = a[2].parse().unwrap();
			let (public, witness) = instance();
			let st = statement::build(None);
			let values = fill(&st, &public, &witness.raw(&public)).unwrap();
			let cs = st.circuit.constraint_system().clone();
			let verifier = yugen_proof_b2::params::Row::of_build(rate).zk_verifier(cs.clone(), false);
			let prover = ZKProver::<OptimalPackedChallenge, StdHashSuite>::setup(&verifier).unwrap();
			let mut buf = Vec::new();
			prover.serialize(&mut buf).unwrap();
			std::fs::write(format!("{}/prover.bin", a[3]), &buf).unwrap();
			let mut csb = Vec::new();
			cs.serialize(&mut csb).unwrap();
			let n_const = cs.constants.len();
			let mut w = Vec::new();
			w.extend_from_slice(&(n_const as u64).to_le_bytes());
			w.extend_from_slice(&(values.public().len() as u64).to_le_bytes());
			for x in values.public().iter().chain(values.non_public()) {
				w.extend_from_slice(&x.as_u64().to_le_bytes());
			}
			std::fs::write(format!("{}/witness.bin", a[3]), &w).unwrap();
			std::fs::write(format!("{}/id.bin", a[3]), StatementId::new(WALLET_MODE0, &cs, rate, true).bytes()).unwrap();
			println!("ARTEFACT prover {} B (constraint system {} B), witness {} B", buf.len(), csb.len(), w.len());
		}
		"wallet" => {
			println!("STAGE start {} MB", rss());
			let w = std::fs::read(format!("{}/witness.bin", a[2])).unwrap();
			let n_const = u64::from_le_bytes(w[0..8].try_into().unwrap()) as usize;
			let n_public = u64::from_le_bytes(w[8..16].try_into().unwrap()) as usize;
			let words: Vec<Word> = w[16..].chunks(8).map(|c| Word::from_u64(u64::from_le_bytes(c.try_into().unwrap()))).collect();
			let values = ValueVec::new_from_data(n_const, &words[..n_public], &words[n_public..]);
			drop(w);
			let id = std::fs::read(format!("{}/id.bin", a[2])).unwrap();
			let bytes = std::fs::read(format!("{}/prover.bin", a[2])).unwrap();
			let t = Instant::now();
			let prover = ZKProver::<OptimalPackedChallenge, StdHashSuite>::deserialize(&bytes[..]).unwrap();
			drop(bytes);
			println!("STAGE prover loaded in {:.3}s {} MB", t.elapsed().as_secs_f64(), rss());
			for i in 0..2 {
				let t = Instant::now();
				let mut tr = ProverTranscript::new(StdChallenger::default());
				prover.prove_sig(&values, &id, rand::rng(), &mut tr).unwrap();
				let proof = tr.finalize();
				println!("STAGE proof {i} in {:.3}s ({} B) {} MB", t.elapsed().as_secs_f64(), proof.len(), rss());
			}
		}
		// leafbench shape: the opening's shape under the build's row at every rate, zero knowledge
		// (pin's wrapper layout) and transparent: what a circuit verifying the proof must open.
		"shape" => {
			let st = statement::build(None);
			let cs = st.circuit.constraint_system();
			for rate in 3..=4 {
				let row = yugen_proof_b2::params::Row::of_build(rate);
				let z = row.zk_verifier(cs.clone(), true);
				let v = row.verifier(cs.clone());
				for (name, f) in [("zk", z.basefold_compiler().fri_params()), ("plain", v.fri_params())] {
					println!(
						"SHAPE {name} {:?} cell {} rate 1/{}: queries {}, fold arities {:?}, log len {}, log batch {}, index bits {}, input oracles {:?}",
						row.level, row.cell_bits, 1 << rate, f.n_test_queries(), f.fold_arities(), f.log_len(), f.log_batch_size(), f.index_bits(), f.input_oracles()
					);
				}
			}
		}
		"stat" => {
			stat("falcon (C8, C9 with hash-to-point, without H_sig)", &build_falcon_only(Config::default()).circuit);
			stat("wallet/mode0", &statement::build(None).circuit);
			let st = statement::build(None);
			let cs = st.circuit.constraint_system();
			for rate in 1..=3 {
				let v = yugen_proof_b2::params::Row::of_build(rate).verifier(cs.clone());
				let z = yugen_proof_b2::params::Row::of_build(rate).zk_verifier(cs.clone(), false);
				let (f, zf) = (v.fri_params(), z.basefold_compiler().fri_params());
				println!(
					"FRI rate 1/{}: plain oracles {} index_bits {} queries {}; zk oracles {} index_bits {} queries {}; log_witness_words {}",
					1 << rate, f.n_oracles(), f.index_bits(), f.n_test_queries(), zf.n_oracles(), zf.index_bits(), zf.n_test_queries(), v.log_witness_words()
				);
			}
		}
		"loadstages" => {
			// Where the resident memory of a prover loaded from artefacts goes.
			println!("STAGE start {} MB", rss());
			let bytes = std::fs::read(format!("{}/prover.bin", a[2])).unwrap();
			println!("STAGE artefact read ({} B) {} MB", bytes.len(), rss());
			let mut buf = &bytes[4..];
			let cs = binius_core::constraint_system::ConstraintSystem::deserialize(&mut buf).unwrap();
			let rate = usize::deserialize(&mut buf).unwrap();
			let terms: usize = cs.and_constraints.iter().map(|c| c.0.iter().map(|o| o.len()).sum::<usize>()).sum::<usize>()
				+ cs.zero_constraints.iter().map(|c| c.0.iter().map(|o| o.len()).sum::<usize>()).sum::<usize>();
			println!("STAGE constraint system deserialized: {} AND, {} ZERO, {terms} operand terms; {} MB", cs.and_constraints.len(), cs.zero_constraints.len(), rss());
			let cs2 = cs.clone();
			println!("STAGE one more copy of the constraint system {} MB", rss());
			drop(cs2);
			let verifier = yugen_proof_b2::params::Row::of_build(rate).zk_verifier(cs, false);
			println!("STAGE zk verifier set up {} MB", rss());
			let prover = ZKProver::<OptimalPackedChallenge, StdHashSuite>::setup(&verifier).unwrap();
			println!("STAGE zk prover set up {} MB", rss());
			drop(verifier);
			drop(bytes);
			let _ = prover;
		}
		#[cfg(feature = "recursion")]
		"rec" => {
			let rate: usize = a[2].parse().unwrap();
			let cs = match a[3].as_str() {
				"tiny" => {
					let b = binius_frontend::CircuitBuilder::new();
					let mut s: [binius_frontend::Wire; 25] = std::array::from_fn(|_| b.add_inout());
					for _ in 0..8 {
						binius_circuits::keccak::permutation::keccak_f1600(&b, &mut s);
					}
					let o = b.add_inout();
					b.assert_eq("o", s[0], o);
					let c = b.build();
					stat("tiny", &c);
					c.constraint_system().clone()
				}
				"falcon" => {
					let f = build_falcon_only(Config::default());
					stat("falcon", &f.circuit);
					f.circuit.constraint_system().clone()
				}
				_ => {
					let st = statement::build(None);
					stat("wallet/mode0", &st.circuit);
					st.circuit.constraint_system().clone()
				}
			};
			println!("STAGE inner circuit {} MB", rss());
			let verifier = yugen_proof_b2::params::Row::of_build(rate).verifier(cs);
			let fri = verifier.fri_params();
			println!("FRI inner: rate 1/{} oracles {} index_bits {}", 1 << rate, fri.n_oracles(), fri.index_bits());
			let t = Instant::now();
			let rec = RecursiveCircuit::build_with(verifier, Discharge::Deferred).unwrap();
			println!("BUILD recursive circuit {:.3}s {} MB", t.elapsed().as_secs_f64(), rss());
			let rows = stat("recursive(deferred)", rec.circuit());
			println!("REC {} rate 1/{}: rows {rows}", a[3], 1 << rate);
			let _ = VerifierTranscript::new(StdChallenger::default(), Vec::new());
		}
		_ => panic!("usage"),
	}
}
