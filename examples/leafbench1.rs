//! Measurements of the mode-1 wallet leaf (`statement1`), as `leafbench prove` does for mode 0.
//! Run under `bench/guard.sh` and `/usr/bin/time -l` (see `bench/mode1.sh`).
//!
//!   leafbench1 prove <log_inv_rate> <plain|zk> <reps>
//!   leafbench1 stat

use std::time::Instant;

use binius_core::word::Word;
use binius_frontend::CircuitStat;
use yugen_proof_b2::{
	prove::{PlainLeaf, WALLET_MODE1, ZkLeaf, verify_wallet1_plain, verify_wallet1_zk},
	statement1,
	witness::Public,
	witness1::{Witness1, fill1},
};

/// The valid mode-1 vector with two real spends that `prechecks.json` accepts.
const VECTOR: &str = "valid-shape-6";

fn instance() -> (Public, Witness1) {
	let dir = std::env::var("YUGEN_VECTORS").unwrap_or_else(|_| format!("{}/vectors", env!("CARGO_MANIFEST_DIR")));
	let v: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(format!("{dir}/statement.json")).unwrap()).unwrap();
	let v = v["vectors"].as_array().unwrap().iter().find(|v| v["name"] == VECTOR).unwrap().clone();
	(Public::from_json(&v["public"]).unwrap(), Witness1::from_json(&v["witness"]).unwrap())
}

fn median(mut v: Vec<f64>) -> f64 {
	v.sort_by(|a, b| a.partial_cmp(b).unwrap());
	v[v.len() / 2]
}

fn main() {
	let a: Vec<String> = std::env::args().collect();
	let threads = std::env::var("RAYON_NUM_THREADS").unwrap_or_else(|_| "all".into());
	let t = Instant::now();
	let st = statement1::build(None);
	let build = t.elapsed().as_secs_f64();
	let s = CircuitStat::collect(&st.circuit);
	let cs = st.circuit.constraint_system();
	let terms: usize = cs.and_constraints.iter().map(|c| c.0.iter().map(|o| o.len()).sum::<usize>()).sum::<usize>()
		+ cs.zero_constraints.iter().map(|c| c.0.iter().map(|o| o.len()).sum::<usize>()).sum::<usize>();
	println!(
		"STAT {WALLET_MODE1}: AND {} IMUL {} BMUL {} ZERO {} rows(AND+BMUL+ZERO) {} words: const {} inout {} witness {} internal {} committed(witness+internal) {} operand terms {terms}",
		s.n_and_constraints,
		s.n_imul_constraints,
		s.n_bmul_constraints,
		s.n_zero_constraints,
		s.n_and_constraints + s.n_bmul_constraints + s.n_zero_constraints,
		s.n_const,
		s.n_inout,
		s.n_witness,
		s.n_internal,
		s.n_witness + s.n_internal
	);
	match a[1].as_str() {
		"stat" => {
			for rate in 1..=3 {
				let v = yugen_proof_b2::params::Row::of_build(rate).verifier(cs.clone());
				let f = v.fri_params();
				println!(
					"FRI rate 1/{}: plain oracles {} index_bits {} queries {}; log_witness_words {}",
					1 << rate,
					f.n_oracles(),
					f.index_bits(),
					f.n_test_queries(),
					v.log_witness_words()
				);
			}
		}
		"prove" => {
			let (rate, zk, reps): (usize, bool, usize) = (a[2].parse().unwrap(), a[3] == "zk", a[4].parse().unwrap());
			let (public, witness) = instance();
			let t = Instant::now();
			let values = fill1(&st, &public, &witness.raw()).unwrap();
			let fill_t = t.elapsed().as_secs_f64();
			let _words: Vec<Word> = public.words().into_iter().map(Word::from_u64).collect();
			let (mut prove_t, mut verify_t, mut size) = (Vec::new(), Vec::new(), 0);
			let t = Instant::now();
			let setup;
			if zk {
				let leaf = ZkLeaf::setup(WALLET_MODE1, cs, rate);
				setup = t.elapsed().as_secs_f64();
				for _ in 0..reps {
					let t = Instant::now();
					let proof = leaf.prove(&values);
					prove_t.push(t.elapsed().as_secs_f64());
					let t = Instant::now();
					verify_wallet1_zk(&leaf, 1, &public, &proof).unwrap();
					verify_t.push(t.elapsed().as_secs_f64());
					size = proof.len();
				}
			} else {
				let leaf = PlainLeaf::setup(WALLET_MODE1, cs, rate);
				setup = t.elapsed().as_secs_f64();
				for _ in 0..reps {
					let t = Instant::now();
					let proof = leaf.prove(&values);
					prove_t.push(t.elapsed().as_secs_f64());
					let t = Instant::now();
					verify_wallet1_plain(&leaf, 1, &public, &proof).unwrap();
					verify_t.push(t.elapsed().as_secs_f64());
					size = proof.len();
				}
			}
			let row = yugen_proof_b2::params::Row::of_build(rate);
			println!("SETUP build {build:.3}s fill {fill_t:.3}s setup {setup:.3}s");
			println!("ROW {:?} queries {} field {} bits", row.level, row.n_queries, row.field.bits());
			println!(
				"PROVE {WALLET_MODE1} {VECTOR} rate 1/{} {} threads {threads}: prove median {:.3}s (first {:.3}s, min {:.3}s) verify median {:.2}ms proof {size} B",
				1 << rate,
				if zk { "zk" } else { "plain" },
				median(prove_t.clone()),
				prove_t[0],
				prove_t.iter().cloned().fold(f64::MAX, f64::min),
				median(verify_t) * 1e3,
			);
		}
		_ => panic!("usage"),
	}
}
