//! Task F-2 for system B (SPEC-134, spec section 6 F-2): the 0.4 mode-0 leaf under T1 and T1b,
//! built and proven (not counted by parts as `f2count` did): AND / BMUL / ZERO rows, committed
//! words, Keccak-f calls, the zero-knowledge leaf's prove and verify times (best of `REPS`, default
//! 3) and its proof size at the build's leaf rate (log inverse rate `RATE`, default 3).
//!
//!   f2t1b            prints one `F2B` line a shape

use std::time::Instant;

use binius_core::word::Word;
use binius_frontend::CircuitStat;
use serde_json::Value;
use yugen_proof_b2::{
	cx::Config,
	prove::ZkLeaf,
	sponge, statement04,
	witness04::{Public, Witness, fill},
};

fn vector(file: &str, name: &str) -> (Public, Witness) {
	let path = format!("{}/vectors/0.4.5/{file}.json", env!("CARGO_MANIFEST_DIR"));
	let v: Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
	let v = v["vectors"].as_array().unwrap().iter().find(|v| v["name"] == name).unwrap().clone();
	(Public::from_json(&v["public"]).unwrap(), Witness::from_json(&v["witness"]).unwrap())
}

fn main() {
	let rate: usize = std::env::var("RATE").ok().map_or(3, |r| r.parse().unwrap());
	let reps: usize = std::env::var("REPS").ok().map_or(3, |r| r.parse().unwrap());
	for (shape, t1b, file, name) in [("T1", false, "statement", "valid-shape-1"), ("T1b", true, "statement_t1b", "t1b-valid-shape-1")] {
		let _ = sponge::take_keccak_calls();
		let st = statement04::build_tree(Config::default(), t1b);
		let keccak = sponge::take_keccak_calls();
		let s = CircuitStat::collect(&st.circuit);
		let cs = st.circuit.constraint_system();
		let committed = cs.n_private + cs.n_inout;
		let (p, w) = vector(file, name);
		let values = fill(&st, &p, &w.raw_tree(&p, t1b)).unwrap();
		let words = p.words().into_iter().map(Word::from_u64).collect::<Vec<_>>();
		let leaf = ZkLeaf::setup("wallet/mode0/0.4/f2", cs, rate);
		let (mut prove, mut verify, mut size) = (f64::MAX, f64::MAX, 0);
		for _ in 0..reps {
			let t = Instant::now();
			let proof = leaf.prove(&values);
			prove = prove.min(t.elapsed().as_secs_f64());
			let t = Instant::now();
			leaf.verify_words(&words, &proof).unwrap();
			verify = verify.min(t.elapsed().as_secs_f64() * 1e3);
			size = proof.len();
		}
		println!(
			"F2B shape={shape} AND={} BMUL={} ZERO={} IMUL={} committed_words={} (2^{:.2}) keccak_f={keccak} rate=1/{} prove_s={prove:.3} verify_ms={verify:.2} proof_bytes={size} threads={}",
			s.n_and_constraints, s.n_bmul_constraints, s.n_zero_constraints, s.n_imul_constraints, committed, (committed as f64).log2(), 1 << rate,
			std::env::var("RAYON_NUM_THREADS").unwrap_or_default()
		);
	}
}
