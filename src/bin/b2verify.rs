//! b2verify: the System B node-proof verifier as a separate process (docs/b2verify.md).
//!
//!   b2verify node <plan dir> <rate> <auth mode> <kind> <inout file> <proof file> [<digest hex>]
//!   b2verify root <plan dir> <rate> <auth mode> <kind> <inout file> <proof file> [<digest hex>]
//!   b2verify batch <plan dir> <rate> <auth mode> <job file>
//!
//! kind: t0 | t | i | i0. Prints one line per proof, `ACCEPT <label>` or `REJECT <label>: <reason>`.
//! Exit code: 0 all accepted, 1 any rejected, 2 usage or plan error.
//! Job file lines: `node|root <kind> <inout file> <proof file> [<digest hex>]`; `#` comments.

use std::collections::HashMap;
use yugen_proof_b2::nodeverify::{Kind, NodeVerifier, Plan, RootVerifier, read_inout};

const LEAF_RATE: usize = 3;

struct Job {
	root: bool,
	kind: Kind,
	inout: String,
	proof: String,
	digest: Option<[u8; 32]>,
}

fn parse_job(f: &[&str]) -> Result<Job, String> {
	if f.len() < 4 || f.len() > 5 {
		return Err("job: node|root <kind> <inout> <proof> [<digest hex>]".into());
	}
	let root = match f[0] { "node" => false, "root" => true, x => return Err(format!("not node or root: {x}")) };
	let kind = Kind::parse(f[1]).ok_or_else(|| format!("kind {}: t0 | t | i | i0", f[1]))?;
	let digest = match f.get(4) {
		Some(h) => Some(hex::decode(h).ok().and_then(|v| <[u8; 32]>::try_from(v).ok()).ok_or("digest: 64 hex characters")?),
		None => None,
	};
	Ok(Job { root, kind, inout: f[2].into(), proof: f[3].into(), digest })
}

fn fail(msg: &str) -> ! {
	eprintln!("b2verify: {msg}");
	std::process::exit(2)
}

fn main() {
	let a: Vec<String> = std::env::args().collect();
	if a.len() < 5 {
		fail("usage: b2verify node|root <plan dir> <rate> <auth mode> <kind> <inout> <proof> [<digest>] | b2verify batch <plan dir> <rate> <auth mode> <job file>");
	}
	let rate: usize = a[3].parse().unwrap_or_else(|_| fail("rate"));
	let mode: u8 = a[4].parse().unwrap_or_else(|_| fail("auth mode"));
	let jobs: Vec<Job> = match a[1].as_str() {
		"node" | "root" => {
			let f = std::iter::once(a[1].as_str()).chain(a[5..].iter().map(|s| s.as_str())).collect::<Vec<_>>();
			vec![parse_job(&f).unwrap_or_else(|e| fail(&e))]
		}
		"batch" => {
			let path = a.get(5).unwrap_or_else(|| fail("batch: job file"));
			let text = std::fs::read_to_string(path).unwrap_or_else(|e| fail(&format!("{path}: {e}")));
			text.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with('#'))
				.map(|l| parse_job(&l.split_whitespace().collect::<Vec<_>>()).unwrap_or_else(|e| fail(&e))).collect()
		}
		x => fail(&format!("mode {x}: node | root | batch")),
	};
	let plan = || Plan::load(&a[2], rate, mode).unwrap_or_else(|e| fail(&format!("plan: {e}")));
	// One root verifier serves every root job and every node kind; otherwise one verifier a kind.
	let root = jobs.iter().any(|j| j.root).then(|| RootVerifier::new(plan(), LEAF_RATE).unwrap_or_else(|e| fail(&format!("root verifier: {e}"))));
	let mut nodes: HashMap<u8, NodeVerifier> = HashMap::new();
	if root.is_none() {
		for j in &jobs {
			if !nodes.contains_key(&(j.kind as u8)) {
				nodes.insert(j.kind as u8, NodeVerifier::new(plan(), j.kind).unwrap_or_else(|e| fail(&format!("node verifier: {e}"))));
			}
		}
	}
	let mut all = true;
	for j in &jobs {
		let label = format!("{} {:?} {}", if j.root { "root" } else { "node" }, j.kind, j.proof);
		let result = (|| {
			let inout = read_inout(&j.inout)?;
			let proof = std::fs::read(&j.proof).map_err(|e| format!("{}: {e}", j.proof))?;
			match (&root, j.root) {
				(Some(r), true) => r.verify(j.kind, &inout, &proof, j.digest.as_ref()),
				(Some(r), false) => r.verify_node(j.kind, &inout, &proof, j.digest.as_ref()),
				(None, _) => nodes[&(j.kind as u8)].verify(&inout, &proof, j.digest.as_ref()),
			}
		})();
		match result {
			Ok(()) => println!("ACCEPT {label}"),
			Err(e) => { all = false; println!("REJECT {label}: {e}") }
		}
	}
	std::process::exit(if all { 0 } else { 1 })
}
