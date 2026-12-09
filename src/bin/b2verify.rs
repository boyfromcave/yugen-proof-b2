//! b2verify: the System B node-proof verifier as a separate process (docs/b2verify.md).
//!
//!   b2verify node <plan dir> <rate> <auth mode> <kind> <inout file> <proof file> [<digest hex>]
//!   b2verify root <plan dir> <rate> <auth mode> <kind> <inout file> <proof file> [<digest hex>]
//!   b2verify batch <plan dir> <rate> <auth mode> <job file>
//!   b2verify serve <plan dir> <rate> <auth mode>
//!
//! kind: t0 | t | i | i0. Prints one line per proof, `ACCEPT <label>` or `REJECT <label>: <reason>`.
//! Exit code: 0 all accepted, 1 any rejected, 2 usage or plan error.
//! Job file lines: `node|root <kind> <inout file> <proof file> [<digest hex>]`; `#` comments.
//! `serve`: the persistent verifier (see [`serve`]): the root verifier loaded once, `READY`, then
//! one job line on stdin answered by one line on stdout, until stdin closes.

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

/// The CPU features a build with ycash6's helper flags (`contrib/yugen-leafverify/.cargo/config.toml`)
/// is compiled for: on x86-64 PCLMULQDQ and SSE4.1, on aarch64 Linux AES and PMULL. Only checked when
/// the build enabled them; read from the CPU, not with `is_x86_feature_detected!` (which answers
/// from the build's own flags). A CPU without them would stop on an illegal instruction mid-check.
fn missing_cpu_features() -> Option<&'static str> {
	#[cfg(all(target_arch = "x86_64", target_feature = "pclmulqdq"))]
	{
		// CPUID leaf 1, ECX: bit 1 PCLMULQDQ, bit 19 SSE4.1.
		let ecx = std::arch::x86_64::__cpuid(1).ecx;
		if ecx & (1 << 1) == 0 || ecx & (1 << 19) == 0 {
			return Some("x86-64 with PCLMULQDQ and SSE4.1");
		}
	}
	#[cfg(all(target_arch = "aarch64", target_os = "linux", target_feature = "aes"))]
	{
		unsafe extern "C" {
			fn getauxval(kind: std::os::raw::c_ulong) -> std::os::raw::c_ulong;
		}
		const AT_HWCAP: std::os::raw::c_ulong = 16;
		let hwcap = unsafe { getauxval(AT_HWCAP) };
		if hwcap & (1 << 3) == 0 || hwcap & (1 << 4) == 0 {
			return Some("aarch64 with AES and PMULL");
		}
	}
	None
}

fn main() {
	let missing = missing_cpu_features();
	// `b2verify cpu`: the start-up probe (ycashd runs it at init): `OK` and exit 0 when this CPU
	// has what the build needs, a `FAIL cpu: ...` line on stdout and exit 2 otherwise.
	if std::env::args().nth(1).as_deref() == Some("cpu") {
		match missing {
			None => {
				println!("OK");
				std::process::exit(0)
			}
			Some(need) => {
				println!("FAIL cpu: this b2verify needs {need}; this CPU lacks it");
				std::process::exit(2)
			}
		}
	}
	if let Some(need) = missing {
		fail(&format!("this build needs {need}; this CPU lacks it"));
	}
	let a: Vec<String> = std::env::args().collect();
	if a.len() < 5 {
		fail("usage: b2verify node|root <plan dir> <rate> <auth mode> <kind> <inout> <proof> [<digest>] | b2verify batch <plan dir> <rate> <auth mode> <job file>");
	}
	let rate: usize = a[3].parse().unwrap_or_else(|_| fail("rate"));
	let mode: u8 = a[4].parse().unwrap_or_else(|_| fail("auth mode"));
	if a[1] == "serve" {
		if a.len() != 5 {
			fail("usage: b2verify serve <plan dir> <rate> <auth mode>");
		}
		serve(&a[2], rate, mode);
		return;
	}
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
		x => fail(&format!("mode {x}: node | root | batch | serve")),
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
		let line = answer(j, |j, inout, proof| match (&root, j.root) {
			(Some(r), true) => r.verify(j.kind, inout, proof, j.digest.as_ref()),
			(Some(r), false) => r.verify_node(j.kind, inout, proof, j.digest.as_ref()),
			(None, _) => nodes[&(j.kind as u8)].verify(inout, proof, j.digest.as_ref()),
		});
		all &= line.starts_with("ACCEPT ");
		println!("{line}");
	}
	std::process::exit(if all { 0 } else { 1 })
}

fn label(j: &Job) -> String {
	format!("{} {:?} {}", if j.root { "root" } else { "node" }, j.kind, j.proof)
}

/// The one output line for `j`: `ACCEPT <label>` or `REJECT <label>: <reason>`.
fn answer(j: &Job, check: impl FnOnce(&Job, &[binius_core::word::Word], &[u8]) -> Result<(), String>) -> String {
	let result = (|| {
		let inout = read_inout(&j.inout)?;
		let proof = std::fs::read(&j.proof).map_err(|e| format!("{}: {e}", j.proof))?;
		check(j, &inout, &proof)
	})();
	match result {
		Ok(()) => format!("ACCEPT {}", label(j)),
		Err(e) => format!("REJECT {}: {}", label(j), e.replace('\n', " ")),
	}
}

/// `serve`: the persistent verifier (the bundler's System B checks, yugen-bundler `b2proc`). Loads
/// the plan and the root verifier once (it serves every kind, `node` and `root`, at the root's
/// footprint: 9.57 GB, "Footprint" in docs/b2verify.md), prints `READY`, then reads one job a line
/// on stdin (the `batch` job form, `node|root <kind> <inout> <proof> [<digest hex>]`) and answers
/// each with exactly one flushed stdout line: `ACCEPT <label>` or `REJECT <label>: <reason>`, as the
/// one-shot calls print. A malformed job line is a `REJECT` line; a panic while checking answers
/// `REJECT <label>: panic` and then exits 3 (its state is not relied on after a panic). EOF on stdin ends it with exit 0. A plan or
/// build error exits 2 before `READY`. One job at a time: run N processes for N workers.
fn serve(dir: &str, rate: usize, mode: u8) {
	use std::io::{BufRead, Write};
	let plan = Plan::load(dir, rate, mode).unwrap_or_else(|e| fail(&format!("plan: {e}")));
	let root = RootVerifier::new(plan, LEAF_RATE).unwrap_or_else(|e| fail(&format!("root verifier: {e}")));
	let stdout = std::io::stdout();
	let mut out = stdout.lock();
	if writeln!(out, "READY").and_then(|_| out.flush()).is_err() {
		std::process::exit(2)
	}
	for line in std::io::stdin().lock().lines() {
		let Ok(line) = line else { break };
		let line = line.trim();
		if line.is_empty() || line.starts_with('#') {
			continue;
		}
		let reply = match parse_job(&line.split_whitespace().collect::<Vec<_>>()) {
			Err(e) => format!("REJECT job: {e}"),
			Ok(j) => std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
				answer(&j, |j, inout, proof| if j.root { root.verify(j.kind, inout, proof, j.digest.as_ref()) } else { root.verify_node(j.kind, inout, proof, j.digest.as_ref()) })
			}))
			.unwrap_or_else(|_| format!("REJECT {}: panic", label(&j))),
		};
		let panicked = reply.ends_with(": panic");
		if writeln!(out, "{reply}").and_then(|_| out.flush()).is_err() {
			break;
		}
		// The verifier's state after a panic is not relied on: answer, then exit (the caller
		// starts a new process).
		if panicked {
			std::process::exit(3);
		}
	}
}
