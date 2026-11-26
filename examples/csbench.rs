//! Proves a stored constraint system with a stored witness under the build's row: the cost of a
//! node-size circuit in whichever challenge field the build has.
//!
//!   csbench <constraint system file> <witness file> <log_inv_rate>
//!
//! The files are the ones `recbench slot` writes (`slot.cs`, `slot-<i>.wit`): a constraint
//! system and its witness are words and do not depend on the challenge field, so the same pair
//! is proven by the pin's build and by the `cat1` build.

use std::time::Instant;

use binius_core::{
	constraint_system::{ConstraintSystem, ValueVec},
	word::Word,
};
use binius_field::arch::OptimalPackedChallenge;
use binius_hash::StdHashSuite;
use binius_prover::Prover;
use binius_transcript::{ProverTranscript, VerifierTranscript};
use binius_utils::DeserializeBytes;
use binius_verifier::config::StdChallenger;
use yugen_proof_b2::params::Row;

#[global_allocator]
static ALLOC: yugen_proof_b2::memprof::Counting = yugen_proof_b2::memprof::Counting;

fn ps(field: &str) -> String {
	let out = std::process::Command::new("ps").args(["-o", &format!("{field}="), "-p", &std::process::id().to_string()]).output().unwrap();
	String::from_utf8_lossy(&out.stdout).trim().to_string()
}

fn rss() -> u64 {
	ps("rss").parse::<u64>().unwrap_or(0) / 1024
}

fn cpu() -> f64 {
	// user + system seconds of this process
	let t = ps("time");
	let mut parts = t.rsplit(':');
	let s: f64 = parts.next().and_then(|x| x.parse().ok()).unwrap_or(0.0);
	let m: f64 = parts.next().and_then(|x| x.parse().ok()).unwrap_or(0.0);
	let h: f64 = parts.next().and_then(|x| x.parse().ok()).unwrap_or(0.0);
	h * 3600.0 + m * 60.0 + s
}

/// Processor seconds by tracing span of the prover (anatomy of a node proof, parameters 9.1).
/// A span's figure is the whole process's user and system time between its entry and exit on
/// the entering thread, so it is meaningful for the sequential phases of one proof.
mod prof {
	use std::{collections::HashMap, sync::Mutex, time::Instant};

	use tracing::{Id, Metadata, Subscriber, span};

	#[repr(C)]
	struct Timeval {
		sec: i64,
		usec: i32,
	}
	#[repr(C)]
	struct Rusage {
		utime: Timeval,
		stime: Timeval,
		rest: [i64; 14],
	}
	unsafe extern "C" {
		fn getrusage(who: i32, usage: *mut Rusage) -> i32;
	}
	pub fn cpu() -> f64 {
		let mut r = Rusage { utime: Timeval { sec: 0, usec: 0 }, stime: Timeval { sec: 0, usec: 0 }, rest: [0; 14] };
		unsafe { getrusage(0, &mut r) };
		r.utime.sec as f64 + r.stime.sec as f64 + (r.utime.usec as f64 + r.stime.usec as f64) * 1e-6
	}

	#[derive(Default)]
	struct State {
		names: Vec<&'static str>,
		open: HashMap<u64, (Instant, f64, usize)>,
		depth: usize,
		// name -> (calls, wall, cpu, depth at first entry, order)
		total: HashMap<&'static str, (u64, f64, f64, usize, usize)>,
	}
	impl Subscriber for &'static Lazy {
		fn enabled(&self, _: &Metadata<'_>) -> bool {
			true
		}
		fn new_span(&self, attrs: &span::Attributes<'_>) -> Id {
			let mut s = self.0.lock().unwrap();
			s.names.push(attrs.metadata().name());
			Id::from_u64(s.names.len() as u64)
		}
		fn record(&self, _: &Id, _: &span::Record<'_>) {}
		fn record_follows_from(&self, _: &Id, _: &Id) {}
		fn event(&self, _: &tracing::Event<'_>) {}
		fn enter(&self, id: &Id) {
			if rayon_worker() {
				return;
			}
			let mut s = self.0.lock().unwrap();
			let d = s.depth;
			s.open.insert(id.into_u64(), (Instant::now(), cpu(), d));
			s.depth += 1;
		}
		fn exit(&self, id: &Id) {
			if rayon_worker() {
				return;
			}
			let mut s = self.0.lock().unwrap();
			if let Some((t, c, d)) = s.open.remove(&id.into_u64()) {
				s.depth = d;
				let name = s.names[id.into_u64() as usize - 1];
				let order = s.total.len();
				let e = s.total.entry(name).or_insert((0, 0.0, 0.0, d, order));
				e.0 += 1;
				e.1 += t.elapsed().as_secs_f64();
				e.2 += cpu() - c;
			}
		}
	}
	fn rayon_worker() -> bool {
		std::thread::current().name().is_some_and(|n| n.starts_with("rayon")) || MAIN.get().is_some_and(|m| *m != std::thread::current().id())
	}
	static MAIN: std::sync::OnceLock<std::thread::ThreadId> = std::sync::OnceLock::new();
	pub struct Lazy(Mutex<State>);
	pub fn install() -> &'static Lazy {
		MAIN.set(std::thread::current().id()).ok();
		let lazy: &'static Lazy = Box::leak(Box::new(Lazy(Mutex::new(State::default()))));
		tracing::subscriber::set_global_default(lazy).ok();
		lazy
	}
	impl Lazy {
		pub fn report(&self) {
			let mut s = self.0.lock().unwrap();
			let mut rows: Vec<_> = s.total.drain().collect();
			rows.sort_by_key(|r| r.1.4);
			for (name, (calls, wall, cpu, depth, _)) in rows {
				println!("SPAN {}{name}: calls {calls}, wall {wall:.3} s, cpu {cpu:.3} s", "  ".repeat(depth));
			}
		}
	}
}

fn main() {
	// CSBENCH_DIRECT=1: large blocks are mapped and unmapped directly (memprof::direct_large) and
	// the constraint system file is mapped, not read.
	let direct = std::env::var("CSBENCH_DIRECT").is_ok();
	if direct {
		yugen_proof_b2::memprof::direct_large();
	}
	// CSBENCH_MEM=1: the memory anatomy (`memprof`); CSBENCH_SPANS=1: processor seconds by span.
	// One subscriber a process: the memory anatomy wins. CSBENCH_NOVERIFY=1 stops after the proof.
	let mem = std::env::var("CSBENCH_MEM").is_ok().then(yugen_proof_b2::memprof::install);
	let profiler = (mem.is_none() && std::env::var("CSBENCH_SPANS").is_ok()).then(prof::install);
	let a: Vec<String> = std::env::args().collect();
	let rate: usize = a[3].parse().unwrap();
	let row = Row::of_build(rate);
	let load = yugen_proof_b2::memprof::phase("load the constraint system");
	let arena = yugen_proof_b2::memprof::arena();
	let cs = if direct {
		let bytes = yugen_proof_b2::memprof::MappedFile::open(&a[1]).unwrap();
		ConstraintSystem::deserialize(&bytes[..]).unwrap()
	} else {
		let bytes = std::fs::read(&a[1]).unwrap();
		ConstraintSystem::deserialize(&bytes[..]).unwrap()
	};
	drop(arena);
	drop(load);
	println!(
		"CS AND {} BMUL {} IMUL {} ZERO (padded) {}; {} MB after load",
		cs.n_and_constraints(), cs.n_bmul_constraints(), cs.n_imul_constraints(), cs.log_zero_constraints().map_or(0, |l| 1usize << l), rss()
	);
	let noverify = std::env::var("CSBENCH_NOVERIFY").is_ok();
	let t = Instant::now();
	let fast = (!noverify).then(|| yugen_proof_b2::wiring::FastWiring::new(&cs));
	println!("TABLES grouped wiring evaluator: {:.2}s, {} MB", t.elapsed().as_secs_f64(), rss());
	let load = yugen_proof_b2::memprof::phase("load the witness");
	let wit = std::fs::read(&a[2]).unwrap();
	let words: Vec<Word> = wit.chunks_exact(8).map(|c| Word(u64::from_le_bytes(c.try_into().unwrap()))).collect();
	let n_inout = words[0].0 as usize;
	let (inout, rest) = words[1..].split_at(n_inout);
	let values: ValueVec = cs.value_vec_from_data(inout, rest);
	drop(wit);
	drop(words);
	drop(load);
	let (t, c) = (Instant::now(), cpu());
	let setup = yugen_proof_b2::memprof::phase("prover set-up (keys)");
	let verifier = row.verifier_deferring_wiring(cs);
	let prover = Prover::<OptimalPackedChallenge, StdHashSuite>::setup(verifier.clone()).unwrap();
	// CSBENCH_POOL=release: working buffers go back to the system when dropped (change 37).
	if std::env::var("CSBENCH_POOL").is_ok_and(|v| v == "release") {
		prover.pool().set_release(true);
	}
	drop(setup);
	println!("SETUP {:.2}s wall {:.2}s cpu, {} MB", t.elapsed().as_secs_f64(), cpu() - c, rss());
	let (t, c) = (Instant::now(), cpu());
	let mut transcript = ProverTranscript::new(StdChallenger::default());
	// CSBENCH_ONCE=1: the consuming prover (change 38); the verifier's reference to the
	// constraint system is dropped first so that the system is freed (no verification after).
	let once = std::env::var("CSBENCH_ONCE").is_ok();
	let (prover, verifier) = if once {
		assert!(noverify, "CSBENCH_ONCE needs CSBENCH_NOVERIFY");
		drop(verifier);
		prover.prove_once(&values, &mut transcript).unwrap();
		(None, None)
	} else {
		prover.prove(&values, &mut transcript).unwrap();
		(Some(prover), Some(verifier))
	};
	let proof = transcript.finalize();
	println!(
		"PROVE {:?} field {} bits, rate 1/{}, {} queries, threads {}: {:.2}s wall, {:.2} core-seconds, proof {} bytes, {} MB resident after",
		row.level, row.field.bits(), 1 << rate, row.n_queries, std::env::var("RAYON_NUM_THREADS").unwrap_or_else(|_| "all".into()),
		t.elapsed().as_secs_f64(), cpu() - c, proof.len(), rss()
	);
	if let Some(p) = profiler {
		p.report();
	}
	if let Some(m) = mem {
		m.report();
	}
	let (now, life) = yugen_proof_b2::memprof::footprint();
	println!("FOOTPRINT after the proof {:.2} GiB, largest so far {:.2} GiB", now as f64 / (1u64 << 30) as f64, life as f64 / (1u64 << 30) as f64);
	if noverify {
		return;
	}
	let fast = fast.unwrap();
	drop(prover);
	let verifier = verifier.unwrap();
	// Verification with the wiring claim settled by the grouped evaluator (`src/wiring.rs`):
	// milliseconds before the evaluation (transcript, sumchecks), in it, and after it (opening).
	let mut times = Vec::new();
	for _ in 0..5 {
		binius_transcript::sample_census::take_phases();
		let t = Instant::now();
		let mut transcript = VerifierTranscript::new(StdChallenger::default(), proof.clone());
		let parts = yugen_proof_b2::wiring::verify_with(&verifier, values.inout(), &mut transcript, |inputs| fast.call(inputs)).unwrap();
		transcript.finalize().unwrap();
		times.push((t.elapsed().as_secs_f64() * 1e3, parts.map(|x| x * 1e3)));
	}
	let best = times.iter().cloned().fold((f64::MAX, [0.0; 3]), |a, b| if b.0 < a.0 { b } else { a });
	println!(
		"VERIFY whole {:.1} ms = reduction {:.1} + wiring evaluation {:.1} ({} terms) + opening {:.1} (best of 5; all: {:?})",
		best.0, best.1[0], best.1[1], fast.n_terms(), best.1[2], times.iter().map(|t| (t.0 * 10.0).round() / 10.0).collect::<Vec<_>>()
	);
	let mut total = (0, 0);
	for (name, elems, indices) in binius_transcript::sample_census::take_phases() {
		println!("ROW phase {name}: {elems} elements, {indices} indices");
		total = (total.0 + elems, total.1 + indices);
	}
	println!("ROW verifier sampled {} field elements and {} query indices", total.0, total.1);
}
