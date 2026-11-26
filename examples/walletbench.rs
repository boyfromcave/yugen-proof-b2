//! Memory of the wallet's prover, by stage (`docs/wallet-memory.md`). Run through
//! `bench/walletmem.sh` (native, `/usr/bin/time -l`) or `bench/run-wasi-wallet.mjs` (wasm32).
//!
//!   walletbench baseline <log_inv_rate>     the path before the stored keys: circuit builder,
//!                                           witness, `ZkLeaf::setup` (the shipped layout), prove
//!   walletbench make <log_inv_rate> <dir>   release side: writes the prover key, its manifest
//!                                           and one witness
//!   walletbench prove <dir> [verify]        wallet side: loads the key, reads a ready witness,
//!                                           proves twice; `verify` sets an ordinary verifier
//!                                           up afterwards and checks
//!   walletbench wallet <dir> [verify]       the whole wallet: loads the key and the stored
//!                                           witness generator, fills the witness from the
//!                                           input words, proves twice
//!
//! Three readings a stage:
//!   footprint  the operating system's `phys_footprint` of this process (macOS; what
//!              `/usr/bin/time -l` calls "peak memory footprint" is its maximum). In wasm32: the
//!              size of the linear memory, which never shrinks.
//!   live       bytes allocated and not freed (a counting global allocator).
//!   high       the largest `live` since the previous stage line.
//! `WALLETBENCH_SPANS=1` prints, for every tracing span of the prover that raised the
//! process's high-water mark, the mark when the span closed.

use std::{
	alloc::{GlobalAlloc, Layout, System},
	sync::atomic::{AtomicUsize, Ordering::Relaxed},
	time::Instant,
};

use binius_core::{constraint_system::ValueVec, word::Word};
use yugen_proof_b2::{
	artefact::{Expected, WalletProver, WitnessGen, input_values, write_prover_key},
	params::Row,
	prove::{StatementId, WALLET_MODE0, ZkLeaf},
	statement,
	witness::{Public, Witness, fill},
};

struct Counting;
static LIVE: AtomicUsize = AtomicUsize::new(0);
static HIGH: AtomicUsize = AtomicUsize::new(0);
/// Never reset: the process's high-water mark of live bytes.
static TOP: AtomicUsize = AtomicUsize::new(0);

fn count(add: usize) {
	let now = LIVE.fetch_add(add, Relaxed) + add;
	HIGH.fetch_max(now, Relaxed);
	TOP.fetch_max(now, Relaxed);
}

unsafe impl GlobalAlloc for Counting {
	unsafe fn alloc(&self, l: Layout) -> *mut u8 {
		let p = unsafe { System.alloc(l) };
		if !p.is_null() {
			count(l.size());
		}
		p
	}
	unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
		let p = unsafe { System.alloc_zeroed(l) };
		if !p.is_null() {
			count(l.size());
		}
		p
	}
	unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
		unsafe { System.dealloc(p, l) };
		LIVE.fetch_sub(l.size(), Relaxed);
	}
	unsafe fn realloc(&self, p: *mut u8, l: Layout, new: usize) -> *mut u8 {
		let q = unsafe { System.realloc(p, l, new) };
		if !q.is_null() {
			if new >= l.size() {
				count(new - l.size());
			} else {
				LIVE.fetch_sub(l.size() - new, Relaxed);
			}
		}
		q
	}
}

#[global_allocator]
static ALLOC: Counting = Counting;

#[cfg(target_os = "macos")]
fn footprint() -> (u64, u64) {
	// `proc_pid_rusage(pid, RUSAGE_INFO_V4, buf)`: `ri_phys_footprint` is the eighth 64-bit
	// field after the 16-byte identifier, `ri_lifetime_max_phys_footprint` the twenty-ninth.
	unsafe extern "C" {
		fn proc_pid_rusage(pid: i32, flavor: i32, buffer: *mut u64) -> i32;
	}
	let mut buf = [0u64; 64];
	if unsafe { proc_pid_rusage(std::process::id() as i32, 4, buf.as_mut_ptr()) } != 0 {
		return (0, 0);
	}
	(buf[2 + 7], buf[2 + 28])
}

#[cfg(target_family = "wasm")]
fn footprint() -> (u64, u64) {
	let b = core::arch::wasm32::memory_size(0) as u64 * 65536;
	(b, b)
}

#[cfg(not(any(target_os = "macos", target_family = "wasm")))]
fn footprint() -> (u64, u64) {
	(0, 0)
}

const MB: f64 = 1048576.0;

fn stage(name: &str) {
	let (now, max) = footprint();
	println!(
		"STAGE {name}: footprint {:.1} MB (max {:.1}), live {:.1} MB, high {:.1} MB",
		now as f64 / MB,
		max as f64 / MB,
		LIVE.load(Relaxed) as f64 / MB,
		HIGH.swap(LIVE.load(Relaxed), Relaxed) as f64 / MB
	);
}

mod spans {
	//! A tracing subscriber that reports the spans in which the high-water mark moved.
	use std::sync::{
		Mutex,
		atomic::{AtomicU64, AtomicUsize, Ordering::Relaxed},
	};

	use tracing::{Metadata, span};

	pub struct Marks {
		next: AtomicU64,
		names: Mutex<Vec<(&'static str, usize)>>,
		reported: AtomicUsize,
	}

	impl Marks {
		pub fn new() -> Self {
			Marks { next: AtomicU64::new(1), names: Mutex::new(vec![("", 0)]), reported: AtomicUsize::new(0) }
		}
	}

	impl tracing::Subscriber for Marks {
		fn enabled(&self, m: &Metadata<'_>) -> bool {
			m.is_span()
		}
		fn new_span(&self, a: &span::Attributes<'_>) -> span::Id {
			let id = self.next.fetch_add(1, Relaxed);
			let mut n = self.names.lock().unwrap();
			if n.len() <= id as usize {
				n.resize(id as usize + 1, ("", 0));
			}
			n[id as usize] = (a.metadata().name(), 0);
			span::Id::from_u64(id)
		}
		fn record(&self, _: &span::Id, _: &span::Record<'_>) {}
		fn record_follows_from(&self, _: &span::Id, _: &span::Id) {}
		fn event(&self, _: &tracing::Event<'_>) {}
		fn enter(&self, id: &span::Id) {
			self.names.lock().unwrap()[id.into_u64() as usize].1 = super::TOP.load(Relaxed);
		}
		fn exit(&self, id: &span::Id) {
			let (name, at_enter) = self.names.lock().unwrap()[id.into_u64() as usize];
			let top = super::TOP.load(Relaxed);
			if top > at_enter && top > self.reported.swap(top, Relaxed) {
				println!(
					"SPAN {name}: high-water {:.1} MB (was {:.1} at entry), live at exit {:.1} MB",
					top as f64 / super::MB,
					at_enter as f64 / super::MB,
					super::LIVE.load(Relaxed) as f64 / super::MB
				);
			}
		}
	}
}

fn instance() -> (Public, Witness) {
	let dir = std::env::var("YUGEN_VECTORS").unwrap_or_else(|_| format!("{}/vectors", env!("CARGO_MANIFEST_DIR")));
	let path = format!("{dir}/statement.json");
	let v: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
	let v = v["vectors"].as_array().unwrap().iter().find(|v| v["name"] == "valid-shape-1").unwrap().clone();
	(Public::from_json(&v["public"]).unwrap(), Witness::from_json(&v["witness"]).unwrap())
}

fn main() {
	let a: Vec<String> = std::env::args().collect();
	if std::env::var("WALLETBENCH_SPANS").is_ok() {
		tracing::subscriber::set_global_default(spans::Marks::new()).unwrap();
	}
	stage("start");
	match a[1].as_str() {
		"baseline" => {
			let rate: usize = a[2].parse().unwrap();
			let (public, witness) = instance();
			let st = statement::build(None);
			stage("circuit built (the builder's gate graph)");
			let values = fill(&st, &public, &witness.raw(&public)).unwrap();
			stage("witness filled");
			let leaf = ZkLeaf::setup(WALLET_MODE0, st.circuit.constraint_system(), rate);
			stage("ZkLeaf::setup (verifier with the wrapper circuit, prover)");
			let words: Vec<Word> = public.words().into_iter().map(Word::from_u64).collect();
			for i in 0..2 {
				let t = Instant::now();
				let proof = leaf.prove(&values);
				stage(&format!("proof {i} ({} B, {:.3} s)", proof.len(), t.elapsed().as_secs_f64()));
				if i == 1 {
					leaf.verify_words(&words, &proof).unwrap();
					stage("verified");
				}
			}
		}
		"make" => {
			let (rate, dir): (usize, &str) = (a[2].parse().unwrap(), &a[3]);
			let (public, witness) = instance();
			let st = statement::build(None);
			let values = fill(&st, &public, &witness.raw(&public)).unwrap();
			let cs = st.circuit.constraint_system();
			let row = Row::of_build(rate);
			let mut id = StatementId::with_row(WALLET_MODE0, cs, row, true);
			id.wrapper_derives_public = true;
			let verifier = row.zk_verifier(cs.clone(), true);
			let file = std::io::BufWriter::new(std::fs::File::create(format!("{dir}/prover.key")).unwrap());
			let key_digest = write_prover_key(&id, &verifier, file).unwrap();
			let mut manifest = Vec::new();
			manifest.extend_from_slice(&id.cs_digest);
			manifest.extend_from_slice(&key_digest);
			manifest.push(rate as u8);
			let generator = WitnessGen::of_statement(&st).to_bytes();
			manifest.extend_from_slice(&WitnessGen::digest(&generator));
			std::fs::write(format!("{dir}/witness.gen"), &generator).unwrap();
			let inputs: Vec<u8> = input_values(&public, &witness.raw(&public)).iter().flat_map(|x| x.to_le_bytes()).collect();
			std::fs::write(format!("{dir}/inputs.bin"), &inputs).unwrap();
			println!("MAKE witness.gen {} B, inputs {} B", generator.len(), inputs.len());
			std::fs::write(format!("{dir}/key.manifest"), manifest).unwrap();
			let mut w = Vec::new();
			w.extend_from_slice(&(cs.constants.len() as u64).to_le_bytes());
			w.extend_from_slice(&(values.public().len() as u64).to_le_bytes());
			for x in values.public().iter().chain(values.non_public()) {
				w.extend_from_slice(&x.as_u64().to_le_bytes());
			}
			std::fs::write(format!("{dir}/witness.bin"), &w).unwrap();
			println!(
				"MAKE prover.key {} B, witness {} B",
				std::fs::metadata(format!("{dir}/prover.key")).unwrap().len(),
				w.len()
			);
		}
		"prove" | "wallet" => {
			let dir = &a[2];
			let m = std::fs::read(format!("{dir}/key.manifest")).unwrap();
			let row = Row::of_build(m[64] as usize);
			let expected = Expected {
				id: StatementId {
					circuit: WALLET_MODE0,
					cs_digest: m[..32].try_into().unwrap(),
					zero_knowledge: true,
					wrapper_derives_public: true,
					row,
				},
				key_digest: m[32..64].try_into().unwrap(),
			};
			let t = Instant::now();
			let prover = WalletProver::load(std::path::Path::new(&format!("{dir}/prover.key")), &expected).unwrap();
			stage(&format!("prover key loaded ({:.3} s)", t.elapsed().as_secs_f64()));
			let values = if a[1] == "wallet" {
				let bytes = std::fs::read(format!("{dir}/witness.gen")).unwrap();
				let generator = WitnessGen::from_bytes(&bytes, m[65..97].try_into().unwrap()).unwrap();
				drop(bytes);
				stage("witness generator loaded");
				let inputs: Vec<u64> = std::fs::read(format!("{dir}/inputs.bin")).unwrap().chunks(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
				let t = Instant::now();
				let values = generator.fill(&inputs, prover.constraint_system()).unwrap();
				println!("FILL {:.3} s (evaluation and the check against the constraint system)", t.elapsed().as_secs_f64());
				values
			} else {
				let w = std::fs::read(format!("{dir}/witness.bin")).unwrap();
				let n_const = u64::from_le_bytes(w[0..8].try_into().unwrap()) as usize;
				let n_public = u64::from_le_bytes(w[8..16].try_into().unwrap()) as usize;
				let words: Vec<Word> = w[16..].chunks(8).map(|c| Word::from_u64(u64::from_le_bytes(c.try_into().unwrap()))).collect();
				ValueVec::new_from_data(n_const, &words[..n_public], &words[n_public..])
			};
			stage("witness ready");
			let mut last = Vec::new();
			for i in 0..2 {
				let t = Instant::now();
				last = prover.prove(&values);
				stage(&format!("proof {i} ({} B, {:.3} s)", last.len(), t.elapsed().as_secs_f64()));
			}
			if a.get(3).map(String::as_str) == Some("verify") {
				let leaf = ZkLeaf::setup_row(WALLET_MODE0, prover.constraint_system(), row, true);
				assert_eq!(leaf.id, expected.id);
				leaf.verify_words(values.inout(), &last).unwrap();
				println!("VERIFIED by a verifier set up from the constraint system");
			}
		}
		_ => panic!("usage"),
	}
	println!("TOP live high-water of the process {:.1} MB", TOP.load(Relaxed) as f64 / MB);
}
