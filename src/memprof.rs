//! Memory anatomy of a prover run (docs/parameters.md section 12): which buffers are live in
//! which phase, by instrumentation.
//!
//! Three instruments, all switched on by [`install`] and silent otherwise:
//!
//! - [`Counting`], a global allocator that wraps the system allocator: live heap bytes, the peak
//!   of live bytes inside every phase, and a record of every allocation of [`BIG`] bytes or more
//!   (size, the phase that made it, the phase that freed it, the calling functions);
//! - the physical footprint of the process (`proc_pid_rusage`, the figure `/usr/bin/time -l`
//!   reports as "peak memory footprint": compressed pages count), read at every phase boundary
//!   and by a sampling thread, so each phase has its own peak;
//! - a `tracing` subscriber that makes the prover's spans the phases.
//!
//! A binary that wants the allocator's figures declares
//! `#[global_allocator] static A: yugen_proof_b2::memprof::Counting = yugen_proof_b2::memprof::Counting;`
//! Without [`install`] the allocator costs two atomic additions an allocation.
//!
//! Provenance: Original (the Ycash developers, 2026); a measuring tool, no protocol content.

use std::{
	alloc::{GlobalAlloc, Layout, System},
	cell::Cell,
	collections::HashMap,
	sync::{
		Mutex, OnceLock,
		atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering::Relaxed},
	},
};

use tracing::{Id, Metadata, Subscriber, span};

/// Allocations of at least this many bytes are recorded one by one.
pub const BIG: usize = 16 << 20;
const MAX_PHASES: usize = 512;

static ON: AtomicBool = AtomicBool::new(false);
static LIVE: AtomicU64 = AtomicU64::new(0);
static PHASE: AtomicUsize = AtomicUsize::new(0);
static HEAP_PEAK: [AtomicU64; MAX_PHASES] = [const { AtomicU64::new(0) }; MAX_PHASES];
static FOOT_PEAK: [AtomicU64; MAX_PHASES] = [const { AtomicU64::new(0) }; MAX_PHASES];

thread_local! {
	static INSIDE: Cell<bool> = const { Cell::new(false) };
}

struct Big {
	ptr: usize,
	size: usize,
	born: usize,
	died: Option<usize>,
	site: String,
}

static BIGS: Mutex<Vec<Big>> = Mutex::new(Vec::new());

pub struct Counting;

fn note_alloc(ptr: *mut u8, size: usize) {
	let live = LIVE.fetch_add(size as u64, Relaxed) + size as u64;
	if !ON.load(Relaxed) {
		return;
	}
	let phase = PHASE.load(Relaxed);
	HEAP_PEAK[phase].fetch_max(live, Relaxed);
	if size >= BIG && !INSIDE.with(|f| f.replace(true)) {
		let site = site();
		if let Ok(mut bigs) = BIGS.lock() {
			bigs.push(Big { ptr: ptr as usize, size, born: phase, died: None, site });
		}
		INSIDE.with(|f| f.set(false));
	}
}

fn note_free(ptr: *mut u8, size: usize) {
	LIVE.fetch_sub(size as u64, Relaxed);
	if size >= BIG && ON.load(Relaxed) && !INSIDE.with(|f| f.replace(true)) {
		if let Ok(mut bigs) = BIGS.lock() {
			if let Some(b) = bigs.iter_mut().rev().find(|b| b.ptr == ptr as usize && b.died.is_none()) {
				b.died = Some(PHASE.load(Relaxed));
			}
		}
		INSIDE.with(|f| f.set(false));
	}
}

/// The calling functions of a large allocation: the innermost frames of this workspace's crates.
fn site() -> String {
	let text = std::backtrace::Backtrace::force_capture().to_string();
	let mut names = Vec::new();
	for line in text.lines() {
		let line = line.trim();
		let Some((_, name)) = line.split_once(": ") else { continue };
		if !(name.contains("binius") || name.contains("yugen") || name.contains("bench")) || name.contains("memprof") {
			continue;
		}
		// Drop the hash suffix and the generic arguments.
		let name = name.rsplit_once("::h").map_or(name, |(n, _)| n);
		let mut short = String::new();
		let mut depth = 0;
		for ch in name.chars() {
			match ch {
				'<' => depth += 1,
				'>' => depth -= 1,
				_ if depth == 0 => short.push(ch),
				_ => {}
			}
		}
		let short = short.replace("binius_", "").replace("::{{closure}}", "{}");
		if names.last() != Some(&short) {
			names.push(short);
		}
		if names.len() == 5 {
			break;
		}
	}
	names.join(" < ")
}

/// Blocks of at least this many bytes are mapped from the system and unmapped when freed, once
/// [`direct_large`] is on.
pub const DIRECT: usize = 1 << 20;
static DIRECT_ON: AtomicBool = AtomicBool::new(false);
static DIRECT_MIN: AtomicUsize = AtomicUsize::new(DIRECT);

/// Switches direct mapping of large blocks on. **Call once, first thing in `main`, before any
/// block of [`DIRECT`] bytes exists**: a block is freed the way the switch says at that time.
///
/// Why (docs/parameters.md section 12.2, measured): the system allocator keeps freed large blocks
/// in a cache with their pages dirty, so a buffer the prover has dropped still counts in the
/// process's physical footprint; a block that is unmapped does not.
pub fn direct_large() {
	// MEMPROF_DIRECT_MIN=<bytes> moves the threshold (a measurement switch).
	if let Some(min) = std::env::var("MEMPROF_DIRECT_MIN").ok().and_then(|v| v.parse::<usize>().ok()) {
		DIRECT_MIN.store(min.max(1 << 16), Relaxed);
	}
	DIRECT_ON.store(true, Relaxed);
}

#[cfg(unix)]
mod map {
	unsafe extern "C" {
		pub fn mmap(addr: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, offset: i64) -> *mut u8;
		pub fn munmap(addr: *mut u8, len: usize) -> i32;
	}
	pub const PROT_READ: i32 = 1;
	pub const PROT_WRITE: i32 = 2;
	pub const MAP_PRIVATE: i32 = 2;
	pub const MAP_ANON: i32 = if cfg!(target_os = "macos") { 0x1000 } else { 0x20 };
	pub const MAP_FIXED: i32 = 0x10;
	pub const MAP_NORESERVE: i32 = if cfg!(target_os = "macos") { 0x40 } else { 0x4000 };
	/// Every supported page size divides this.
	pub const PAGE: usize = 1 << 16;
}

#[cfg(unix)]
fn direct(layout: &Layout) -> bool {
	layout.size() >= DIRECT_MIN.load(Relaxed) && layout.align() <= 4096 && DIRECT_ON.load(Relaxed)
}
#[cfg(not(unix))]
fn direct(_: &Layout) -> bool {
	false
}

#[cfg(unix)]
unsafe fn map_block(size: usize) -> *mut u8 {
	let len = size.next_multiple_of(map::PAGE);
	// SAFETY: an anonymous private mapping; the result is page aligned and zero filled.
	let p = unsafe { map::mmap(std::ptr::null_mut(), len, map::PROT_READ | map::PROT_WRITE, map::MAP_PRIVATE | map::MAP_ANON, -1, 0) };
	if p as isize == -1 { std::ptr::null_mut() } else { p }
}
#[cfg(unix)]
unsafe fn unmap_block(ptr: *mut u8, size: usize) {
	// SAFETY: `ptr` and the rounded length are those of `map_block`.
	unsafe { map::munmap(ptr, size.next_multiple_of(map::PAGE)) };
}
#[cfg(not(unix))]
unsafe fn map_block(_: usize) -> *mut u8 {
	std::ptr::null_mut()
}
#[cfg(not(unix))]
unsafe fn unmap_block(_: *mut u8, _: usize) {}

/// The arena of small blocks (section 12.2, reduction R-4). A constraint system is tens of
/// millions of small vectors; the system allocator does not give their pages back when they are
/// freed (measured: 0.4 GiB a slot stays in the footprint). Inside an [`arena`] scope a thread's
/// small blocks are cut from 4 MiB chunks of one reserved address range instead; a chunk whose
/// last block is freed is replaced by fresh untouched pages, which leaves the footprint.
/// Chunks are never reused: the range is address space, not memory.
#[cfg(unix)]
mod small {
	use std::sync::atomic::{AtomicU32, AtomicUsize, Ordering::Relaxed};

	use super::map;

	pub const RESERVE: usize = 64 << 30;
	pub const CHUNK: usize = 4 << 20;
	pub const N_CHUNKS: usize = RESERVE / CHUNK;
	/// Blocks above this size go the ordinary way.
	pub const MAX_BLOCK: usize = CHUNK / 8;
	pub static BASE: AtomicUsize = AtomicUsize::new(0);
	static NEXT: AtomicUsize = AtomicUsize::new(0);
	static LIVE: [AtomicU32; N_CHUNKS] = [const { AtomicU32::new(0) }; N_CHUNKS];

	/// Reserves the range. Called once, before any thread enters a scope.
	pub fn reserve() {
		if BASE.load(Relaxed) != 0 {
			return;
		}
		// SAFETY: an anonymous private mapping; untouched pages take no memory.
		let p = unsafe { map::mmap(std::ptr::null_mut(), RESERVE, map::PROT_READ | map::PROT_WRITE, map::MAP_PRIVATE | map::MAP_ANON | map::MAP_NORESERVE, -1, 0) };
		if p as isize != -1 {
			BASE.store(p as usize, Relaxed);
		}
	}

	pub fn alloc(size: usize, align: usize) -> *mut u8 {
		let base = BASE.load(Relaxed);
		if base == 0 {
			return std::ptr::null_mut();
		}
		loop {
			let at = NEXT.load(Relaxed);
			let mut start = at.next_multiple_of(align);
			if start / CHUNK != (start + size - 1) / CHUNK {
				start = (start / CHUNK + 1) * CHUNK;
			}
			let chunk = start / CHUNK;
			if chunk >= N_CHUNKS {
				return std::ptr::null_mut();
			}
			// Counted before the block is published, so a concurrent free of the chunk's last
			// block cannot see it empty.
			LIVE[chunk].fetch_add(1, Relaxed);
			if NEXT.compare_exchange(at, start + size, Relaxed, Relaxed).is_ok() {
				return (base + start) as *mut u8;
			}
			LIVE[chunk].fetch_sub(1, Relaxed);
		}
	}

	/// Whether `ptr` is a block of the arena.
	pub fn owns(ptr: *mut u8) -> bool {
		let base = BASE.load(Relaxed);
		base != 0 && (ptr as usize) >= base && (ptr as usize) < base + RESERVE
	}

	pub fn free(ptr: *mut u8) {
		let base = BASE.load(Relaxed);
		let chunk = (ptr as usize - base) / CHUNK;
		// The chunk the cursor is in may still receive blocks: it is left alone.
		if LIVE[chunk].fetch_sub(1, Relaxed) == 1 && chunk < NEXT.load(Relaxed) / CHUNK {
			// SAFETY: no block of the chunk is live and none will be cut from it again; fresh
			// anonymous pages replace it in place.
			unsafe {
				map::mmap((base + chunk * CHUNK) as *mut u8, CHUNK, map::PROT_READ | map::PROT_WRITE, map::MAP_PRIVATE | map::MAP_ANON | map::MAP_NORESERVE | map::MAP_FIXED, -1, 0)
			};
		}
	}
}

thread_local! {
	static IN_ARENA: Cell<bool> = const { Cell::new(false) };
}
static ALL_IN_ARENA: AtomicBool = AtomicBool::new(false);

/// While the guard lives, **every** thread's small blocks come from the arena: for a phase
/// whose worker threads make many short-lived small blocks (building the shift keys).
pub struct ArenaAll(bool);

pub fn arena_all() -> ArenaAll {
	#[cfg(unix)]
	if DIRECT_ON.load(Relaxed) {
		small::reserve();
		return ArenaAll(ALL_IN_ARENA.swap(true, Relaxed));
	}
	ArenaAll(true)
}

impl Drop for ArenaAll {
	fn drop(&mut self) {
		if !self.0 {
			ALL_IN_ARENA.store(false, Relaxed);
		}
	}
}

fn in_arena() -> bool {
	ALL_IN_ARENA.load(Relaxed) || IN_ARENA.with(Cell::get)
}

/// While the guard lives, this thread's small blocks come from the arena (see `small`). Only
/// with [`direct_large`] on; otherwise the guard does nothing.
pub struct Arena(bool);

pub fn arena() -> Arena {
	#[cfg(unix)]
	if DIRECT_ON.load(Relaxed) {
		small::reserve();
		return Arena(IN_ARENA.with(|f| f.replace(true)));
	}
	Arena(true)
}

impl Drop for Arena {
	fn drop(&mut self) {
		if !self.0 {
			IN_ARENA.with(|f| f.set(false));
		}
	}
}

#[cfg(unix)]
fn small_alloc(layout: &Layout) -> *mut u8 {
	if layout.size() == 0 || layout.size() > small::MAX_BLOCK || layout.align() > 4096 || !in_arena() {
		return std::ptr::null_mut();
	}
	small::alloc(layout.size(), layout.align())
}
#[cfg(not(unix))]
fn small_alloc(_: &Layout) -> *mut u8 {
	std::ptr::null_mut()
}
#[cfg(unix)]
fn small_owns(ptr: *mut u8) -> bool {
	small::owns(ptr)
}
#[cfg(not(unix))]
fn small_owns(_: *mut u8) -> bool {
	false
}

unsafe impl GlobalAlloc for Counting {
	unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
		let small = small_alloc(&layout);
		let p = if !small.is_null() {
			small
		} else if direct(&layout) {
			unsafe { map_block(layout.size()) }
		} else {
			unsafe { System.alloc(layout) }
		};
		note_alloc(p, layout.size());
		p
	}
	unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
		// Arena chunks and mapped blocks are fresh pages: zero.
		let small = small_alloc(&layout);
		let p = if !small.is_null() {
			small
		} else if direct(&layout) {
			unsafe { map_block(layout.size()) }
		} else {
			unsafe { System.alloc_zeroed(layout) }
		};
		note_alloc(p, layout.size());
		p
	}
	unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
		note_free(ptr, layout.size());
		if small_owns(ptr) {
			#[cfg(unix)]
			small::free(ptr);
		} else if direct(&layout) {
			unsafe { unmap_block(ptr, layout.size()) }
		} else {
			unsafe { System.dealloc(ptr, layout) }
		}
	}
	unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
		// SAFETY: `new_size` is valid for the alignment by the caller's contract.
		let new_layout = unsafe { Layout::from_size_align_unchecked(new_size, layout.align()) };
		if direct(&layout) || direct(&new_layout) || small_owns(ptr) || in_arena() {
			let p = unsafe { self.alloc(new_layout) };
			if !p.is_null() {
				unsafe { std::ptr::copy_nonoverlapping(ptr, p, layout.size().min(new_size)) };
				unsafe { self.dealloc(ptr, layout) };
			}
			return p;
		}
		note_free(ptr, layout.size());
		let p = unsafe { System.realloc(ptr, layout, new_size) };
		note_alloc(p, new_size);
		p
	}
}

/// A file mapped read-only: its pages are the file's, not the process's own memory, so a large
/// input (a stored constraint system) does not count in the footprint while it is parsed.
pub struct MappedFile {
	ptr: *mut u8,
	len: usize,
	fallback: Vec<u8>,
}

impl MappedFile {
	pub fn open(path: &str) -> std::io::Result<Self> {
		#[cfg(unix)]
		{
			use std::os::fd::AsRawFd;
			let file = std::fs::File::open(path)?;
			let len = file.metadata()?.len() as usize;
			if len > 0 {
				// SAFETY: a private read-only mapping of an open file.
				let p = unsafe { map::mmap(std::ptr::null_mut(), len, map::PROT_READ, map::MAP_PRIVATE, file.as_raw_fd(), 0) };
				if p as isize != -1 {
					return Ok(Self { ptr: p, len, fallback: Vec::new() });
				}
			}
		}
		Ok(Self { ptr: std::ptr::null_mut(), len: 0, fallback: std::fs::read(path)? })
	}
}

impl MappedFile {
	/// The file read into memory (the same type, for callers that choose at run time).
	pub fn read(path: &str) -> std::io::Result<Self> {
		Ok(Self { ptr: std::ptr::null_mut(), len: 0, fallback: std::fs::read(path)? })
	}
}

impl std::ops::Deref for MappedFile {
	type Target = [u8];
	fn deref(&self) -> &[u8] {
		if self.ptr.is_null() {
			&self.fallback
		} else {
			// SAFETY: the mapping is `len` readable bytes until `drop`.
			unsafe { std::slice::from_raw_parts(self.ptr, self.len) }
		}
	}
}

impl Drop for MappedFile {
	fn drop(&mut self) {
		#[cfg(unix)]
		if !self.ptr.is_null() {
			// SAFETY: the mapping made in `open`.
			unsafe { map::munmap(self.ptr, self.len) };
		}
	}
}

unsafe extern "C" {
	fn proc_pid_rusage(pid: i32, flavor: i32, buffer: *mut u64) -> i32;
	fn getpid() -> i32;
}

/// (physical footprint now, largest physical footprint of the process's life), in bytes.
/// `rusage_info_v4`: `ri_phys_footprint` is the tenth 64-bit field, `ri_lifetime_max_phys_footprint`
/// the thirty-first (`<sys/resource.h>`). Zero on a system without the call.
pub fn footprint() -> (u64, u64) {
	if !cfg!(target_os = "macos") {
		return (0, 0);
	}
	let mut buf = [0u64; 64];
	// SAFETY: the buffer is larger than `rusage_info_v4` (37 fields of 8 bytes).
	let rc = unsafe { proc_pid_rusage(getpid(), 4, buf.as_mut_ptr()) };
	if rc != 0 { (0, 0) } else { (buf[9], buf[30]) }
}

/// Live heap bytes (every allocation made through [`Counting`]).
pub fn live() -> u64 {
	LIVE.load(Relaxed)
}

fn gib(x: u64) -> f64 {
	x as f64 / (1u64 << 30) as f64
}

#[derive(Default)]
struct State {
	span_names: Vec<&'static str>,
	/// Open spans of the main thread: span id -> (phase to return to, this span's phase).
	open: HashMap<u64, (usize, usize)>,
	stack: Vec<&'static str>,
	/// Phase paths; index 0 is "(outside)".
	paths: Vec<String>,
	index: HashMap<String, usize>,
	/// Per phase: calls, footprint at first entry, footprint at last exit, heap at first entry,
	/// heap at last exit.
	rows: Vec<(u64, u64, u64, u64, u64)>,
}

pub struct Profiler(Mutex<State>);

static MAIN: OnceLock<std::thread::ThreadId> = OnceLock::new();
static PROFILER: OnceLock<&'static Profiler> = OnceLock::new();

/// Depth of span nesting that makes a phase of its own; deeper spans count with their ancestor.
const DEPTH: usize = 4;

impl Profiler {
	fn enter_named(&self, name: &'static str, id: u64) {
		let mut s = self.0.lock().unwrap();
		let before = PHASE.load(Relaxed);
		s.stack.push(name);
		let phase = if s.stack.len() <= DEPTH {
			let path = s.stack.join(" / ");
			match s.index.get(&path) {
				Some(&i) => i,
				None => {
					let i = s.paths.len().min(MAX_PHASES - 1);
					if i == s.paths.len() {
						s.paths.push(path.clone());
						s.rows.push((0, 0, 0, 0, 0));
					}
					s.index.insert(path, i);
					i
				}
			}
		} else {
			before
		};
		s.open.insert(id, (before, phase));
		if phase != before {
			let (foot, _) = footprint();
			let heap = live();
			FOOT_PEAK[before].fetch_max(foot, Relaxed);
			let row = &mut s.rows[phase];
			if row.0 == 0 {
				row.1 = foot;
				row.3 = heap;
			}
			row.0 += 1;
			HEAP_PEAK[phase].fetch_max(heap, Relaxed);
			FOOT_PEAK[phase].fetch_max(foot, Relaxed);
			PHASE.store(phase, Relaxed);
		}
	}

	fn exit_id(&self, id: u64) {
		let mut s = self.0.lock().unwrap();
		let Some((before, phase)) = s.open.remove(&id) else { return };
		s.stack.pop();
		if phase != before {
			let (foot, _) = footprint();
			let heap = live();
			FOOT_PEAK[phase].fetch_max(foot, Relaxed);
			s.rows[phase].2 = foot;
			s.rows[phase].4 = heap;
			PHASE.store(before, Relaxed);
		}
	}

	/// Prints the anatomy: one `MEM` line a phase, then every large allocation.
	pub fn report(&self) {
		ON.store(false, Relaxed);
		let s = self.0.lock().unwrap();
		let (now, life) = footprint();
		println!("MEM footprint now {:.2} GiB, largest of the process's life {:.2} GiB; live heap {:.2} GiB", gib(now), gib(life), gib(live()));
		println!("MEM phase: calls; footprint at entry, peak inside (sampled), at exit; live heap at entry, peak inside (exact), at exit (GiB)");
		for (i, path) in s.paths.iter().enumerate() {
			let r = s.rows[i];
			println!(
				"MEM {path}: {}; footprint {:.2} {:.2} {:.2}; heap {:.2} {:.2} {:.2}",
				r.0, gib(r.1), gib(FOOT_PEAK[i].load(Relaxed)), gib(r.2), gib(r.3), gib(HEAP_PEAK[i].load(Relaxed)), gib(r.4)
			);
		}
		let bigs = BIGS.lock().unwrap();
		// Equal (size, born, died, site) rows are counted together.
		let mut groups: Vec<(usize, usize, Option<usize>, &str, usize)> = Vec::new();
		for b in bigs.iter() {
			match groups.iter_mut().find(|g| g.0 == b.size && g.1 == b.born && g.2 == b.died && g.3 == b.site) {
				Some(g) => g.4 += 1,
				None => groups.push((b.size, b.born, b.died, &b.site, 1)),
			}
		}
		println!("MEM allocations of {} MiB or more: count x MiB; made in; freed in; by", BIG >> 20);
		for (size, born, died, site, count) in groups {
			println!(
				"BIG {count} x {:.0} MiB; made in [{}]; freed in [{}]; {site}",
				size as f64 / (1 << 20) as f64,
				s.paths[born],
				died.map_or("never (live at the report)", |d| s.paths[d].as_str()),
			);
		}
	}
}

impl Subscriber for &'static Profiler {
	fn enabled(&self, _: &Metadata<'_>) -> bool {
		true
	}
	fn new_span(&self, attrs: &span::Attributes<'_>) -> Id {
		let mut s = self.0.lock().unwrap();
		s.span_names.push(attrs.metadata().name());
		Id::from_u64(s.span_names.len() as u64)
	}
	fn record(&self, _: &Id, _: &span::Record<'_>) {}
	fn record_follows_from(&self, _: &Id, _: &Id) {}
	fn event(&self, _: &tracing::Event<'_>) {}
	fn enter(&self, id: &Id) {
		if MAIN.get().is_some_and(|m| *m == std::thread::current().id()) {
			let name = self.0.lock().unwrap().span_names[id.into_u64() as usize - 1];
			self.enter_named(name, id.into_u64());
		}
	}
	fn exit(&self, id: &Id) {
		if MAIN.get().is_some_and(|m| *m == std::thread::current().id()) {
			self.exit_id(id.into_u64());
		}
	}
}

/// A phase of the caller's own (outside the prover's spans): `let _p = memprof::phase("name");`.
pub struct Phase(u64);

static NEXT_OWN: AtomicU64 = AtomicU64::new(1 << 40);

pub fn phase(name: &'static str) -> Option<Phase> {
	let p = PROFILER.get()?;
	let id = NEXT_OWN.fetch_add(1, Relaxed);
	p.enter_named(name, id);
	Some(Phase(id))
}

impl Drop for Phase {
	fn drop(&mut self) {
		if let Some(p) = PROFILER.get() {
			p.exit_id(self.0);
		}
	}
}

/// Switches the instruments on: the calling thread's spans become the phases, and a sampling
/// thread reads the footprint every 10 ms. Call once, from the thread that runs the prover.
pub fn install() -> &'static Profiler {
	MAIN.set(std::thread::current().id()).ok();
	let state = State { paths: vec!["(outside)".into()], rows: vec![(1, 0, 0, 0, 0)], ..State::default() };
	let p: &'static Profiler = Box::leak(Box::new(Profiler(Mutex::new(state))));
	PROFILER.set(p).ok();
	tracing::subscriber::set_global_default(p).ok();
	ON.store(true, Relaxed);
	std::thread::Builder::new()
		.name("memprof".into())
		.spawn(|| {
			loop {
				let (foot, _) = footprint();
				FOOT_PEAK[PHASE.load(Relaxed)].fetch_max(foot, Relaxed);
				std::thread::sleep(std::time::Duration::from_millis(10));
			}
		})
		.ok();
	p
}
