//! Keccak sponges of the specification (section 3.1) on 64-bit lanes: byte strings are laid
//! into little-endian lanes with shifts and XOR only, then absorbed 17 lanes (136 bytes) at a
//! time through the Keccak-f[1600] gadget.

use binius_circuits::keccak::permutation::keccak_f1600;
use binius_frontend::{CircuitBuilder, Wire};

pub const RATE_LANES: usize = 17;
pub const SHAKE_PAD: u8 = 0x1f;
pub const SHA3_PAD: u8 = 0x06;

/// A byte string under construction. A piece is the low `n` bytes of a wire whose other bytes
/// are zero, appended in little-endian order.
#[derive(Clone, Default)]
pub struct Stream {
	terms: Vec<Vec<Wire>>,
	consts: Vec<u64>,
	len: usize,
}

impl Stream {
	pub fn new() -> Self {
		Self::default()
	}

	pub fn len(&self) -> usize {
		self.len
	}

	fn grow(&mut self, lanes: usize) {
		if self.terms.len() < lanes {
			self.terms.resize(lanes, Vec::new());
			self.consts.resize(lanes, 0);
		}
	}

	pub fn bytes(&mut self, data: &[u8]) -> &mut Self {
		for &byte in data {
			let (lane, sh) = (self.len / 8, 8 * (self.len % 8));
			self.grow(lane + 1);
			self.consts[lane] ^= (byte as u64) << sh;
			self.len += 1;
		}
		self
	}

	/// Appends the low `n` bytes of `w`; the caller guarantees the higher bytes are zero.
	pub fn piece(&mut self, b: &CircuitBuilder, w: Wire, n: usize) -> &mut Self {
		assert!((1..=8).contains(&n));
		let (lane, sh) = (self.len / 8, 8 * (self.len % 8) as u32);
		self.grow((self.len + n).div_ceil(8));
		self.terms[lane].push(b.shl(w, sh));
		if sh as usize + 8 * n > 64 {
			self.terms[lane + 1].push(b.shr(w, 64 - sh));
		}
		self.len += n;
		self
	}

	pub fn words(&mut self, b: &CircuitBuilder, ws: &[Wire]) -> &mut Self {
		for &w in ws {
			self.piece(b, w, 8);
		}
		self
	}

	/// Pads with the FIPS 202 domain byte and the final `0x80`, and returns whole blocks.
	pub fn finish(mut self, b: &CircuitBuilder, pad: u8) -> Vec<Wire> {
		let n_blocks = self.len / (8 * RATE_LANES) + 1;
		self.grow(n_blocks * RATE_LANES);
		let at = self.len;
		self.consts[at / 8] ^= (pad as u64) << (8 * (at % 8));
		let last = n_blocks * RATE_LANES * 8 - 1;
		self.consts[last / 8] ^= 0x80u64 << (8 * (last % 8));
		self.terms
			.into_iter()
			.zip(self.consts)
			.map(|(mut t, c)| {
				if c != 0 || t.is_empty() {
					t.push(b.add_constant_64(c));
				}
				if t.len() == 1 { t[0] } else { b.bxor_multi(&t) }
			})
			.collect()
	}
}

pub type State = [Wire; 25];

thread_local! {
	static KECCAK_CALLS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The Keccak-f permutations built by [`absorb`] on this thread since the last call (counts only,
/// task F-2).
pub fn take_keccak_calls() -> usize {
	KECCAK_CALLS.with(|c| c.replace(0))
}

/// Absorbs whole blocks into `state` (`None` is the all-zero state), one permutation each.
pub fn absorb(b: &CircuitBuilder, state: Option<State>, lanes: &[Wire]) -> State {
	assert!(!lanes.is_empty() && lanes.len() % RATE_LANES == 0);
	let zero = b.add_constant_64(0);
	let mut st = state;
	for block in lanes.chunks(RATE_LANES) {
		let mut s: State = match st {
			None => std::array::from_fn(|i| if i < RATE_LANES { block[i] } else { zero }),
			Some(prev) => std::array::from_fn(|i| if i < RATE_LANES { b.bxor(prev[i], block[i]) } else { prev[i] }),
		};
		KECCAK_CALLS.with(|c| c.set(c.get() + 1));
		keccak_f1600(b, &mut s);
		st = Some(s);
	}
	st.unwrap()
}

pub fn digest(state: &State) -> [Wire; 4] {
	[state[0], state[1], state[2], state[3]]
}

/// `SHAKE256(Yg 00 id body)[0..32]` for a body given as pieces appended by `body`.
pub fn framed(b: &CircuitBuilder, id: u8, body: impl FnOnce(&mut Stream)) -> [Wire; 4] {
	let mut s = Stream::new();
	s.bytes(&[0x59, 0x67, 0x00, id]);
	body(&mut s);
	digest(&absorb(b, None, &s.finish(b, SHAKE_PAD)))
}
