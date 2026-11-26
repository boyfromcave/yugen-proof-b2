//! The circuit builder with named constraint groups. Every assertion of the statement belongs
//! to one group; building with `skip = Some(g)` leaves that group out, which is how the mutation
//! tests show that each group is needed.

use binius_frontend::{CircuitBuilder, Wire};

macro_rules! groups {
	($($name:ident),* $(,)?) => {
		#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
		pub enum Group { $($name),* }
		impl Group {
			pub const ALL: &'static [Group] = &[$(Group::$name),*];
		}
	};
}

groups! {
	// Statement glue
	Mode,       // P8 = 0 (the circuit of mode 0)
	DummyBit,   // C1: dummy_i in {0, 1}
	PosRange,   // C2: pos_i < 2^40
	DummyValue, // C3: dummy_i = 1 implies v_i = 0
	NfDummy,    // C3: dummy_i = 1 implies nf_i = H_nf-dummy(dx_i)
	NfReal,     // C4: dummy_i = 0 implies nf_i = PRF_nf(nk_i, rho_i || cmin_i)
	PathChild,  // C5: the child slot selected by pos holds the node below
	Root,       // C5: dummy_i = 0 implies the path's root is anchor_root
	OutputCm,   // C6: cm_j is the commitment of output j
	BalanceLow, // C7: low 64 bits of both sides
	BalanceCarry, // C7: bits 64 and 65 of both sides
	// Falcon
	HWidth,     // h[t] < 2^14 (the width of enc(h))
	HMax,       // C8 / F1: h[t] <= 12288
	S2Width,    // s2[t] + 2048 < 2^12
	S2Min,      // F3: s2[t] != -2048
	S1Width,    // s1[t] + 6144 < 2^14
	HtpCount,   // F2: at least 512 of the 680 draws are accepted
	Product,    // F4: NTT(h) NTT(s2) = NTT(c - s1) at every root
	Norm,       // F5
}

#[derive(Clone)]
pub struct Cx {
	pub b: CircuitBuilder,
	pub skip: Option<Group>,
	/// The bound of F5. `FALCON_BOUND` in every circuit that is proven; tests of the range
	/// groups raise it to reach witnesses no valid signature has.
	pub norm_bound: u64,
}

/// What a build leaves out or changes. The default is the statement.
#[derive(Clone, Copy, Debug)]
pub struct Config {
	pub skip: Option<Group>,
	pub norm_bound: u64,
}

impl Default for Config {
	fn default() -> Self {
		Config { skip: None, norm_bound: crate::native::FALCON_BOUND }
	}
}

impl Cx {
	pub fn new(cfg: Config) -> Self {
		Cx { b: CircuitBuilder::new(), skip: cfg.skip, norm_bound: cfg.norm_bound }
	}

	fn on(&self, g: Group) -> bool {
		self.skip != Some(g)
	}

	pub fn assert_zero(&self, g: Group, w: Wire) {
		if self.on(g) {
			self.b.assert_zero(format!("{g:?}"), w);
		}
	}

	pub fn assert_eq(&self, g: Group, x: Wire, y: Wire) {
		if self.on(g) {
			self.b.assert_eq(format!("{g:?}"), x, y);
		}
	}

	/// `x = y` whenever bit 63 of `cond` is set.
	pub fn assert_eq_cond(&self, g: Group, x: Wire, y: Wire, cond: Wire) {
		if self.on(g) {
			self.b.assert_eq_cond(format!("{g:?}"), x, y, cond);
		}
	}

	pub fn c(&self, v: u64) -> Wire {
		self.b.add_constant_64(v)
	}
}
