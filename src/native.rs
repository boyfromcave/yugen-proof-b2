//! Native (out-of-circuit) definitions, written from the specification text (yugen-spec 0.2.2,
//! sections 3, 5, 6 and 11.4). They build witnesses and serve as the second definition the
//! circuit's tables and gadgets are tested against. Nothing here is read from `yugen-ref`.

use sha3::{Sha3_256, digest::Digest};
use shake::{
	Shake256,
	digest::{ExtendableOutput, Update, XofReader},
};

pub const Q: u64 = 12289;
pub const N: usize = 512;
pub const FALCON_BOUND: u64 = 34_034_726;
pub const HTP_SAMPLES: usize = 680;
pub const HTP_ACCEPT: u64 = 61445;
pub const TREE_DEPTH: usize = 20;

/// Registry identifiers of section 3.2 used by the mode-0 statement.
pub mod id {
	pub const NKC: u8 = 0x10;
	pub const SIG: u8 = 0x12;
	pub const AUTH: u8 = 0x13;
	pub const CM: u8 = 0x14;
	pub const NF: u8 = 0x15;
	pub const RHO: u8 = 0x16;
	pub const NF_DUMMY: u8 = 0x1e;
	pub const LEAF: u8 = 0x20;
	pub const NODE: u8 = 0x21;
}

pub type H32 = [u8; 32];

pub fn shake256(input: &[u8], out: &mut [u8]) {
	let mut h = Shake256::default();
	h.update(input);
	h.finalize_xof().read(out);
}

/// `SHAKE256(Yg 00 id body)[0..32]` (section 3.1).
pub fn framed(id: u8, body: &[u8]) -> H32 {
	let mut input = vec![0x59, 0x67, 0x00, id];
	input.extend_from_slice(body);
	let mut out = [0u8; 32];
	shake256(&input, &mut out);
	out
}

/// `SHA3-256(c0 c1 c2 c3 Yg 00 21 level)` (sections 3.1 and 6).
pub fn node(level: u8, children: &[H32; 4]) -> H32 {
	let mut h = Sha3_256::new();
	for c in children {
		Digest::update(&mut h, c);
	}
	Digest::update(&mut h, [0x59, 0x67, 0x00, id::NODE, level]);
	h.finalize().into()
}

pub fn cm(v: u64, auth: &H32, nkc: &H32, rho: &H32, rcm: &H32) -> H32 {
	let mut body = Vec::with_capacity(140);
	body.extend_from_slice(&0u32.to_le_bytes()); // ASSET_YEC
	body.extend_from_slice(&v.to_le_bytes());
	body.extend_from_slice(auth);
	body.extend_from_slice(nkc);
	body.extend_from_slice(rho);
	body.extend_from_slice(rcm);
	framed(id::CM, &body)
}

/// `enc(h)`: `0x09`, then 512 coefficients of 14 bits each, most significant bit first.
pub fn enc_h(h: &[u16; N]) -> [u8; 897] {
	let mut out = [0u8; 897];
	out[0] = 0x09;
	for g in 0..N / 4 {
		let mut acc: u64 = 0;
		for k in 0..4 {
			acc = (acc << 14) | (h[4 * g + k] as u64 & 0x3fff);
		}
		for k in 0..7 {
			out[1 + 7 * g + k] = (acc >> (8 * (6 - k))) as u8;
		}
	}
	out
}

/// Inverse of [`enc_h`] on the packing; the header byte is returned for the caller to check.
/// A coefficient may be non-canonical (above 12288): 14 bits hold up to 16383.
pub fn dec_h(pk: &[u8; 897]) -> (u8, [u16; N]) {
	let mut h = [0u16; N];
	for g in 0..N / 4 {
		let mut acc: u64 = 0;
		for k in 0..7 {
			acc = (acc << 8) | pk[1 + 7 * g + k] as u64;
		}
		for k in 0..4 {
			h[4 * g + k] = ((acc >> (14 * (3 - k))) & 0x3fff) as u16;
		}
	}
	(pk[0], h)
}

pub fn sig_d(h: &[u16; N], salt: &H32) -> H32 {
	let mut body = Vec::with_capacity(930);
	body.push(0x01);
	body.extend_from_slice(&enc_h(h));
	body.extend_from_slice(salt);
	framed(id::SIG, &body)
}

/// The 680 hash-to-point draws `t_u` of F2 (big-endian 16-bit values of `SHAKE256(r || m)`).
pub fn htp_draws(nonce: &[u8; 40], m: &[u8; 64]) -> [u16; HTP_SAMPLES] {
	let mut input = [0u8; 104];
	input[..40].copy_from_slice(nonce);
	input[40..].copy_from_slice(m);
	let mut z = [0u8; 2 * HTP_SAMPLES];
	shake256(&input, &mut z);
	std::array::from_fn(|u| ((z[2 * u] as u16) << 8) | z[2 * u + 1] as u16)
}

/// The accepted draws in order, unreduced (`c'` of SPEC-68), or `None` if fewer than 512 of the
/// 680 are accepted.
pub fn htp_accepted(draws: &[u16; HTP_SAMPLES]) -> Option<[u16; N]> {
	let acc: Vec<u16> = draws.iter().copied().filter(|&t| (t as u64) < HTP_ACCEPT).collect();
	if acc.len() < N {
		return None;
	}
	Some(std::array::from_fn(|e| acc[e]))
}

/// Schoolbook product in `Z_q[x]/(x^512 + 1)`; inputs are any integers.
pub fn negacyclic_mul(a: &[i64; N], b: &[i64; N]) -> [u64; N] {
	let mut out = [0i64; N];
	for i in 0..N {
		let ai = a[i].rem_euclid(Q as i64);
		for j in 0..N {
			let p = ai * b[j].rem_euclid(Q as i64);
			if i + j < N {
				out[i + j] = (out[i + j] + p) % (Q as i64);
			} else {
				out[i + j - N] = (out[i + j - N] - p).rem_euclid(Q as i64);
			}
		}
	}
	out.map(|x| x as u64)
}

/// `s1[t]`: the representative in `[-6144, 6144]` of `c[t] - (s2 h)[t]` modulo q (F4).
pub fn s1_of(c: &[u16; N], s2: &[i16; N], h: &[u16; N]) -> [i16; N] {
	let prod = negacyclic_mul(&s2.map(|x| x as i64), &h.map(|x| x as i64));
	std::array::from_fn(|t| {
		let r = (c[t] as i64 - prod[t] as i64).rem_euclid(Q as i64);
		(if r > 6144 { r - Q as i64 } else { r }) as i16
	})
}

/// F1 to F5 on `(h, m, r, s2)`, by the definitions of section 11.4.
pub fn falcon_check(h: &[u16; N], m: &[u8; 64], nonce: &[u8; 40], s2: &[i16; N]) -> Result<(), &'static str> {
	if h.iter().any(|&x| x as u64 >= Q) {
		return Err("F1");
	}
	let c = htp_accepted(&htp_draws(nonce, m)).ok_or("F2")?;
	if s2.iter().any(|&x| !(-2047..=2047).contains(&x)) {
		return Err("F3");
	}
	let s1 = s1_of(&c, s2, h);
	let norm: u64 = s1.iter().chain(s2.iter()).map(|&x| (x as i64 * x as i64) as u64).sum();
	if norm > FALCON_BOUND {
		return Err("F5");
	}
	Ok(())
}

/// The four children of every level on the path of `pos`, level 1 first, and the root:
/// `children[l-1][g_l] = cur_{l-1}`, the other three are `path[l-1]` in increasing index.
pub fn tree_children(
	leaf_hash: &H32,
	pos: u64,
	path: &[[H32; 3]; TREE_DEPTH],
) -> ([[H32; 4]; TREE_DEPTH], H32) {
	let mut cur = *leaf_hash;
	let mut all = [[[0u8; 32]; 4]; TREE_DEPTH];
	for l in 1..=TREE_DEPTH {
		let g = ((pos >> (2 * (l - 1))) & 3) as usize;
		let mut ch = [[0u8; 32]; 4];
		let mut s = 0;
		for (k, slot) in ch.iter_mut().enumerate() {
			if k == g {
				*slot = cur;
			} else {
				*slot = path[l - 1][s];
				s += 1;
			}
		}
		cur = node(l as u8, &ch);
		all[l - 1] = ch;
	}
	(all, cur)
}

/// Little-endian 64-bit words of a byte string whose length is a multiple of 8.
pub fn words(bytes: &[u8]) -> Vec<u64> {
	assert_eq!(bytes.len() % 8, 0);
	bytes.chunks(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect()
}
