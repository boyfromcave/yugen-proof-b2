//! The 256-bit challenge field against a reference implementation written here from the
//! definition, sharing no code with `binius-field`:
//!
//!   GHASH = GF(2)[X] / (X^128 + X^7 + X^2 + X + 1), bit `i` of the `u128` the coefficient of `X^i`;
//!   GF(2^256) = GHASH[Y] / (Y^2 + X*Y + X), an element `a0 + a1*Y` stored as `(a0, a1)`.
//!
//! The reference multiplies bit by bit (shift and add), multiplies in the extension by the
//! schoolbook formula (four GHASH products, no Karatsuba, no deferred reduction) and inverts by
//! Fermat's exponent `2^256 - 2`. The library's product, square, inverse, power, subfield
//! embedding, GF(2^8) embedding and byte encoding are compared with it on fixed edge values and
//! on random ones.

use binius_field::{
	Field, Ghash128b, GhashSq256b, Rijndael8b,
	arithmetic_traits::{InvertOrZero, Square},
};
use binius_utils::{DeserializeBytes, SerializeBytes};
use rand::{RngExt, SeedableRng, rngs::StdRng};

/// GHASH product by shift and add with reduction after every shift.
fn ref_ghash_mul(a: u128, b: u128) -> u128 {
	let (mut acc, mut cur) = (0u128, a);
	for i in 0..128 {
		if (b >> i) & 1 == 1 {
			acc ^= cur;
		}
		// cur *= X: the bit leaving at X^128 comes back as X^7 + X^2 + X + 1.
		let carry = cur >> 127;
		cur = (cur << 1) ^ (carry * 0x87);
	}
	acc
}

const X: u128 = 2;

type Ref = (u128, u128);

/// `(a0 + a1 Y)(b0 + b1 Y)` with `Y^2 = X Y + X`.
fn ref_mul(a: Ref, b: Ref) -> Ref {
	let (p00, p01, p10, p11) = (ref_ghash_mul(a.0, b.0), ref_ghash_mul(a.0, b.1), ref_ghash_mul(a.1, b.0), ref_ghash_mul(a.1, b.1));
	let x_p11 = ref_ghash_mul(X, p11);
	(p00 ^ x_p11, p01 ^ p10 ^ x_p11)
}

fn ref_pow(a: Ref, exp: [u64; 4]) -> Ref {
	let (mut acc, mut base): (Ref, Ref) = ((1, 0), a);
	for limb in exp {
		for i in 0..64 {
			if (limb >> i) & 1 == 1 {
				acc = ref_mul(acc, base);
			}
			base = ref_mul(base, base);
		}
	}
	acc
}

fn ref_inv(a: Ref) -> Ref {
	// a^(2^256 - 2)
	ref_pow(a, [u64::MAX - 1, u64::MAX, u64::MAX, u64::MAX])
}

fn lib(a: Ref) -> GhashSq256b {
	// The two coordinates through the documented extension structure, not through the layout.
	let y = <GhashSq256b as binius_field::ExtensionField<Ghash128b>>::basis(1);
	GhashSq256b::from(Ghash128b::new(a.0)) + GhashSq256b::from(Ghash128b::new(a.1)) * y
}

fn coords(e: GhashSq256b) -> Ref {
	let c: Vec<Ghash128b> = <GhashSq256b as binius_field::ExtensionField<Ghash128b>>::iter_bases(&e).collect();
	(u128::from(c[0].val()), u128::from(c[1].val()))
}

fn samples() -> Vec<Ref> {
	let mut rng = StdRng::seed_from_u64(0x5947_454e);
	let edge = [0u128, 1, X, 0x87, 1 << 127, u128::MAX, (1 << 127) | 1, 0x0123_4567_89ab_cdef_0123_4567_89ab_cdef];
	let mut out = Vec::new();
	for a in edge {
		for b in edge {
			out.push((a, b));
		}
	}
	for _ in 0..400 {
		out.push((rng.random(), rng.random()));
	}
	out
}

#[test]
fn ghash_matches_the_reference() {
	let mut rng = StdRng::seed_from_u64(1);
	for _ in 0..2000 {
		let (a, b): (u128, u128) = (rng.random(), rng.random());
		assert_eq!(u128::from((Ghash128b::new(a) * Ghash128b::new(b)).val()), ref_ghash_mul(a, b));
	}
	// The reduction polynomial: X^127 * X = X^7 + X^2 + X + 1.
	assert_eq!(u128::from((Ghash128b::new(1 << 127) * Ghash128b::new(X)).val()), 0x87);
}

#[test]
fn the_defining_relation_and_the_basis() {
	let y = lib((0, 1));
	assert_eq!(coords(y), (0, 1));
	assert_eq!(coords(y * y), (X, X), "Y^2 = X*Y + X");
	assert_eq!(coords(GhashSq256b::ONE), (1, 0));
	// Y^2 + X*Y + X has no root in GHASH (it is irreducible), so Y is not in the subfield, and
	// the relation holds as an identity of the library's arithmetic.
	let x = lib((X, 0));
	assert_eq!(y * y + x * y + x, GhashSq256b::ZERO);
}

#[test]
fn product_square_and_power_match_the_reference() {
	let s = samples();
	for (i, &a) in s.iter().enumerate() {
		let b = s[(i * 7 + 3) % s.len()];
		assert_eq!(coords(lib(a) * lib(b)), ref_mul(a, b), "product of {a:x?} and {b:x?}");
		assert_eq!(coords(Square::square(lib(a))), ref_mul(a, a), "square of {a:x?}");
	}
	for &a in s.iter().take(80) {
		let e = [0x1234_5678_9abc_def0u64, 3, u64::MAX, 0x8000_0000_0000_0001];
		assert_eq!(coords(Field::pow(&lib(a), e)), ref_pow(a, e));
	}
}

#[test]
fn inverse_matches_the_reference() {
	for &a in samples().iter().step_by(3) {
		let inv = lib(a).invert_or_zero();
		if a == (0, 0) {
			assert_eq!(inv, GhashSq256b::ZERO);
			continue;
		}
		assert_eq!(coords(inv), ref_inv(a), "inverse of {a:x?}");
		assert_eq!(ref_mul(a, coords(inv)), (1, 0));
	}
}

#[test]
fn the_field_has_2_to_256_elements_and_no_more_structure_than_that() {
	// a^(2^256) = a for every element; a^(2^128) = a exactly on the GHASH subfield.
	for &a in samples().iter().step_by(11) {
		let mut f = lib(a);
		let mut at_128 = f;
		for i in 0..256 {
			f = Square::square(f);
			if i == 127 {
				at_128 = f;
			}
		}
		assert_eq!(f, lib(a));
		assert_eq!(at_128 == lib(a), a.1 == 0, "Frobenius of order 128 fixes exactly the subfield");
	}
}

#[test]
fn embeddings_agree_with_the_reference() {
	let mut rng = StdRng::seed_from_u64(2);
	for _ in 0..200 {
		let (a, b): (u128, u128) = (rng.random(), rng.random());
		// The GHASH subfield: products stay in it and are GHASH products.
		assert_eq!(coords(lib((a, 0)) * lib((b, 0))), (ref_ghash_mul(a, b), 0));
		assert_eq!(GhashSq256b::from(Ghash128b::new(a)), lib((a, 0)));
		assert_eq!(GhashSq256b::from(a), lib((a, 0)), "From<u128> is the subfield embedding");
	}
	// GF(2^8) (the fixed zerocheck coordinates and the skip domain live there): the embedding is
	// a ring homomorphism into the subfield.
	for a in 0..=255u8 {
		for b in [1u8, 2, 3, 0x10, 0x53, 0xca, 0xff] {
			let (fa, fb) = (Rijndael8b::new(a), Rijndael8b::new(b));
			assert_eq!(GhashSq256b::from(fa) * GhashSq256b::from(fb), GhashSq256b::from(fa * fb));
			assert_eq!(GhashSq256b::from(fa) + GhashSq256b::from(fb), GhashSq256b::from(fa + fb));
			assert_eq!(coords(GhashSq256b::from(fa)).1, 0);
		}
	}
}

#[test]
fn bytes_are_the_two_coordinates_little_endian() {
	for &a in samples().iter().step_by(5) {
		let mut buf = Vec::new();
		lib(a).serialize(&mut buf).unwrap();
		let mut expected = a.0.to_le_bytes().to_vec();
		expected.extend_from_slice(&a.1.to_le_bytes());
		assert_eq!(buf, expected);
		assert_eq!(GhashSq256b::deserialize(&buf[..]).unwrap(), lib(a));
	}
}

#[test]
fn words_are_the_two_coordinates() {
	// `challenge_from_words` (the trace packing and the recursion gadgets use it) agrees with
	// the coordinates, in whichever field the build has.
	let w = [0x1111_2222_3333_4444u64, 0x5555_6666_7777_8888, 0x9999_aaaa_bbbb_cccc, 0xdddd_eeee_ffff_0001];
	let n = binius_field::arch::CHALLENGE_WORDS;
	let e = binius_field::arch::challenge_from_words(&w[..n]);
	assert_eq!(&binius_field::arch::challenge_to_words(e)[..], &w[..n]);
	let sq = bytemuck::cast::<[u64; 4], GhashSq256b>(w);
	assert_eq!(coords(sq), ((w[0] as u128) | ((w[1] as u128) << 64), (w[2] as u128) | ((w[3] as u128) << 64)));
}
