//! Tests of record on small fields for the batching step's design
//! (`yugen-proofs/docs/decision-b-parallel-batching.md`): finding PB-3 (late joining with fixed
//! coefficients is forged with probability 1 in characteristic 2; test PB-T6, sharpened as the
//! referee's RT-6 with findings F-1 and F-2 of `b-batching-and-hash-referee.md` section 4), and
//! PB-T8 (the round bound of Lemma P, exhaustively on GF(2^4)).
//!
//! Everything here is a toy written for these tests: its own field arithmetic, its own
//! verifiers with oracle access to the polynomials. None of it is the built verifier
//! (`src/pbatch.rs`, tested in `tests/pbatch.rs`); it guards any later move to a combined
//! round polynomial. Provenance of what is tested: PB-3 and Lemma P are Original (the Ycash
//! developers, 2026), in the record's section 5; F-1 and F-2 are the referee's.

/// GF(2^8) = GF(2)[x] / (x^8 + x^4 + x^3 + x + 1), and GF(2^4) = GF(2)[x] / (x^4 + x + 1).
#[derive(Clone, Copy)]
struct Gf {
	bits: u32,
	modulus: u32,
}

const GF256: Gf = Gf { bits: 8, modulus: 0x11b };
const GF16: Gf = Gf { bits: 4, modulus: 0x13 };

impl Gf {
	fn size(self) -> u32 {
		1 << self.bits
	}

	fn mul(self, a: u32, b: u32) -> u32 {
		let (mut a, mut b, mut out) = (a, b, 0);
		while b != 0 {
			if b & 1 == 1 {
				out ^= a;
			}
			a <<= 1;
			if a >> self.bits & 1 == 1 {
				a ^= self.modulus;
			}
			b >>= 1;
		}
		out
	}
}

/// A deterministic stream of field elements.
struct Stream(u64);

impl Stream {
	fn next(&mut self, f: Gf) -> u32 {
		self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
		((self.0 >> 33) as u32) % f.size()
	}

	fn nonzero(&mut self, f: Gf) -> u32 {
		loop {
			let v = self.next(f);
			if v != 0 {
				return v;
			}
		}
	}
}

/// `F(x) = A(x) B(x)` for two multilinears given by their values on the cube (variable 0 is
/// the low bit): degree 2 in each variable, as a batching group's polynomial is.
#[derive(Clone)]
struct Product {
	a: Vec<u32>,
	b: Vec<u32>,
}

impl Product {
	fn random(stream: &mut Stream, f: Gf, n: usize) -> Self {
		Self { a: (0..1 << n).map(|_| stream.next(f)).collect(), b: (0..1 << n).map(|_| stream.next(f)).collect() }
	}

	fn sum(&self, f: Gf) -> u32 {
		self.a.iter().zip(&self.b).fold(0, |acc, (&a, &b)| acc ^ f.mul(a, b))
	}

	/// Binds variable 0 to `r`.
	fn bind(&self, f: Gf, r: u32) -> Self {
		let fold = |t: &Vec<u32>| t.chunks(2).map(|p| p[0] ^ f.mul(r, p[0] ^ p[1])).collect::<Vec<u32>>();
		Self { a: fold(&self.a), b: fold(&self.b) }
	}

	/// The round polynomial in variable 0, `sum over the other variables of F(X, x)`, as
	/// `(c0, c1, c2)`.
	fn round(&self, f: Gf) -> [u32; 3] {
		let mut c = [0u32; 3];
		for (pa, pb) in self.a.chunks(2).zip(self.b.chunks(2)) {
			let (a0, a1, b0, b1) = (pa[0], pa[0] ^ pa[1], pb[0], pb[0] ^ pb[1]);
			c[0] ^= f.mul(a0, b0);
			c[1] ^= f.mul(a0, b1) ^ f.mul(a1, b0);
			c[2] ^= f.mul(a1, b1);
		}
		c
	}

	fn value(&self, f: Gf) -> u32 {
		assert_eq!(self.a.len(), 1);
		f.mul(self.a[0], self.b[0])
	}
}

fn eval(f: Gf, c: [u32; 3], r: u32) -> u32 {
	c[0] ^ f.mul(r, c[1] ^ f.mul(r, c[2]))
}

fn scale(f: Gf, k: u32, c: [u32; 3]) -> [u32; 3] {
	c.map(|x| f.mul(k, x))
}

fn add(a: [u32; 3], b: [u32; 3]) -> [u32; 3] {
	[a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2]]
}

/// The verifier's fold in the form the build uses: the prover sends `c0, c2`, the linear
/// coefficient is `claim + c2` (so `p(0) + p(1) = claim` by construction in characteristic 2).
fn fold_implicit(f: Gf, claim: u32, c0: u32, c2: u32, r: u32) -> u32 {
	eval(f, [c0, claim ^ c2, c2], r)
}

/// RT-6 (a), PB-T6: **late joining with fixed coefficients (P-rlc-late) is forged with
/// probability 1.** Group A has two variables, group B one (it joins at global round 2);
/// B's claim is false by `e`. Coefficients `beta_A, beta_B` are fixed before round 1. In round
/// 1 the prover sends A's true round polynomial with `beta_B e` added to `c0`; at the join the
/// verifier adds `beta_B V_B`, the two shifts cancel, and the prover is honest in round 2.
/// Counted over every pair of challenges for each of 20 instances: accepted every time.
#[test]
fn rt6_late_joining_with_fixed_coefficients_is_forged_every_time() {
	let f = GF256;
	let mut stream = Stream(7);
	for _ in 0..20 {
		let (a, b) = (Product::random(&mut stream, f, 2), Product::random(&mut stream, f, 1));
		let (beta_a, beta_b, e) = (stream.nonzero(f), stream.nonzero(f), stream.nonzero(f));
		let (v_a, v_b) = (a.sum(f), b.sum(f) ^ e);
		let delta = f.mul(beta_b, e);
		let mut accepted = 0;
		for r1 in 0..f.size() {
			// Round 1: one running claim, of group A only.
			let claim = f.mul(beta_a, v_a);
			let q1 = scale(f, beta_a, a.round(f));
			let claim = fold_implicit(f, claim, q1[0] ^ delta, q1[2], r1);
			// The join: the short group's weighted claim is added to the running claim.
			let claim = claim ^ f.mul(beta_b, v_b);
			let a1 = a.bind(f, r1);
			let q2 = add(scale(f, beta_a, a1.round(f)), scale(f, beta_b, b.round(f)));
			for r2 in 0..f.size() {
				let last = fold_implicit(f, claim, q2[0], q2[2], r2);
				let expected = f.mul(beta_a, a1.bind(f, r2).value(f)) ^ f.mul(beta_b, b.bind(f, r2).value(f));
				accepted += u32::from(last == expected);
			}
		}
		assert_eq!(accepted, f.size() * f.size(), "the false claim of the late group is accepted for every pair of challenges");
	}
}

/// RT-6 (b), the padded attempt stated exactly (referee finding F-2). **Padding is sound**:
/// group B enters from round 1 as `eq(0, x_1) F_B(x_2) = (1 + x_1) F_B(x_2)`, so the running
/// claim holds B's false claim from the start. The same constant shift then does one of two
/// things, depending on how the round polynomial is sent:
///
/// * all three coefficients sent and `p(0) + p(1) = claim` checked: the shifted true
///   polynomial sums to the true combined claim, which is not the claim: **refused in round
///   1, for every challenge** (a constant adds nothing to `p(0) + p(1)` in characteristic 2);
/// * `c0, c2` sent and the linear coefficient implicit (the build's form): the round check
///   holds by construction and the error is carried on: after round 1 the claim is off by
///   `delta (r_1 + 1)`, after round 2 by that times `r_2`. It is accepted exactly when
///   `r_1 = 1` or `r_2 = 0`: `2 * 256 - 1 = 511` pairs of 65,536, the bound `2 / |F|` a round
///   met with one root a round.
#[test]
fn rt6_the_padded_form_refuses_the_same_shift() {
	let f = GF256;
	let mut stream = Stream(8);
	for _ in 0..20 {
		let (a, b) = (Product::random(&mut stream, f, 2), Product::random(&mut stream, f, 1));
		let (beta_a, beta_b, e) = (stream.nonzero(f), stream.nonzero(f), stream.nonzero(f));
		let (v_a, v_b) = (a.sum(f), b.sum(f) ^ e);
		let delta = f.mul(beta_b, e);
		let claim0 = f.mul(beta_a, v_a) ^ f.mul(beta_b, v_b);
		// Round 1 of the padded batch: A's round polynomial and (1 + X) * (the sum of F_B).
		let t_b = f.mul(beta_b, b.sum(f));
		let q1 = add(scale(f, beta_a, a.round(f)), [t_b, t_b, 0]);
		// Explicit coefficients: the shifted true polynomial fails the round check outright.
		let shifted = [q1[0] ^ delta, q1[1], q1[2]];
		assert_ne!(eval(f, shifted, 0) ^ eval(f, shifted, 1), claim0, "explicit form: refused in round 1 whatever the challenge");
		// Implicit linear coefficient: accepted for 511 pairs of challenges exactly.
		let mut accepted = 0;
		for r1 in 0..f.size() {
			let claim = fold_implicit(f, claim0, q1[0] ^ delta, q1[2], r1);
			let a1 = a.bind(f, r1);
			let pad = f.mul(beta_b, 1 ^ r1);
			let q2 = add(scale(f, beta_a, a1.round(f)), scale(f, pad, b.round(f)));
			for r2 in 0..f.size() {
				let last = fold_implicit(f, claim, q2[0], q2[2], r2);
				let expected = f.mul(beta_a, a1.bind(f, r2).value(f)) ^ f.mul(pad, b.bind(f, r2).value(f));
				let pass = last == expected;
				assert_eq!(pass, r1 == 1 || r2 == 0, "accepted exactly when r_1 = 1 or r_2 = 0");
				accepted += u32::from(pass);
			}
		}
		assert_eq!(accepted, 511);
	}
}

/// RT-6 (c), referee finding F-1: **in a combined form, equal powers across groups cancel.**
/// Two groups of two claims each, combined into one running claim. If both groups weight
/// their claims by the same powers `alpha^0, alpha^1`, the same error `e` in claim `i` of both
/// groups cancels in characteristic 2: an honest-looking prover is accepted for every `alpha`
/// and every challenge. With distinct powers over all four claims (`alpha^0 .. alpha^3`) the
/// same instance is accepted only when `alpha^i + alpha^(2+i) = 0` or a round challenge is 0.
/// With separate running claims (the built protocol P-sh) it is never accepted: each group's
/// own claim is false and stays false unless its own round challenge is 0.
#[test]
fn rt6_equal_powers_across_groups_cancel_in_a_combined_form() {
	let f = GF256;
	let mut stream = Stream(9);
	for i in 0..2 {
		let polys = [[Product::random(&mut stream, f, 1), Product::random(&mut stream, f, 1)], [Product::random(&mut stream, f, 1), Product::random(&mut stream, f, 1)]];
		let e = stream.nonzero(f);
		// Claimed sums: claim i of both groups is false by the same e.
		let claimed = |g: usize, k: usize| polys[g][k].sum(f) ^ if k == i { e } else { 0 };
		let power = |alpha: u32, n: usize| (0..n).fold(1, |acc, _| f.mul(acc, alpha));
		let (mut equal, mut distinct, mut separate) = (0u32, 0u32, 0u32);
		for alpha in 0..f.size() {
			for r in 0..f.size() {
				// Combined, one variable, one round; the prover sends the true combined round
				// polynomial's c0, c2 for the weights in use.
				let run = |weight: &dyn Fn(usize, usize) -> u32| {
					let (mut claim, mut q, mut expected) = (0, [0u32; 3], 0);
					for g in 0..2 {
						for k in 0..2 {
							let w = weight(g, k);
							claim ^= f.mul(w, claimed(g, k));
							q = add(q, scale(f, w, polys[g][k].round(f)));
							expected ^= f.mul(w, polys[g][k].bind(f, r).value(f));
						}
					}
					fold_implicit(f, claim, q[0], q[2], r) == expected
				};
				equal += u32::from(run(&|_, k| power(alpha, k)));
				distinct += u32::from(run(&|g, k| power(alpha, 2 * g + k)));
				// Separate running claims (P-sh): each group folds its own.
				let each = (0..2).all(|g| {
					let (mut claim, mut q, mut expected) = (0, [0u32; 3], 0);
					for k in 0..2 {
						let w = power(alpha, k);
						claim ^= f.mul(w, claimed(g, k));
						q = add(q, scale(f, w, polys[g][k].round(f)));
						expected ^= f.mul(w, polys[g][k].bind(f, r).value(f));
					}
					fold_implicit(f, claim, q[0], q[2], r) == expected
				});
				separate += u32::from(each);
			}
		}
		let all = f.size() * f.size();
		assert_eq!(equal, all, "equal powers: the two errors cancel for every alpha and every challenge");
		// Distinct powers: alpha^i (1 + alpha^2) e r = 0, i.e. r = 0, alpha = 1 (the only square
		// root of 1 in characteristic 2), or alpha = 0 with i = 1.
		let zeros_of_alpha = if i == 0 { 1 } else { 2 };
		assert_eq!(distinct, zeros_of_alpha * f.size() + (f.size() - zeros_of_alpha), "distinct powers: accepted only on the roots");
		// Separate claims: alpha^i e r = 0 in each group.
		let zeros_of_alpha = if i == 0 { 0 } else { 1 };
		assert_eq!(separate, zeros_of_alpha * f.size() + (f.size() - zeros_of_alpha), "separate running claims: accepted only when r = 0 (or alpha = 0 for the claim it multiplies)");
		assert!(distinct < all / 64 && separate < all / 64);
	}
}

/// PB-T8: the round bound of Lemma P (shared-challenge parallel composition), exhaustively on
/// GF(2^4). One global round of two groups that share the challenge; each group's round
/// polynomial has degree 2 and is sent as `c0, c2` with the linear coefficient implicit from
/// the group's own running claim. For every prover strategy (every `(c0, c2)` of each group:
/// 16^4 strategies) the number of challenges after which no false group is left false is
/// counted. Lemma P: at most the larger of the two groups' round errors, `2 / |F|`: two
/// challenges of sixteen; with both groups false, both must be rescued by the same challenge,
/// and the count is still at most two (no factor for the number of groups, and no gain for
/// the prover from the second group); the bound is met.
#[test]
fn pbt8_the_round_bound_of_lemma_p_exhaustively_on_gf16() {
	let f = GF16;
	let mut stream = Stream(10);
	for trial in 0..3 {
		let polys = [Product::random(&mut stream, f, 1), Product::random(&mut stream, f, 1)];
		let truth = [polys[0].round(f), polys[1].round(f)];
		let errors = [stream.nonzero(f), stream.nonzero(f)];
		for false_groups in [[true, false], [false, true], [true, true]] {
			let claims: [u32; 2] = std::array::from_fn(|g| polys[g].sum(f) ^ if false_groups[g] { errors[g] } else { 0 });
			let mut worst = 0;
			for strategy in 0..f.size().pow(4) {
				let sent: [[u32; 2]; 2] = std::array::from_fn(|g| std::array::from_fn(|c| strategy >> (4 * (2 * g + c)) & 15));
				let rescued = (0..f.size())
					.filter(|&r| (0..2).all(|g| !false_groups[g] || fold_implicit(f, claims[g], sent[g][0], sent[g][1], r) == eval(f, truth[g], r)))
					.count();
				worst = worst.max(rescued);
			}
			assert_eq!(worst, 2, "trial {trial}, false groups {false_groups:?}: at most 2 of 16 challenges leave the false state, and some strategy reaches 2");
		}
	}
}
