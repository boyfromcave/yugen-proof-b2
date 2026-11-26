// Copyright 2025 Irreducible Inc.

use binius_field::{BinaryField, ExtensionField, Field, FieldOps, PackedField};
use binius_ip::channel::IPVerifierChannel;
use binius_math::{
	multilinear::{
		eq::{eq_ind_partial_eval_scalars, eq_ind_zero},
		eq_prefix::{eq_ind_prefix_eval, eq_ind_prefix_eval_tensor_algebra},
		evaluate::evaluate_inplace_scalars,
	},
	tensor_algebra::TensorAlgebra,
};

use crate::config::B1;

#[derive(Debug, thiserror::Error)]
pub enum Error {
	#[error("channel: {0}")]
	Channel(#[from] binius_ip::channel::Error),
}

/// Output of ring-switching verification.
pub struct RingSwitchVerifyOutput<F: FieldOps> {
	/// The row-batching challenges (expanded via eq_ind).
	pub eq_r_double_prime: Vec<F>,
	/// The verified sumcheck claim for BaseFold.
	pub sumcheck_claim: F,
}

/// Verify the ring-switching reduction.
///
/// Takes the expected evaluation claim and eval point, and:
/// 1. Receives s_hat_v from prover via channel
/// 2. Verifies the partial evaluation matches the expected claim
/// 3. Samples row-batching challenges
/// 4. Computes the sumcheck claim for BaseFold
///
/// Returns the eq_r_double_prime (for final check) and sumcheck claim.
///
/// ## Arguments
///
/// * `evaluation_claim` - the expected evaluation of the B1 polynomial
/// * `eval_point` - the evaluation point from shift reduction
/// * `channel` - the verifier channel for receiving/sampling
///
/// ## Preconditions
///
/// * `eval_point.len()` must equal `log_witness_elems + log_packing` where log_packing is the
///   base-2 log of the extension degree of F over B1
pub fn verify<F, C>(
	evaluation_claim: C::Elem,
	eval_point: &[C::Elem],
	channel: &mut C,
) -> Result<RingSwitchVerifyOutput<C::Elem>, Error>
where
	F: BinaryField + PackedField<Scalar = F>,
	C: IPVerifierChannel<F>,
	C::Elem: FieldOps<Scalar = F> + From<F>,
{
	// Yugen local change (VENDOR.md change 27, form T). The claim's point has `LOG_CELL_BITS`
	// packing coordinates and the message one element for each bit of a cell. When a cell is the
	// whole field this is the pin's protocol. When it is the 128-bit subfield of a 256-bit field
	// it is Construction 3.1 of Diamond and Posen, "Polylogarithmic Proofs for Multilinears over
	// Binary Towers", ePrint 2024/504, for `GF(2) < K`, at a point whose last packing coordinate
	// is 0 and with the message's upper half, which is zero for a trace of 128-bit cells, not
	// sent: `TensorAlgebra::new` pads it with zeros, and the partial evaluation over the first
	// `LOG_CELL_BITS` coordinates equals the one over all `LOG_DEGREE` at that point. The
	// row-batching challenge keeps `LOG_DEGREE` coordinates (Theorem 3.5 there: error
	// `LOG_DEGREE / |K|`).
	let log_packing = crate::config::LOG_CELL_BITS;
	assert!(log_packing <= F::LOG_DEGREE);
	let (eval_point_low, _eval_point_high) = eval_point.split_at(log_packing);

	// Receive s_hat_v
	let s_hat_v = channel.recv_many(1 << log_packing)?;

	// Verify partial eval matches expected claim
	let computed_claim = evaluate_inplace_scalars(s_hat_v.clone(), eval_point_low);
	channel.assert_zero(evaluation_claim - computed_claim)?;

	// Basis transpose
	let s_hat_u = TensorAlgebra::<B1, C::Elem>::new(s_hat_v).transpose();

	// Sample r_double_prime
	let r_double_prime = channel.sample_many(F::LOG_DEGREE);
	let eq_r_double_prime = eq_ind_partial_eval_scalars(&r_double_prime);

	// Compute sumcheck claim
	let sumcheck_claim = evaluate_inplace_scalars(s_hat_u.elems, &r_double_prime);

	Ok(RingSwitchVerifyOutput {
		eq_r_double_prime,
		sumcheck_claim,
	})
}

/// Evaluate the ring switching equality indicator at a given point.
///
/// The ring switching equality indicator is the multilinear function $A$ from [DP24],
/// Construction 3.1, generalized to an oracle of `n_pack` entries rather than a power of two
/// (binius.xyz#128, §Ring-Switching): its cell factor is the prefix indicator
/// $\mathrm{eq}_{<n}(z, y)$, so $A$ vanishes above the oracle. It is evaluated succinctly by
/// computing that indicator over the tensor algebra, where the first components live in the
/// vertical subring and the later components live in the horizontal subring. Then we apply
/// row-batching to the tensor algebra element.
///
/// `z_vals` may have more coordinates than `query`, when the claim spans a wider word-index space
/// than the oracle. The oracle is zero there, so those surplus coordinates contribute
/// $c = \prod_j (1 - z_j)$. The row-batching map is only $\mathbb{F}_2$-linear, so $c$ enters
/// through the vertical subring rather than as a scalar on the result.
///
/// ## Arguments
///
/// * `n_pack` - the oracle's length
/// * `z_vals` - the vertical evaluation point
/// * `query` - the horizontal evaluation point, over the oracle's variables
/// * `expanded_row_batch_query` - the scaling elements for row-batching
///
/// ## Pre-conditions
///
/// * `z_vals` has at least as many components as `query`
/// * `n_pack` is at most `2^query.len()`
/// * the length of `expanded_row_batch_query` must equal `FE::DEGREE`
///
/// [DP24]: <https://eprint.iacr.org/2024/504>
pub fn eval_rs_eq<F>(n_pack: usize, z_vals: &[F], query: &[F], expanded_row_batch_query: &[F]) -> F
where
	F: FieldOps<Scalar: BinaryField> + From<<F as FieldOps>::Scalar>,
{
	// Yugen local change (VENDOR.md change 42): an element type for which a bit transposition
	// is costly (circuit wires) computes the same value in the Frobenius form. A field element
	// takes the pin's path below, operation for operation.
	if F::transposition_is_costly()
		&& let Some(constants) = FrobeniusConstants::<F::Scalar>::new()
	{
		return eval_rs_eq_frobenius(&constants, n_pack, z_vals, query, expanded_row_batch_query);
	}
	eval_rs_eq_tensor(n_pack, z_vals, query, expanded_row_batch_query)
}

/// [`eval_rs_eq`] through the tensor algebra: the pin's evaluation.
pub fn eval_rs_eq_tensor<F>(
	n_pack: usize,
	z_vals: &[F],
	query: &[F],
	expanded_row_batch_query: &[F],
) -> F
where
	F: FieldOps<Scalar: BinaryField>,
{
	assert!(z_vals.len() >= query.len()); // pre-condition
	assert_eq!(expanded_row_batch_query.len(), F::Scalar::DEGREE,); // pre-condition

	let (z_vals, surplus) = z_vals.split_at(query.len());
	eq_ind_prefix_eval_tensor_algebra::<B1, F>(n_pack, z_vals, query)
		.scale_vertical(&eq_ind_zero(surplus))
		.fold_vertical(expanded_row_batch_query)
}

/// The constants of the Frobenius form of the ring-switching indicator for one field
/// (Yugen local addition, VENDOR.md change 42; see [`eval_rs_eq_frobenius`]).
///
/// The field `K` is read as `G` or as a quadratic extension `G[Y]` of `G`, where `G` has the
/// polynomial basis `1, X, .., X^(g-1)` over `GF(2)` and bit `j` of an element is the
/// coefficient of `X^j` (of `X^(j-g) Y` from `g` up). [`Self::new`] checks that reading on the
/// field's own basis and returns `None` for a field that is not of this form.
pub struct FrobeniusConstants<S> {
	/// `log2 g`.
	log_g: usize,
	/// Whether `K = G[Y]`.
	quadratic: bool,
	/// `xi[i][t] = X^(2^(i + t))` for `t < log_g`.
	xi: Vec<Vec<S>>,
	/// `kappa[i][j] = (sum over the low terms X^l of the modulus of G with l > j of
	/// X^(l - 1 - j))^(2^i)`, for `j` below the largest low term.
	kappa: Vec<Vec<S>>,
	/// `(d_0 / f'(X))^(2^i)` and `((d_0 + d_1) / f'(X))^(2^i)`: `f` the modulus of `G`,
	/// `d_0, d_1` the basis dual to `1, Y` under the trace of `K` over `G` (`d_0 = 1`,
	/// `d_1` unused, when `K = G`).
	tail: Vec<[S; 2]>,
}

impl<S: BinaryField> FrobeniusConstants<S> {
	pub fn new() -> Option<Self> {
		let degree = S::DEGREE;
		let basis = |i: usize| <S as ExtensionField<B1>>::basis(i);
		let bits = |x: S| {
			<S as ExtensionField<B1>>::iter_bases(&x)
				.map(|bit| bit == B1::ONE)
				.collect::<Vec<_>>()
		};
		if !degree.is_power_of_two() || degree < 16 {
			return None;
		}
		let x = basis(1);
		// Is the whole basis the powers of X, or the powers of X and the same times Y?
		let run = {
			let mut power = S::ONE;
			let mut run = 0;
			while run < degree && basis(run) == power {
				power *= x;
				run += 1;
			}
			run
		};
		let (g, quadratic) = if run == degree {
			(degree, false)
		} else if run == degree / 2 {
			let y = basis(run);
			let mut power = y;
			for j in 0..run {
				if basis(run + j) != power {
					return None;
				}
				power *= x;
			}
			(run, true)
		} else {
			return None;
		};
		let log_g = g.trailing_zeros() as usize;
		let from_bits = |bits: &[bool]| {
			let mut power = S::ONE;
			let mut sum = S::ZERO;
			for &bit in bits {
				if bit {
					sum += power;
				}
				power *= x;
			}
			sum
		};
		// The modulus of G: X^g is the sum of its low terms.
		let x_g = bits(Field::pow(&x, [g as u64]));
		if x_g[g..].iter().any(|&bit| bit) {
			return None;
		}
		let low = (0..g).filter(|&l| x_g[l]).collect::<Vec<_>>();
		let max_low = *low.last()?;
		if max_low >= g / 2 {
			return None;
		}
		// f'(X): the odd terms of f, each one degree down (g is even).
		let f_prime = low
			.iter()
			.filter(|&&l| l % 2 == 1)
			.map(|&l| Field::pow(&x, [(l - 1) as u64]))
			.sum::<S>();
		if f_prime == S::ZERO {
			return None;
		}
		let f_prime_inv = f_prime.invert_or_zero();
		let kappa0 = (0..max_low)
			.map(|j| {
				low.iter()
					.filter(|&&l| l > j)
					.map(|&l| Field::pow(&x, [(l - 1 - j) as u64]))
					.sum::<S>()
			})
			.collect::<Vec<_>>();
		let tail0 = if quadratic {
			// Y^2 = u Y + v with u, v in G; the minimal polynomial g(W) = W^2 + u W + v has
			// g'(Y) = u and g(W) / (W - Y) = W + (Y + u): d_0 = (Y + u) / u, d_1 = 1 / u.
			let y = basis(g);
			let y2 = bits(y * y);
			let u = from_bits(&y2[g..]);
			if u == S::ZERO {
				return None;
			}
			let u_inv = u.invert_or_zero();
			let d0 = (y + u) * u_inv;
			let d1 = u_inv;
			[d0 * f_prime_inv, (d0 + d1) * f_prime_inv]
		} else {
			[f_prime_inv, S::ZERO]
		};
		let frobenius = |start: S, n: usize| {
			let mut out = Vec::with_capacity(n);
			let mut value = start;
			for _ in 0..n {
				out.push(value);
				value = value.square();
			}
			out
		};
		let xi_all = frobenius(x, degree + log_g);
		let xi = (0..degree).map(|i| xi_all[i..i + log_g].to_vec()).collect();
		let kappa_by_j = kappa0.iter().map(|&k| frobenius(k, degree)).collect::<Vec<_>>();
		let kappa = (0..degree)
			.map(|i| kappa_by_j.iter().map(|powers| powers[i]).collect())
			.collect();
		let tails = [frobenius(tail0[0], degree), frobenius(tail0[1], degree)];
		let tail = (0..degree).map(|i| [tails[0][i], tails[1][i]]).collect();
		Some(Self { log_g, quadratic, xi, kappa, tail })
	}
}

/// [`eval_rs_eq`] in the Frobenius form: the same value, with no bit transposition (Yugen local
/// addition, VENDOR.md change 42).
///
/// **Statement.** Write `d` for the degree of `K` over `GF(2)`, `b_j` for its basis, `e` for
/// `expanded_row_batch_query` and `L(a) = sum_j e_j bit_j(a)`. The indicator is
/// `psi(T)` for `T = eq_{<m}(z (x) 1, 1 (x) y) * prod_s (1 + z_s (x) 1)` in `K (x) K` and
/// `psi(a (x) b) = L(a) b` (what `fold_vertical` computes). Then
///
/// ```text
/// psi(T) = sum over i < d of  lambda_i * eq_{<m}(z^(2^i), y) * prod_s (1 + z_s^(2^i)),
/// lambda_i = sum_j e_j D_j^(2^i),
/// ```
///
/// with `D_j` the basis dual to `b_j` under the absolute trace and `z^(2^i)` the point `z`
/// with every coordinate raised to the power `2^i`.
///
/// **Proof.** `phi_i : a (x) b -> a^(2^i) b` is a ring homomorphism `K (x) K -> K`, linear over
/// `K` on the right factor, and `eq_{<m}` is a polynomial with coefficients in `GF(2)`, so
/// `phi_i(T)` is the scalar `eq_{<m}(z^(2^i), y) prod_s (1 + z_s^(2^i))`. `L` is linear over
/// `GF(2)`: `bit_j(a) = Tr(D_j a) = sum_i (D_j a)^(2^i)`, so `L(a) = sum_i lambda_i a^(2^i)`
/// and `psi = sum_i lambda_i phi_i` on elementary tensors, hence everywhere.
///
/// **The coefficients.** For the polynomial basis `X^j` of `G = GF(2)[X] / f` the dual basis is
/// `D_j = c_j / f'(X)`, `c_j = sum over terms X^l of f with l > j of X^(l - 1 - j)` (the
/// coefficients of `f(Z) / (Z - X)`); for `K = G[Y]` the dual of `X^j Y^c` is `D_j d_c`. With
/// `e` the eq tensor of the row-batching challenges `r`, and `E_j` its marginal over the
/// coordinate of `Y`, the sum over `j` of `E_j X^(g - 1 - j)` is the product over `t` of
/// `X^(2^t) + r_t (1 + X^(2^t))`, and the low terms of `f` touch `E_j` only for `j` below the
/// largest of them. So a coefficient costs `log g` products and a few products by constants.
/// The challenges are read back from `e` as sums (`r_t` is the sum of the `e_j` with bit `t`
/// of `j` set), so the signature is the pin's.
///
/// Provenance: Original (the Ycash developers, 2026), as far as checked: the ring-switching
/// indicator and its tensor-algebra evaluation are Construction 3.1 and section 3 of Diamond
/// and Posen, "Polylogarithmic Proofs for Multilinears over Binary Towers", ePrint 2024/504
/// (as the pin cites it; that paper is not in the reference directory and was not read for
/// this change); the decomposition of `K (x) K` by the Frobenius maps and the dual of a
/// polynomial basis are standard facts of finite fields (Lidl and Niederreiter, "Finite
/// Fields", sections 2.3 and 3.4; cited from memory, not checked against the book). No error
/// term: the value is the same field element, which the tests check against the pin's path.
pub fn eval_rs_eq_frobenius<F>(
	constants: &FrobeniusConstants<F::Scalar>,
	n_pack: usize,
	z_vals: &[F],
	query: &[F],
	expanded_row_batch_query: &[F],
) -> F
where
	F: FieldOps<Scalar: BinaryField> + From<<F as FieldOps>::Scalar>,
{
	let degree = F::Scalar::DEGREE;
	assert!(z_vals.len() >= query.len()); // pre-condition
	assert_eq!(expanded_row_batch_query.len(), degree); // pre-condition
	let e = expanded_row_batch_query;
	let log_g = constants.log_g;
	let g = 1usize << log_g;
	let constant = |value: F::Scalar| F::from(value);

	// The row-batching challenges and the marginals the low terms of the modulus read.
	let r = (0..degree.trailing_zeros() as usize)
		.map(|t| {
			(0..degree)
				.filter(|j| (j >> t) & 1 == 1)
				.map(|j| e[j].clone())
				.sum::<F>()
		})
		.collect::<Vec<_>>();
	let n_low = constants.kappa[0].len();
	let marginals = (0..n_low)
		.map(|j| {
			if constants.quadratic {
				e[j].clone() + &e[j + g]
			} else {
				e[j].clone()
			}
		})
		.collect::<Vec<_>>();

	let (z_main, surplus) = z_vals.split_at(query.len());
	let whole = n_pack == 1 << query.len();
	let mut z_powers = z_vals.to_vec();
	let mut sum = F::zero();
	for i in 0..degree {
		if i > 0 {
			for z in &mut z_powers {
				*z = z.clone().square();
			}
		}
		// lambda_i.
		let top = (0..log_g)
			.map(|t| {
				let xi = constants.xi[i][t];
				constant(xi) + r[t].clone() * constant(F::Scalar::ONE + xi)
			})
			.product::<F>();
		let low = marginals
			.iter()
			.zip(&constants.kappa[i])
			.map(|(marginal, &kappa)| marginal.clone() * constant(kappa))
			.sum::<F>();
		let [tail0, tail1] = constants.tail[i];
		let tail = if constants.quadratic {
			constant(tail0) + r[log_g].clone() * constant(tail1)
		} else {
			constant(tail0)
		};
		let lambda = (top + low) * tail;
		// phi_i(T).
		let (z_i, surplus_i) = z_powers.split_at(z_main.len());
		let eq = if whole {
			z_i.iter()
				.zip(query)
				.map(|(z, y)| F::one() + z + y)
				.product::<F>()
		} else {
			eq_ind_prefix_eval(n_pack, z_i, query)
		};
		let _ = surplus;
		sum += lambda * eq * eq_ind_zero(surplus_i);
	}
	sum
}

#[cfg(test)]
mod frobenius_tests {
	use binius_field::{BinaryField, ExtensionField};
	use binius_math::multilinear::eq::eq_ind_partial_eval_scalars;
	use rand::{SeedableRng, rngs::StdRng};

	use super::*;

	fn trace<S: BinaryField>(x: S) -> S {
		let mut sum = S::ZERO;
		let mut power = x;
		for _ in 0..S::DEGREE {
			sum += power;
			power = power.square();
		}
		sum
	}

	/// The dual basis the constants stand for is the dual basis: `Tr(D_j b_l) = [j = l]`, with
	/// `D_j` rebuilt from the constants at `i = 0` (`lambda_0` at a unit tensor `e`).
	fn dual_basis_is_dual<S: BinaryField>() {
		let constants = FrobeniusConstants::<S>::new().expect("a field of the supported form");
		let degree = S::DEGREE;
		for j in (0..degree).step_by(7).chain([0, 1, 2, 6, 7, degree / 2 - 1, degree / 2, degree - 1]) {
			// lambda_i at e = unit vector j is D_j^(2^i); evaluate through the public function at
			// a point where phi_i(T) is 1 for every i (no coordinates), so the value is L(1)..
			// Here the dual element is read off directly instead.
			let mut e = vec![S::ZERO; degree];
			e[j] = S::ONE;
			let d_j = lambda::<S>(&constants, &e, 0);
			for l in 0..degree {
				let b_l = <S as ExtensionField<B1>>::basis(l);
				let t = trace(d_j * b_l);
				assert_eq!(t, if j == l { S::ONE } else { S::ZERO }, "Tr(D_{j} b_{l})");
			}
			// And the Frobenius images.
			for i in [1, 5, degree - 1] {
				let mut expected = d_j;
				for _ in 0..i {
					expected = expected.square();
				}
				assert_eq!(lambda::<S>(&constants, &e, i), expected);
			}
		}
	}

	/// `lambda_i` as the public function computes it, isolated: no coordinates, `n_pack = 1`,
	/// so `phi_i(T) = 1` and the sum over `i` is `L(1)`; the coefficient itself is recomputed
	/// here by the same formula on scalars.
	fn lambda<S: BinaryField>(constants: &FrobeniusConstants<S>, e: &[S], i: usize) -> S {
		let degree = S::DEGREE;
		let log_g = constants.log_g;
		let g = 1usize << log_g;
		let r = (0..degree.trailing_zeros() as usize)
			.map(|t| (0..degree).filter(|j| (j >> t) & 1 == 1).map(|j| e[j]).sum::<S>())
			.collect::<Vec<_>>();
		// A unit vector is not an eq tensor of field points off the cube, but it is one on the
		// cube (r in {0, 1}), where the formula must hold as well.
		let top = (0..log_g)
			.map(|t| constants.xi[i][t] + r[t] * (S::ONE + constants.xi[i][t]))
			.product::<S>();
		let low = (0..constants.kappa[i].len())
			.map(|j| (if constants.quadratic { e[j] + e[j + g] } else { e[j] }) * constants.kappa[i][j])
			.sum::<S>();
		let [tail0, tail1] = constants.tail[i];
		(top + low) * if constants.quadratic { tail0 + r[log_g] * tail1 } else { tail0 }
	}

	fn the_two_forms_agree<S: BinaryField>() {
		let constants = FrobeniusConstants::<S>::new().expect("a field of the supported form");
		let mut rng = StdRng::seed_from_u64(42);
		let mut random = |n: usize| (0..n).map(|_| S::random(&mut rng)).collect::<Vec<_>>();
		// (coordinates of the query, surplus coordinates, oracle length)
		for (n, surplus, n_pack) in [
			(0usize, 0usize, 1usize),
			(1, 0, 2),
			(3, 0, 8),
			(3, 2, 8),
			(5, 1, 32),
			(4, 0, 11),
			(4, 3, 9),
			(6, 2, 33),
			(2, 0, 3),
		] {
			let z = random(n + surplus);
			let y = random(n);
			let r = random(S::LOG_DEGREE);
			let e = eq_ind_partial_eval_scalars(&r);
			let expected = eval_rs_eq_tensor(n_pack, &z, &y, &e);
			let actual = eval_rs_eq_frobenius(&constants, n_pack, &z, &y, &e);
			assert_eq!(actual, expected, "n = {n}, surplus = {surplus}, n_pack = {n_pack}");
		}
	}

	#[test]
	fn the_frobenius_form_is_the_tensor_form_in_the_128_bit_field() {
		the_two_forms_agree::<binius_field::Ghash128b>();
		dual_basis_is_dual::<binius_field::Ghash128b>();
	}

	#[test]
	fn the_frobenius_form_is_the_tensor_form_in_the_256_bit_field() {
		the_two_forms_agree::<binius_field::GhashSq256b>();
		dual_basis_is_dual::<binius_field::GhashSq256b>();
	}

	#[test]
	fn a_field_element_takes_the_tensor_path() {
		assert!(!<binius_field::Ghash128b as FieldOps>::transposition_is_costly());
	}
}
