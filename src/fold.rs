//! Option (c) on the one shape (parameters sections 21.3, 24): the wiring claims of the four node
//! circuits as claims on **one** multilinear polynomial, so that a node folds each child's
//! carried wiring claim and the child proof's own wiring claim into one claim by the batching
//! sumcheck it already runs, and a node carries one wiring claim whatever the depth and the
//! kinds below it.
//!
//! The four node circuits (top-0, top, internal, internal-0: kinds 0 to 3) have one shape: their
//! wiring polynomials `W_k` have the same variables `n` (`node::Uniform::n_wiring`). Define
//!
//! ```text
//! W*(x, s) = sum over k of eq(s, k) * W_k(x),     x in {0,1}^n, s in {0,1}^2 (k = s_0 + 2 s_1)
//! ```
//!
//! the multilinear extension of the four vectors laid side by side (bit vector index
//! `i | k << n`). At a Boolean `s = k` it is `W_k`, so a claim `W_k(r) = v` on the child proof of
//! kind `k` *is* the claim `W*(r, k) = v`: no new protocol, only a longer point. A child's
//! carried claim is already on `W*`. All of them enter the node's batching (`pbatch`) as one
//! group of `n + 2` variables, which reduces them to one claim `W*(r', s') = v'` the node
//! exports; the final verifier discharges it as `sum_k eq(s', k) W_k(r')`: one evaluation of each
//! kind's wiring at one point, whatever the depth.
//!
//! In a circuit the selector bits of a child of kind `f` are made from the 0/1 kind indicators
//! the node already has (`[f == 0 .. 3]`): `s_0 = [f == 1] + [f == 3]`, `s_1 = [f == 2] + [f == 3]`
//! (sums in characteristic 2 of exclusive indicators). A child without a carried claim (an
//! internal-0 node verifies leaves only) contributes it under flag 0 (weight 0, value 0).
//!
//! What it costs the batching: four wiring groups of `n` variables become one of `n + 2`, so
//! `n_max` rises by 2 (two more verifier messages, 2 x 2 more `k_q` terms of `2 N_msg`) and the
//! prover sends `3 (2 n + 1) - 4` fewer elements.
//!
//! Provenance: the batching sumcheck is the one of `src/batch.rs` (Published, as cited there);
//! extending same-length vectors by selector variables (the multilinear extension of their
//! concatenation) is folklore; no paper was read for it here, so none is cited. Its use to fold
//! the wiring claims of B's four node circuits into one carried claim is Original (the Ycash
//! developers, 2026).

use binius_field::Field;
use binius_verifier::config::B128;

use crate::batch::{Claim, Family};

/// The fold's batching challenges must be drawn from a 256-bit field (lemma rev 5,
/// `yugen-proofs/docs/lemma-tree-extraction.md`): with the default build's 128-bit GHASH field the
/// batching term, grindable through Fiat-Shamir, caps the quantum level near 60 bits. True only in
/// a build with `binius-field/challenge256` (this crate's `cat1` / `cat1t`).
pub const FOLD_FIELD_OK: bool = core::mem::size_of::<B128>() == 32;

/// Refuses the fold in a build whose challenge field is not 256 bits.
pub fn require_challenge256() -> Result<(), &'static str> {
	if FOLD_FIELD_OK { Ok(()) } else { Err("the fold (uniform nodes with W*) needs 256-bit challenges: build with --features cat1 or cat1t (binius-field/challenge256)") }
}

/// Kinds stacked: top-0 (published level 0), top (published merge), internal, internal-0.
pub const KINDS: usize = 4;
/// Selector variables: `log2 KINDS`.
pub const SEL: usize = 2;

/// `W*` as a sparse family from the four kinds' wiring families (each one set of `n` variables).
/// For tests and small systems; a node shape uses [`evaluate`] over the kinds' own evaluators.
pub fn stacked(kinds: &[&Family]) -> Family {
	assert_eq!(kinds.len(), KINDS);
	let n = kinds[0].n_vars;
	let mut set = Vec::new();
	for (k, family) in kinds.iter().enumerate() {
		assert!(family.n_vars == n && family.sets.len() == 1 && family.stamped.is_empty() && family.phased.is_none());
		set.extend(family.sets[0].iter().map(|&i| i | (k as u128) << n));
	}
	Family { n_vars: n + SEL, sets: vec![set], stamped: Vec::new(), phased: None }
}

/// The selector bits of a child of kind `f`, from its four 0/1 kind indicators.
pub fn selector<E: Clone + std::ops::Add<Output = E>>(indicators: &[E; KINDS]) -> [E; SEL] {
	[indicators[1].clone() + indicators[3].clone(), indicators[2].clone() + indicators[3].clone()]
}

/// The child proof's own claim `W_f(r) = v` as a claim on `W*`.
pub fn lift<E: Clone + std::ops::Add<Output = E>>(own: &Claim<E>, indicators: &[E; KINDS]) -> Claim<E> {
	Claim { point: own.point.iter().cloned().chain(selector(indicators)).collect(), weights: own.weights.clone(), value: own.value.clone() }
}

/// Indicators of a native kind `f`.
pub fn indicators(f: usize) -> [B128; KINDS] {
	std::array::from_fn(|k| if k == f { B128::ONE } else { B128::ZERO })
}

/// The claims of the one folded group, slot by slot: the child's carried `W*` claim (under its
/// flag: 1 if it carries one) and its own claim lifted by its kind.
pub fn group_claims<E: Clone + std::ops::Add<Output = E> + std::ops::Mul<Output = E>>(slots: &[(Claim<E>, E, Claim<E>, [E; KINDS])]) -> Vec<Claim<E>> {
	let mut out = Vec::with_capacity(2 * slots.len());
	for (carried, flag, own, ind) in slots {
		out.push(Claim {
			point: carried.point.clone(),
			weights: carried.weights.iter().map(|u| flag.clone() * u.clone()).collect(),
			value: flag.clone() * carried.value.clone(),
		});
		out.push(lift(own, ind));
	}
	out
}

/// The final verifier's discharge of a folded claim: `W*(r, s) = sum_k eq(s, k) W_k(r)`, each
/// kind's wiring by its own evaluator (a kind whose factor is zero is not evaluated).
pub fn evaluate(point: &[B128], kinds: &[&dyn Fn(&[B128]) -> B128; KINDS]) -> B128 {
	let n = point.len() - SEL;
	let (r, s) = point.split_at(n);
	let mut sum = B128::ZERO;
	for (k, eval) in kinds.iter().enumerate() {
		let factor = (0..SEL).map(|b| if k >> b & 1 == 1 { s[b] } else { B128::ONE + s[b] }).product::<B128>();
		if factor != B128::ZERO {
			sum += factor * eval(r);
		}
	}
	sum
}

/// Whether a folded claim holds, by [`evaluate`].
pub fn holds(claim: &Claim<B128>, kinds: &[&dyn Fn(&[B128]) -> B128; KINDS]) -> bool {
	claim.weights.len() == 1 && claim.weights[0] * evaluate(&claim.point, kinds) == claim.value
}

/// `W*` as a phased [`crate::phased::Shape`] from the four kinds' shapes (one shape: the same
/// `log_words` and `log_rows`). The selector variables are the two highest, above the row
/// variables (index `i | k << n`), so they are two more row bits: each part of kind `k` keeps
/// its terms and has its copies' row block raised by `k << (log_rows - part row bits)`. The
/// phased prover (`phased::Prover`) and `Shape::evaluate` then read `W*` unchanged, each kind's
/// terms once.
pub fn stacked_shape(kinds: [crate::phased::Shape; KINDS]) -> crate::phased::Shape {
	let (log_words, log_rows) = (kinds[0].log_words, kinds[0].log_rows);
	let mut parts = Vec::new();
	for (k, shape) in kinds.into_iter().enumerate() {
		assert!(shape.log_words == log_words && shape.log_rows == log_rows, "the four kinds have one shape");
		for mut part in shape.parts {
			let shift = log_rows - part.table.log_rows();
			for copy in &mut part.copies {
				copy.1 |= (k as u32) << shift;
			}
			parts.push(part);
		}
	}
	crate::phased::Shape { log_words, log_rows: log_rows + SEL, parts }
}

/// The inverse of [`stacked_shape`]: the four kinds' shapes from `W*` and the number of parts of
/// each kind (in order). Lets a final verifier check `W*` against the discharge without holding
/// the four shapes twice (parameters 26).
pub fn unstack_shape(star: crate::phased::Shape, counts: [usize; KINDS]) -> [crate::phased::Shape; KINDS] {
	let (log_words, log_rows) = (star.log_words, star.log_rows - SEL);
	assert_eq!(counts.iter().sum::<usize>(), star.parts.len());
	let mut parts = star.parts.into_iter();
	std::array::from_fn(|k| {
		let kind = parts
			.by_ref()
			.take(counts[k])
			.map(|mut part| {
				let shift = log_rows - part.table.log_rows();
				for copy in &mut part.copies {
					assert_eq!(copy.1 >> shift, k as u32, "a part of kind {k}");
					copy.1 &= (1u32 << shift) - 1;
				}
				part
			})
			.collect();
		crate::phased::Shape { log_words, log_rows, parts: kind }
	})
}
