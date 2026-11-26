//! Same-shape batching of deferred claims (`src/batch.rs`): the family is the polynomial the
//! pinned verifier evaluates, K true claims reduce to one true claim, and one false claim among
//! them does not pass.

use binius_core::constraint_system::{ConstraintSystem, InoutSegment};
use binius_field::{Field, util::FieldFn};
use binius_frontend::CircuitBuilder;
use binius_math::multilinear::eq::eq_ind_partial_eval_scalars;
use binius_spartan_frontend::constraint_system::WitnessSegment;
use binius_transcript::VerifierTranscript;
use binius_verifier::{
	config::{B128, StdChallenger},
	protocols::shift::WiringInfo,
};
use rand::{SeedableRng, rngs::StdRng};
use yugen_proof_b2::batch::{Claim, Family, powers, reduce_native};

fn toy() -> ConstraintSystem {
	let b = CircuitBuilder::new();
	let (x, y, z) = (b.add_inout(), b.add_inout(), b.add_inout());
	let mut acc = b.band(x, b.rotr(y, 7));
	for i in 0..40 {
		let (sum, _) = b.iadd_cin_cout(acc, b.shl(y, i), b.add_constant_64(0));
		acc = b.select(b.shl(sum, 63 - i), b.bxor(sum, x), b.band(sum, b.add_witness()));
	}
	b.assert_eq("z", z, acc);
	b.build().constraint_system().clone()
}

fn random(rng: &mut StdRng, n: usize) -> Vec<B128> {
	(0..n).map(|_| <B128 as binius_field::Random>::random(&mut *rng)).collect()
}

fn transcript() -> VerifierTranscript<StdChallenger> {
	VerifierTranscript::new(StdChallenger::default(), Vec::new())
}

#[test]
fn wiring_claims_of_one_system_reduce_to_one() {
	let mut rng = StdRng::seed_from_u64(11);
	let cs = toy();
	let info = WiringInfo::new(&cs, InoutSegment::Public);
	let family = Family::of_wiring(&info);
	for k in [1, 2, 5, 16] {
		let claims = (0..k)
			.map(|_| {
				let point = random(&mut rng, family.n_vars);
				// The family is the polynomial the pinned verifier evaluates.
				let value: B128 = info.call_native(&point);
				assert_eq!(family.evaluate(&point), vec![value]);
				Claim { point, weights: vec![B128::ONE], value }
			})
			.collect::<Vec<_>>();
		let mut channel = transcript();
		let reduced = reduce_native(&mut channel, &family, &claims).unwrap();
		assert!(reduced.holds(&family), "k = {k}: the reduced claim holds");
		assert_eq!(reduced.value, FieldFn::<B128>::call_native(&info, &reduced.point));

		// One false claim: the reduction runs (the prover computes honest messages for the
		// claims as given), and its last check fails.
		for bad in [0, k - 1] {
			let mut wrong = claims.clone();
			wrong[bad].value += B128::ONE;
			let mut channel = transcript();
			assert!(reduce_native(&mut channel, &family, &wrong).is_err(), "k = {k}: claim {bad} is false");
		}
	}
}

#[test]
fn wrapper_claims_of_one_segment_reduce_to_one() {
	let mut rng = StdRng::seed_from_u64(12);
	let verifier = yugen_proof_b2::params::Row::of_build(yugen_proof_b2::params::Row::build_rates().0).zk_verifier(toy(), true);
	let cs = verifier.outer_iop_verifier().constraint_system();
	let n_x = cs.mul_constraints().len().next_power_of_two().trailing_zeros() as usize;
	for segment in [WitnessSegment::Public, WitnessSegment::Precommit, WitnessSegment::Private] {
		let n_wires = cs
			.mul_constraints()
			.iter()
			.flat_map(|c| [&c.a, &c.b, &c.c])
			.flat_map(|operand| operand.wires())
			.filter(|index| index.segment == segment)
			.map(|index| index.index as usize + 1)
			.max()
			.unwrap_or(1);
		let n_y = n_wires.next_power_of_two().trailing_zeros() as usize;
		let family = Family::of_wrapper_segment(cs.mul_constraints(), segment, n_y, n_x);
		let claims = (0..3)
			.map(|_| {
				let (r_y, r_x) = (random(&mut rng, n_y), random(&mut rng, n_x));
				let lambda = <B128 as binius_field::Random>::random(&mut rng);
				let value = binius_spartan_verifier::wiring::evaluate_segment_wiring_mle(
					cs.mul_constraints(),
					segment,
					&lambda,
					&eq_ind_partial_eval_scalars(&r_x),
					&r_y,
				);
				let claim = Claim { point: [r_y, r_x].concat(), weights: powers(&lambda, 3), value };
				assert!(claim.holds(&family), "{segment:?}: the family is the wrapper's wiring evaluation");
				claim
			})
			.collect::<Vec<_>>();
		let mut channel = transcript();
		let reduced = reduce_native(&mut channel, &family, &claims).unwrap();
		assert!(reduced.holds(&family));
		// The reduced claim in the wrapper's own form: (r_y | r_x, mu).
		let (r_y, r_x) = reduced.point.split_at(n_y);
		let again = binius_spartan_verifier::wiring::evaluate_segment_wiring_mle(
			cs.mul_constraints(),
			segment,
			&reduced.weights[1],
			&eq_ind_partial_eval_scalars(r_x),
			r_y,
		);
		assert_eq!(again, reduced.value);
		let mut wrong = claims.clone();
		wrong[1].value += B128::ONE;
		let mut channel = transcript();
		assert!(reduce_native(&mut channel, &family, &wrong).is_err());
	}
}
