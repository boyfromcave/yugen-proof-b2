//! Option (c) on the one shape (`src/fold.rs`, parameters section 24): the four node kinds'
//! wiring claims as claims on one stacked polynomial `W*`, folded by the node's batching step
//! (`pbatch`) into one carried claim. Natively over a chain of nodes (the carried claim does not
//! grow with depth) and in circuit (the recorded step with the selector bits made from the kind
//! indicators); a false child claim, carried or own, and a claim under a false kind are refused.
#![cfg(feature = "recursion")]

use std::rc::Rc;

use binius_core::word::Word;
use binius_field::Field;
use binius_frontend::Wire;
use binius_hash::StdHashSuite;
use binius_recursion::{Binius64BuilderChannel, Recorded, Shared, SymbolicElem, WitnessFillerChannel, build_shared, symbolic::ELEM_WIRES};
use binius_transcript::VerifierTranscript;
use binius_verifier::config::{B128, StdChallenger};
use rand::{RngExt, SeedableRng, rngs::StdRng};
use yugen_proof_b2::{
	batch::{Claim, Family},
	fold::{self, KINDS, SEL},
	pbatch::{self, Group, GroupShape, Rules},
};

type F = B128;
const N: usize = 7;

fn random(rng: &mut StdRng) -> F {
	<F as binius_field::Random>::random(&mut *rng)
}

fn transcript() -> VerifierTranscript<StdChallenger> {
	VerifierTranscript::new(StdChallenger::default(), Vec::new())
}

/// Four kinds' wiring vectors (random sparse bit vectors of `N` variables).
fn kinds(seed: u64) -> Vec<Family> {
	let mut rng = StdRng::seed_from_u64(seed);
	(0..KINDS)
		.map(|_| Family { n_vars: N, sets: vec![(0..40).map(|_| u128::from(rng.random::<u64>()) & ((1 << N) - 1)).collect()], stamped: Vec::new(), phased: None })
		.collect()
}

fn evals(families: &[Family]) -> Vec<impl Fn(&[F]) -> F + '_> {
	families.iter().map(|f| move |p: &[F]| f.evaluate(p)[0]).collect()
}

/// A child of kind `f`: its own true claim `W_f(r) = v`.
fn own(rng: &mut StdRng, families: &[Family], f: usize) -> Claim<F> {
	let point = (0..N).map(|_| random(rng)).collect::<Vec<_>>();
	let value = families[f].evaluate(&point)[0];
	Claim { point, weights: vec![F::ONE], value }
}

/// A slot: (carried claim, its flag, own claim, indicators).
type Slot = (Claim<F>, F, Claim<F>, [F; KINDS]);

/// One node's fold: the folded group over its slots, through the built batching step.
fn fold_node(star: &Family, slots: &[Slot]) -> Result<Claim<F>, binius_ip::channel::Error> {
	let claims = fold::group_claims(slots);
	let bind = bind_of(slots);
	let group = [Group { shape: GroupShape { n_vars: N + SEL, n_sets: 1 }, claims: &claims[..] }];
	pbatch::run_native(&mut transcript(), &bind, &[star], &group).map(|mut out| out.remove(0))
}

fn bind_of(slots: &[Slot]) -> Vec<F> {
	let mut out = Vec::new();
	for (carried, flag, own, ind) in slots {
		out.extend(carried.point.iter().chain(&carried.weights).copied().chain([carried.value, *flag]));
		out.extend(own.point.iter().chain(&own.weights).copied().chain([own.value]));
		out.extend(ind);
	}
	out
}

fn none() -> Claim<F> {
	Claim { point: vec![F::ZERO; N + SEL], weights: vec![F::ONE], value: F::ZERO }
}

#[test]
fn the_stacked_polynomial_is_each_kind_at_its_selector() {
	let families = kinds(1);
	let refs = families.iter().collect::<Vec<_>>();
	let star = fold::stacked(&refs);
	let e = evals(&families);
	let by_kind: [&dyn Fn(&[F]) -> F; KINDS] = [&e[0], &e[1], &e[2], &e[3]];
	let mut rng = StdRng::seed_from_u64(2);
	for f in 0..KINDS {
		let claim = own(&mut rng, &families, f);
		let lifted = fold::lift(&claim, &fold::indicators(f));
		assert!(lifted.holds(&star), "kind {f} at its selector");
		assert!(fold::holds(&lifted, &by_kind));
		for g in (0..KINDS).filter(|&g| g != f) {
			assert!(!fold::lift(&claim, &fold::indicators(g)).holds(&star), "kind {f}'s claim under selector {g}");
		}
	}
	for _ in 0..4 {
		let point = (0..N + SEL).map(|_| random(&mut rng)).collect::<Vec<_>>();
		assert_eq!(star.evaluate(&point)[0], fold::evaluate(&point, &by_kind), "the discharge is the stacked polynomial");
	}
}

/// A binary tree of B nodes, kinds as in B (internal-0 under top-0, internal under top), eight
/// levels deep: every node folds its two children into one claim, and the root's one claim holds.
#[test]
fn a_chain_of_folds_keeps_one_true_claim_at_every_depth() {
	let families = kinds(3);
	let refs = families.iter().collect::<Vec<_>>();
	let star = fold::stacked(&refs);
	let e = evals(&families);
	let by_kind: [&dyn Fn(&[F]) -> F; KINDS] = [&e[0], &e[1], &e[2], &e[3]];
	let mut rng = StdRng::seed_from_u64(4);
	// Level 0: two internal-0 children (kind 3), no carried claim (flag 0, a garbage claim).
	let mut garbage = none();
	garbage.value = random(&mut rng);
	let slots = (0..2).map(|_| (garbage.clone(), F::ZERO, own(&mut rng, &families, 3), fold::indicators(3))).collect::<Vec<_>>();
	let mut carried = fold_node(&star, &slots).expect("top-0 folds");
	assert!(fold::holds(&carried, &by_kind));
	// Above: internal (kind 2) and top (kind 1) nodes alternate, each child carrying one claim.
	for depth in 1..8 {
		let f = if depth % 2 == 1 { 0 } else { 2 };
		let slots = vec![(carried.clone(), F::ONE, own(&mut rng, &families, f), fold::indicators(f)), (carried.clone(), F::ONE, own(&mut rng, &families, 1), fold::indicators(1))];
		let next = fold_node(&star, &slots).expect("true claims fold");
		assert_eq!(next.point.len(), N + SEL, "one claim of the one shape at depth {depth}");
		assert!(fold::holds(&next, &by_kind), "depth {depth}: the folded claim holds");
		carried = next;
	}
}

#[test]
fn an_honest_prover_cannot_complete_a_fold_of_a_false_child_claim() {
	let families = kinds(5);
	let refs = families.iter().collect::<Vec<_>>();
	let star = fold::stacked(&refs);
	let mut rng = StdRng::seed_from_u64(6);
	let slots0 = (0..2).map(|_| (none(), F::ZERO, own(&mut rng, &families, 3), fold::indicators(3))).collect::<Vec<_>>();
	let carried = fold_node(&star, &slots0).unwrap();
	let honest = vec![(carried.clone(), F::ONE, own(&mut rng, &families, 2), fold::indicators(2)), (carried.clone(), F::ONE, own(&mut rng, &families, 0), fold::indicators(0))];
	assert!(fold_node(&star, &honest).is_ok());
	// These are completeness failures of the honest prover (its last check fails on a false
	// input), not refusals by a verifier; the adversarial fold below is the soundness case.
	for slot in 0..2 {
		// A false carried claim.
		let mut bad = honest.clone();
		bad[slot].0.value += F::ONE;
		assert!(fold_node(&star, &bad).is_err(), "slot {slot}: false carried claim");
		// A false own claim.
		let mut bad = honest.clone();
		bad[slot].2.value += F::ONE;
		assert!(fold_node(&star, &bad).is_err(), "slot {slot}: false own claim");
		// A true own claim stated under another kind.
		let mut bad = honest.clone();
		bad[slot].3 = fold::indicators(if slot == 0 { 1 } else { 3 });
		assert!(fold_node(&star, &bad).is_err(), "slot {slot}: the claim under another kind");
		// A false carried claim hidden under flag 0 asserts nothing (a place without a claim),
		// so a flag-0 slot is sound only because the flag is the child's public word that the
		// node's kind rules fix (an internal-0 child, kind 3, has no carried place): checked here
		// as "the false claim does not enter", not as a refusal.
		let mut hidden = honest.clone();
		hidden[slot].0.value += F::ONE;
		hidden[slot].1 = F::ZERO;
		assert!(fold_node(&star, &hidden).is_ok());
	}
}

fn words_of(elem: F) -> [Word; ELEM_WIRES] {
	binius_recursion::symbolic::elem_words(elem).map(Word::from_u64)
}

/// The folding step recorded as a circuit: every slot element on private wires, the selector
/// bits made in circuit from the indicators (`fold::lift`), the folded claim on public wires.
struct Circuit {
	recorded: Recorded,
	inputs: Vec<[Wire; ELEM_WIRES]>,
	exports: Vec<Wire>,
}

impl Circuit {
	fn build(n_slots: usize) -> Self {
		let shared = Rc::new(Shared::new());
		let mut inputs = Vec::new();
		let mut elem = || {
			let wires: [Wire; ELEM_WIRES] = std::array::from_fn(|_| shared.builder().add_witness());
			inputs.push(wires);
			SymbolicElem::from_wire_slice(&shared, &wires)
		};
		let mut slots = Vec::new();
		for _ in 0..n_slots {
			let point = (0..N + SEL).map(|_| elem()).collect::<Vec<_>>();
			let carried = Claim { point, weights: vec![elem()], value: elem() };
			let flag = elem();
			let point = (0..N).map(|_| elem()).collect::<Vec<_>>();
			let own = Claim { point, weights: vec![elem()], value: elem() };
			let ind: [SymbolicElem; KINDS] = std::array::from_fn(|_| elem());
			slots.push((carried, flag, own, ind));
		}
		let mut bind = Vec::new();
		for (carried, flag, own, ind) in &slots {
			bind.extend(carried.point.iter().chain(&carried.weights).cloned().chain([carried.value.clone(), flag.clone()]));
			bind.extend(own.point.iter().chain(&own.weights).cloned().chain([own.value.clone()]));
			bind.extend(ind.iter().cloned());
		}
		let bind = bind.into_iter().map(|e| (e, F::ZERO)).collect::<Vec<_>>();
		let claims = fold::group_claims(&slots);
		let group = [Group { shape: GroupShape { n_vars: N + SEL, n_sets: 1 }, claims: &claims[..] }];
		let mut channel = Binius64BuilderChannel::over(Rc::clone(&shared));
		let out = pbatch::run(&mut channel, &bind, &group, Rules::default(), |_| [F::ZERO; 2], |_, _, _| vec![F::ZERO]).expect("recorded");
		let elems = out.iter().flat_map(|c| c.point.iter().chain(&c.weights).cloned().chain([c.value.clone()])).collect::<Vec<_>>();
		let exports = channel.bind_public_elems(&elems);
		drop((out, elems, claims, bind, slots));
		drop(shared);
		Self { recorded: build_shared(channel.into_shared()), inputs, exports }
	}

	/// Whether the recorded step is satisfied by the replay of these slots.
	fn satisfied(&self, star: &Family, slots: &[Slot]) -> bool {
		let mut filler = self.recorded.circuit.new_witness_filler();
		for (wires, elem) in self.inputs.iter().zip(bind_of(slots)) {
			for (&wire, word) in wires.iter().zip(words_of(elem)) {
				filler[wire] = word;
			}
		}
		let claims = fold::group_claims(slots);
		let group = [Group { shape: GroupShape { n_vars: N + SEL, n_sets: 1 }, claims: &claims[..] }];
		let out = {
			let mut t = transcript();
			let mut channel = WitnessFillerChannel::<_, StdChallenger, StdHashSuite>::new(&mut t, &mut filler, self.recorded.inputs.clone());
			let out = pbatch::run_native(&mut channel, &bind_of(slots), &[star], &group);
			channel.finish();
			match out {
				Ok(out) => out,
				Err(_) => return false,
			}
		};
		for (wires, elem) in self.exports.chunks(ELEM_WIRES).zip(out.iter().flat_map(|c| c.point.iter().chain(&c.weights).copied().chain([c.value])).collect::<Vec<_>>()) {
			for (&wire, word) in wires.iter().zip(words_of(elem)) {
				filler[wire] = word;
			}
		}
		if self.recorded.circuit.populate_wire_witness(&mut filler).is_err() {
			return false;
		}
		self.recorded.circuit.constraint_system().verify(&filler.into_value_vec()).is_ok()
	}
}

#[test]
fn the_fold_in_circuit_accepts_true_claims_and_refuses_a_false_child_claim() {
	let families = kinds(7);
	let refs = families.iter().collect::<Vec<_>>();
	let star = fold::stacked(&refs);
	let mut rng = StdRng::seed_from_u64(8);
	let slots0 = (0..2).map(|_| (none(), F::ZERO, own(&mut rng, &families, 3), fold::indicators(3))).collect::<Vec<_>>();
	let carried = fold_node(&star, &slots0).unwrap();
	let honest = vec![(carried.clone(), F::ONE, own(&mut rng, &families, 2), fold::indicators(2)), (carried.clone(), F::ONE, own(&mut rng, &families, 1), fold::indicators(1))];
	let circuit = Circuit::build(2);
	assert!(circuit.satisfied(&star, &slots0), "the level-0 fold (flag-0 carried places)");
	assert!(circuit.satisfied(&star, &honest), "true claims");
	let mut bad = honest.clone();
	bad[1].0.value += F::ONE;
	assert!(!circuit.satisfied(&star, &bad), "a false carried claim");
	let mut bad = honest.clone();
	bad[0].2.value += F::ONE;
	assert!(!circuit.satisfied(&star, &bad), "a false own claim");
	let mut bad = honest;
	bad[0].3 = fold::indicators(0);
	assert!(!circuit.satisfied(&star, &bad), "an own claim under a false kind");
}

/// Fold referee condition 6: an adversarial fold. The prover sends any round messages (here all
/// zero) and states the final value `W*(r')` that the step's last check needs, so the folding
/// step is satisfied over a false child claim; the folded claim it exports is then false, and
/// the root's discharge (`fold::holds`, as `uroot::check_root` runs it) refuses it.
#[test]
fn an_adversarial_fold_passes_the_step_with_a_false_child_claim_and_the_root_refuses_it() {
	use binius_ip::channel::IPVerifierChannel;
	let families = kinds(9);
	let refs = families.iter().collect::<Vec<_>>();
	let star = fold::stacked(&refs);
	let e = evals(&families);
	let by_kind: [&dyn Fn(&[F]) -> F; KINDS] = [&e[0], &e[1], &e[2], &e[3]];
	let mut rng = StdRng::seed_from_u64(10);
	let slots0 = (0..2).map(|_| (none(), F::ZERO, own(&mut rng, &families, 3), fold::indicators(3))).collect::<Vec<_>>();
	let carried = fold_node(&star, &slots0).unwrap();
	let mut slots = vec![(carried.clone(), F::ONE, own(&mut rng, &families, 2), fold::indicators(2)), (carried, F::ONE, own(&mut rng, &families, 0), fold::indicators(0))];
	slots[1].2.value += F::ONE;
	assert!(fold_node(&star, &slots).is_err(), "the honest prover cannot complete it");
	let claims = fold::group_claims(&slots);
	let bind = bind_of(&slots);
	let shape = GroupShape { n_vars: N + SEL, n_sets: 1 };
	// The adversary replays the transcript: the label, the bound elements, alpha, then a zero
	// message and a challenge a round.
	let mut replica = transcript();
	let schedule = pbatch::Schedule::of(&[shape]);
	IPVerifierChannel::<F>::observe_one(&mut replica, pbatch::label(&schedule, &[claims.len()]));
	for &b in &bind {
		IPVerifierChannel::<F>::observe_one(&mut replica, b);
	}
	let alpha: F = IPVerifierChannel::<F>::sample(&mut replica);
	let mut rs = Vec::new();
	for _ in 0..schedule.n_max {
		IPVerifierChannel::<F>::observe_one(&mut replica, F::ZERO);
		IPVerifierChannel::<F>::observe_one(&mut replica, F::ZERO);
		rs.push(IPVerifierChannel::<F>::sample(&mut replica));
	}
	// With c0 = c2 = 0 the running claim is multiplied by each challenge.
	let mut power = F::ONE;
	let (mut sum, mut weight) = (F::ZERO, F::ZERO);
	for claim in &claims {
		sum += power * claim.value;
		let eq = claim.point.iter().zip(&rs).map(|(&z, &r)| F::ONE + z + r).product::<F>();
		weight += power * claim.weights[0] * eq;
		power *= alpha;
	}
	let last = rs.iter().fold(sum, |acc, &r| acc * r);
	assert!(weight != F::ZERO);
	let stated = last * binius_field::arithmetic_traits::InvertOrZero::invert_or_zero(weight);
	let pairs = bind.iter().map(|&b| (b, b)).collect::<Vec<_>>();
	let group = [Group { shape, claims: &claims[..] }];
	let folded = pbatch::run(&mut transcript(), &pairs, &group, Rules::default(), |_| [F::ZERO; 2], |_, _, _| vec![stated]).expect("the step is satisfied").remove(0);
	assert_eq!(folded.point, rs, "the folded claim is at the replayed point");
	assert!(!fold::holds(&folded, &by_kind), "the root refuses the adversarial fold");
	assert!(!folded.holds(&star));
}
