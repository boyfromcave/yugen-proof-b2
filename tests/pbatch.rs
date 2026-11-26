//! Parallel-round batching (`src/pbatch.rs`, protocol P-sh): the tests of the decision record
//! (`yugen-proofs/docs/decision-b-parallel-batching.md` section 11: PB-T1 to PB-T5, PB-T7) and
//! of the referee (`yugen-proofs/docs/b-batching-and-hash-referee.md` section 6: RT-1 to RT-5),
//! on the built verifier, natively and in circuit. PB-T6 / RT-6 and PB-T8 (small fields) are
//! `tests/pbatch_toy.rs`. Each test names the condition or test it is.
//!
//! "In circuit" here: `pbatch::run` recorded on the builder channel as a constraint system, a
//! witness made by replaying the same prover on the filler channel, and the constraint system
//! checked on that witness. A refusal in circuit is an unsatisfied constraint system.
#![cfg(feature = "recursion")]

use std::{cell::RefCell, rc::Rc};

use binius_core::{constraint_system::ValueVec, word::Word};
use binius_field::Field;
use binius_frontend::Wire;
use binius_hash::StdHashSuite;
use binius_ip::channel::IPVerifierChannel;
use binius_recursion::{Binius64BuilderChannel, Recorded, Shared, SymbolicElem, WitnessFillerChannel, build_shared, symbolic::ELEM_WIRES};
use binius_transcript::VerifierTranscript;
use binius_verifier::config::{B128, StdChallenger};
use rand::{RngExt, SeedableRng, rngs::StdRng};
use yugen_proof_b2::{
	batch::{self, Claim, Family, powers},
	pbatch::{self, Ask, Group, GroupShape, Rules, Schedule, Tap},
};

type F = B128;

fn random(rng: &mut StdRng) -> F {
	<F as binius_field::Random>::random(&mut *rng)
}

/// `(n_vars, n_sets, claims)` a group.
type Spec = (usize, usize, usize);

/// Families of random bit vectors and true claims on them.
struct Instance {
	specs: Vec<Spec>,
	families: Vec<Family>,
	claims: Vec<Vec<Claim<F>>>,
}

impl Instance {
	fn new(seed: u64, specs: &[Spec]) -> Self {
		let mut rng = StdRng::seed_from_u64(seed);
		let mut families = Vec::new();
		let mut claims = Vec::new();
		for &(n_vars, n_sets, k) in specs {
			let sets = (0..n_sets).map(|_| (0..3 + 2 * n_vars).map(|_| u128::from(rng.random::<u64>()) & ((1u128 << n_vars) - 1)).collect::<Vec<u128>>()).collect::<Vec<_>>();
			let family = Family { n_vars, sets, stamped: Vec::new(), phased: None };
			claims.push(
				(0..k)
					.map(|_| {
						let point = (0..n_vars).map(|_| random(&mut rng)).collect::<Vec<_>>();
						let weights = if n_sets == 1 { vec![F::ONE] } else { powers(&random(&mut rng), n_sets) };
						let value = family.evaluate(&point).iter().zip(&weights).map(|(&s, &u)| s * u).sum();
						Claim { point, weights, value }
					})
					.collect::<Vec<_>>(),
			);
			families.push(family);
		}
		Self { specs: specs.to_vec(), families, claims }
	}

	fn schedule(&self) -> Schedule {
		Schedule::of(&self.specs.iter().map(|&(n_vars, n_sets, _)| GroupShape { n_vars, n_sets }).collect::<Vec<_>>())
	}

	/// The groups shortest and longest in variables (the first of each).
	fn shortest_longest(&self) -> (usize, usize) {
		let n = |g: &usize| self.specs[*g].0;
		((0..self.specs.len()).min_by_key(n).unwrap(), (0..self.specs.len()).rev().max_by_key(n).unwrap())
	}
}

fn groups<'a>(inst: &Instance, claims: &'a [Vec<Claim<F>>]) -> Vec<Group<'a, F>> {
	inst.specs.iter().zip(claims).map(|(&(n_vars, n_sets, _), claims)| Group { shape: GroupShape { n_vars, n_sets }, claims }).collect()
}

/// Every element the claims are made of, in order: what the step binds before `alpha`.
fn elements(claims: &[Vec<Claim<F>>]) -> Vec<F> {
	claims.iter().flatten().flat_map(|claim| claim.point.iter().chain(&claim.weights).copied().chain([claim.value])).collect()
}

fn transcript() -> VerifierTranscript<StdChallenger> {
	VerifierTranscript::new(StdChallenger::default(), Vec::new())
}

/// What a tampering prover is shown: the honest message and every challenge drawn so far
/// (`drawn[0]` is `alpha`, `drawn[j]` the challenge of global round `j`).
type Tamper<'a> = &'a mut dyn FnMut(&Ask<'_, F>, [F; 2], &[F]) -> [F; 2];
type TamperFinals<'a> = &'a mut dyn FnMut(usize, Vec<F>, &[F], Option<&F>) -> Vec<F>;

fn keep(_: &Ask<'_, F>, honest: [F; 2], _: &[F]) -> [F; 2] {
	honest
}

fn keep_finals(_: usize, honest: Vec<F>, _: &[F], _: Option<&F>) -> Vec<F> {
	honest
}

/// Runs the built verifier (`pbatch::run`) on `channel` against a prover that computes every
/// group's honest messages (the messages of a group's sumcheck are functions of its family,
/// its claims' points and weights and the challenges; a claimed value does not enter them) and
/// passes each through `tamper`. Returns the result and every challenge drawn.
fn play<C: IPVerifierChannel<F, Elem = F>>(
	channel: &mut C,
	inst: &Instance,
	claims: &[Vec<Claim<F>>],
	rules: Rules,
	tamper: Tamper<'_>,
	tamper_finals: TamperFinals<'_>,
) -> (Result<Vec<Claim<F>>, binius_ip::channel::Error>, Vec<F>) {
	let drawn = RefCell::new(Vec::<F>::new());
	let provers = RefCell::new(Vec::<Option<batch::Prover<'_>>>::new());
	let bind = elements(claims).into_iter().map(|elem| (elem, elem)).collect::<Vec<_>>();
	let list = groups(inst, claims);
	let result = {
		let mut tap = Tap { inner: channel, drawn: &drawn };
		pbatch::run(
			&mut tap,
			&bind,
			&list,
			rules,
			|ask| {
				let mut provers = provers.borrow_mut();
				if provers.is_empty() {
					let alpha = drawn.borrow()[0];
					*provers = inst.families.iter().zip(claims).map(|(family, claims)| Some(batch::Prover::new(family, claims, alpha))).collect();
				}
				// The honest prover of a group takes the challenge of the group's previous
				// round: the previous global challenge (and under the mutated rules the
				// drawn list already holds this round's, so it is taken from `ask`).
				let challenge = if ask.round == 0 { None } else { ask.last.copied() };
				let honest = provers[ask.group].as_mut().expect("live").message(challenge);
				tamper(&ask, honest, &drawn.borrow())
			},
			|g, last, mu| {
				let honest = provers.borrow_mut()[g].take().expect("live").finish(*last);
				tamper_finals(g, honest, &drawn.borrow(), mu)
			},
		)
	};
	(result, drawn.into_inner())
}

fn native(inst: &Instance, claims: &[Vec<Claim<F>>], rules: Rules, tamper: Tamper<'_>, tamper_finals: TamperFinals<'_>) -> (Result<Vec<Claim<F>>, binius_ip::channel::Error>, Vec<F>) {
	play(&mut transcript(), inst, claims, rules, tamper, tamper_finals)
}

/// A transcript that checks nothing (as the witness filler's channel): the run goes on past a
/// failed check, so the challenges after it can be read (PB-T3).
struct Unchecked(VerifierTranscript<StdChallenger>);

impl IPVerifierChannel<F> for Unchecked {
	type Elem = F;

	fn recv_one(&mut self) -> Result<F, binius_ip::channel::Error> {
		self.0.recv_one()
	}

	fn sample(&mut self) -> F {
		IPVerifierChannel::<F>::sample(&mut self.0)
	}

	fn observe_one(&mut self, val: F) -> F {
		self.0.observe_one(val)
	}

	fn assert_zero(&mut self, _: F) -> Result<(), binius_ip::channel::Error> {
		Ok(())
	}
}

/// Every challenge of a run that is not stopped at a failed check.
fn challenges(inst: &Instance, claims: &[Vec<Claim<F>>], tamper: Tamper<'_>, tamper_finals: TamperFinals<'_>) -> Vec<F> {
	let (result, drawn) = play(&mut Unchecked(transcript()), inst, claims, Rules::default(), tamper, tamper_finals);
	assert!(result.is_ok());
	assert_eq!(drawn.len(), inst.schedule().verifier_messages());
	drawn
}

/// Whether the native run accepted with every outgoing claim true.
fn accepted_true(inst: &Instance, result: &Result<Vec<Claim<F>>, binius_ip::channel::Error>) -> bool {
	result.as_ref().is_ok_and(|out| out.iter().zip(&inst.families).all(|(claim, family)| claim.holds(family)))
}

/// `pbatch::run` as a circuit: the claims' elements on private wires, the outgoing claims on
/// public wires.
struct Circuit {
	recorded: Recorded,
	inputs: Vec<[Wire; ELEM_WIRES]>,
	exports: Vec<Wire>,
}

fn words_of(elem: F) -> [Word; ELEM_WIRES] {
	binius_recursion::symbolic::elem_words(elem).map(Word::from_u64)
}

fn export_elements(claims: &[Claim<F>]) -> Vec<F> {
	claims.iter().flat_map(|claim| claim.point.iter().chain(&claim.weights).copied().chain([claim.value])).collect()
}

impl Circuit {
	fn build(inst: &Instance, rules: Rules) -> Self {
		let shared = Rc::new(Shared::new());
		let mut inputs = Vec::new();
		let claims = inst
			.specs
			.iter()
			.map(|&(n_vars, n_sets, k)| {
				(0..k)
					.map(|_| {
						let mut elem = || {
							let wires: [Wire; ELEM_WIRES] = std::array::from_fn(|_| shared.builder().add_witness());
							inputs.push(wires);
							SymbolicElem::from_wire_slice(&shared, &wires)
						};
						let point = (0..n_vars).map(|_| elem()).collect::<Vec<_>>();
						let weights = (0..n_sets).map(|_| elem()).collect::<Vec<_>>();
						Claim { point, weights, value: elem() }
					})
					.collect::<Vec<_>>()
			})
			.collect::<Vec<_>>();
		let bind = claims.iter().flatten().flat_map(|claim| claim.point.iter().chain(&claim.weights).cloned().chain([claim.value.clone()])).map(|elem| (elem, F::ZERO)).collect::<Vec<_>>();
		let list = inst.specs.iter().zip(&claims).map(|(&(n_vars, n_sets, _), claims)| Group { shape: GroupShape { n_vars, n_sets }, claims: &claims[..] }).collect::<Vec<_>>();
		let mut channel = Binius64BuilderChannel::over(Rc::clone(&shared));
		let out = pbatch::run(&mut channel, &bind, &list, rules, |_| [F::ZERO; 2], |g, _, _| vec![F::ZERO; inst.specs[g].1]).expect("recorded");
		let elems = out.iter().flat_map(|claim| claim.point.iter().chain(&claim.weights).cloned().chain([claim.value.clone()])).collect::<Vec<_>>();
		let exports = channel.bind_public_elems(&elems);
		drop((out, elems));
		drop(list);
		drop((bind, claims));
		drop(shared);
		Self { recorded: build_shared(channel.into_shared()), inputs, exports }
	}

	/// The witness of a replay, or `None` when the constraint system is not satisfied.
	fn replay(&self, inst: &Instance, claims: &[Vec<Claim<F>>], rules: Rules, tamper: Tamper<'_>, tamper_finals: TamperFinals<'_>) -> Option<(ValueVec, Vec<Claim<F>>)> {
		let mut filler = self.recorded.circuit.new_witness_filler();
		for (wires, elem) in self.inputs.iter().zip(elements(claims)) {
			for (&wire, word) in wires.iter().zip(words_of(elem)) {
				filler[wire] = word;
			}
		}
		let out = {
			let mut transcript = transcript();
			let mut channel = WitnessFillerChannel::<_, StdChallenger, StdHashSuite>::new(&mut transcript, &mut filler, self.recorded.inputs.clone());
			// The filler channel checks nothing: a failed check is an unsatisfied constraint.
			let out = play(&mut channel, inst, claims, rules, tamper, tamper_finals).0.expect("the filler channel does not refuse");
			channel.finish();
			out
		};
		for (wires, elem) in self.exports.chunks(ELEM_WIRES).zip(export_elements(&out)) {
			for (&wire, word) in wires.iter().zip(words_of(elem)) {
				filler[wire] = word;
			}
		}
		self.recorded.circuit.populate_wire_witness(&mut filler).ok()?;
		let values = filler.into_value_vec();
		self.recorded.circuit.constraint_system().verify(&values).ok()?;
		Some((values, out))
	}
}

const LENGTHS: [usize; 7] = [9, 4, 7, 4, 2, 6, 1];

fn specs(n_groups: usize, k: usize) -> Vec<Spec> {
	(0..n_groups).map(|g| (LENGTHS[g], if g % 2 == 1 { 3 } else { 1 }, k)).collect()
}

/// PB-T1, PB-T4 (first half), RT-5 (the suffix): true claims in 1 to 7 groups of different
/// lengths, 1, 2, 5 and 16 claims a group, reduce to true claims; every group's point is its
/// suffix of the shared challenges; the verifier's messages are the schedule's.
#[test]
fn pbt1_true_claims_reduce_to_true_claims_at_the_suffix() {
	for n_groups in 1..=7 {
		for k in [1, 2, 5, 16] {
			let inst = Instance::new(100 + n_groups as u64, &specs(n_groups, k));
			let schedule = inst.schedule();
			let (result, drawn) = native(&inst, &inst.claims, Rules::default(), &mut keep, &mut keep_finals);
			let out = result.expect("true claims are accepted");
			assert_eq!(drawn.len(), schedule.verifier_messages(), "{n_groups} groups: alpha, one challenge a round, mu");
			assert_eq!(drawn.len(), 1 + schedule.n_max + usize::from(n_groups >= 2));
			for (g, claim) in out.iter().enumerate() {
				assert!(claim.holds(&inst.families[g]), "{n_groups} groups, {k} claims: group {g} reduces to a true claim");
				// U-1, end alignment: the last n_g shared challenges, in order.
				let n = inst.specs[g].0;
				assert_eq!(claim.point, drawn[1 + schedule.n_max - n..1 + schedule.n_max], "group {g}: the suffix");
				assert_eq!(schedule.start(g), schedule.n_max - n + 1);
			}
			// The same through the library's own prover driver (`run_native`).
			let refs = inst.families.iter().collect::<Vec<_>>();
			let again = pbatch::run_native(&mut transcript(), &elements(&inst.claims), &refs, &groups(&inst, &inst.claims)).unwrap();
			assert!(again.iter().zip(&out).all(|(a, b)| a.point == b.point && a.value == b.value && a.weights == b.weights));
		}
	}
}

/// PB-T1 in circuit: the recorded verifier is satisfied by the replay of true claims and
/// exports the native run's claims.
#[test]
fn pbt1_in_circuit() {
	for (n_groups, k) in [(1, 1), (3, 2), (5, 5)] {
		let inst = Instance::new(200 + n_groups as u64, &specs(n_groups, k));
		let circuit = Circuit::build(&inst, Rules::default());
		let (_, out) = circuit.replay(&inst, &inst.claims, Rules::default(), &mut keep, &mut keep_finals).expect("satisfied");
		let reference = native(&inst, &inst.claims, Rules::default(), &mut keep, &mut keep_finals).0.unwrap();
		assert!(out.iter().zip(&reference).all(|(a, b)| a.point == b.point && a.value == b.value), "the circuit's transcript is the native one");
	}
}

fn falsify(claims: &[Vec<Claim<F>>], at: &[(usize, usize)], error: F) -> Vec<Vec<Claim<F>>> {
	let mut wrong = claims.to_vec();
	for &(g, i) in at {
		wrong[g][i].value += error;
	}
	wrong
}

/// PB-T2: one false claim in any one group (every place of the group in the group order,
/// the shortest and the longest among them), and one in each of two groups, is refused:
/// natively and in circuit.
#[test]
fn pbt2_false_claims_are_refused() {
	let inst = Instance::new(300, &specs(5, 3));
	let circuit = Circuit::build(&inst, Rules::default());
	let error = F::ONE + random(&mut StdRng::seed_from_u64(1));
	let mut cases = (0..5).flat_map(|g| [vec![(g, 0)], vec![(g, 2)]]).collect::<Vec<_>>();
	let (shortest, longest) = inst.shortest_longest();
	cases.extend([vec![(shortest, 1), (longest, 1)], vec![(0, 0), (1, 0)], vec![(1, 2), (3, 2)], vec![(shortest, 0), (longest, 2)]]);
	for case in cases {
		let wrong = falsify(&inst.claims, &case, error);
		assert!(native(&inst, &wrong, Rules::default(), &mut keep, &mut keep_finals).0.is_err(), "false claims at {case:?}: refused natively");
		assert!(circuit.replay(&inst, &wrong, Rules::default(), &mut keep, &mut keep_finals).is_none(), "false claims at {case:?}: the circuit is unsatisfied");
	}
}

/// PB-T3 (C-2, C-3): changing one coefficient of one group in global round `j` changes `r_j`
/// and every later challenge and none before; `alpha` changes with every claim element of
/// every group; and with the schedule (C-4, C-7: the label).
#[test]
fn pbt3_binding_of_every_coefficient_and_every_claim_element() {
	let inst = Instance::new(400, &specs(4, 2));
	let schedule = inst.schedule();
	let honest = challenges(&inst, &inst.claims, &mut keep, &mut keep_finals);
	for g in 0..4 {
		for j in schedule.start(g)..=schedule.n_max {
			for which in 0..2 {
				let round = j - schedule.start(g);
				let drawn = challenges(
					&inst,
					&inst.claims,
					&mut |ask: &Ask<'_, F>, mut honest: [F; 2], _: &[F]| {
						if ask.group == g && ask.round == round {
							honest[which] += F::ONE;
						}
						honest
					},
					&mut keep_finals,
				);
				// drawn[0] is alpha and drawn[j] the challenge of round j.
				assert_eq!(drawn[..j], honest[..j], "group {g}, round {j}: no earlier challenge moves");
				assert!((j..drawn.len()).all(|i| drawn[i] != honest[i]), "group {g}, round {j}, coefficient {which}: r_j and every later challenge move");
			}
		}
		// A changed s_o moves mu and nothing before it.
		for o in 0..inst.specs[g].1 {
			let drawn = challenges(&inst, &inst.claims, &mut keep, &mut |group: usize, mut values: Vec<F>, _: &[F], _: Option<&F>| {
				if group == g {
					values[o] += F::ONE;
				}
				values
			});
			let last = drawn.len() - 1;
			assert_eq!(drawn[..last], honest[..last]);
			assert_ne!(drawn[last], honest[last], "group {g}: mu is drawn after its s_{o}");
		}
	}
	// Every claim element of every group is bound before alpha.
	let n_elements = elements(&inst.claims).len();
	let mut moved = 0;
	for g in 0..4 {
		for i in 0..2 {
			let n_vars = inst.specs[g].0;
			let n_sets = inst.specs[g].1;
			for e in 0..n_vars + n_sets + 1 {
				let mut other = inst.claims.clone();
				let claim = &mut other[g][i];
				if e < n_vars {
					claim.point[e] += F::ONE;
				} else if e < n_vars + n_sets {
					claim.weights[e - n_vars] += F::ONE;
				} else {
					claim.value += F::ONE;
				}
				let drawn = challenges(&inst, &other, &mut keep, &mut keep_finals);
				assert_ne!(drawn[0], honest[0], "alpha moves with element {e} of claim {i} of group {g}");
				moved += 1;
			}
		}
	}
	assert_eq!(moved, n_elements);
	// Another schedule or another claim count is another label, so another alpha, on the same
	// absorbed claims (C-4, C-7).
	let base = pbatch::label(&schedule, &[2, 2, 2, 2]);
	assert_ne!(base, pbatch::label(&schedule, &[2, 2, 2, 3]));
	let mut shapes = schedule.shapes.clone();
	shapes[1].n_vars += 1;
	assert_ne!(base, pbatch::label(&Schedule::of(&shapes), &[2, 2, 2, 2]));
	shapes[1].n_vars -= 1;
	shapes[3].n_sets = 1;
	assert_ne!(base, pbatch::label(&Schedule::of(&shapes), &[2, 2, 2, 2]));
}

/// A channel that answers with scripted challenges and checks what it is asked to.
struct Forced {
	script: std::collections::VecDeque<F>,
}

impl IPVerifierChannel<F> for Forced {
	type Elem = F;

	fn recv_one(&mut self) -> Result<F, binius_ip::channel::Error> {
		unreachable!("the batching step receives nothing")
	}

	fn sample(&mut self) -> F {
		self.script.pop_front().expect("a scripted challenge")
	}

	fn observe_one(&mut self, val: F) -> F {
		val
	}

	fn assert_zero(&mut self, val: F) -> Result<(), binius_ip::channel::Error> {
		if val == F::ZERO { Ok(()) } else { Err(binius_ip::channel::Error::InvalidAssert) }
	}
}

/// PB-T4: each group's reduced claim is the claim the sequential reduction (`batch::reduce`,
/// the step this one replaced) gives when it is run alone with the same `alpha`, the group's
/// suffix of the shared challenges and the same `mu` forced.
#[test]
fn pbt4_differential_against_the_sequential_reduction() {
	for (n_groups, k) in [(2, 1), (4, 3), (7, 5)] {
		let inst = Instance::new(500 + n_groups as u64, &specs(n_groups, k));
		let schedule = inst.schedule();
		let (result, drawn) = native(&inst, &inst.claims, Rules::default(), &mut keep, &mut keep_finals);
		let out = result.unwrap();
		let (alpha, mu) = (drawn[0], drawn[drawn.len() - 1]);
		for g in 0..n_groups {
			let (n_vars, n_sets, _) = inst.specs[g];
			let mut script = vec![alpha];
			script.extend_from_slice(&drawn[1 + schedule.n_max - n_vars..1 + schedule.n_max]);
			if n_sets > 1 {
				script.push(mu);
			}
			let mut forced = Forced { script: script.into() };
			let prover = RefCell::new(Some(batch::Prover::new(&inst.families[g], &inst.claims[g], alpha)));
			let sequential = batch::reduce(
				&mut forced,
				n_vars,
				n_sets,
				&inst.claims[g],
				|last| prover.borrow_mut().as_mut().unwrap().message(last.copied()),
				|last| prover.borrow_mut().take().unwrap().finish(*last),
			)
			.unwrap();
			assert!(forced.script.is_empty());
			assert_eq!((&sequential.point, &sequential.weights, sequential.value), (&out[g].point, &out[g].weights, out[g].value), "group {g} of {n_groups}");
		}
	}
}

/// RT-1: the forging variant (late joining with fixed coefficients, finding PB-3) is refused
/// by the built verifier, natively and in circuit. A short group `h` has one false claim
/// (claim `i`, error `e`); every other claim is true; in the global round before `h` starts
/// the prover adds to a longer group's `c0` the constant the excluded protocol would need,
/// `w * e`, for each weighting the built protocol could be read as using (`w = 1` and
/// `w = alpha^i`), and is honest elsewhere. Run for each short group and each longer group.
#[test]
fn rt1_the_forging_variant_is_refused() {
	let inst = Instance::new(600, &specs(5, 3));
	let schedule = inst.schedule();
	let circuit = Circuit::build(&inst, Rules::default());
	let error = random(&mut StdRng::seed_from_u64(2));
	let mut pairs = 0;
	for h in 0..5 {
		for g in 0..5 {
			// `g` is longer than `h`: it is active in the round before `h` starts.
			if inst.specs[g].0 <= inst.specs[h].0 {
				continue;
			}
			pairs += 1;
			for i in [0, 2] {
				let wrong = falsify(&inst.claims, &[(h, i)], error);
				for weighting in 0..2 {
					let before = schedule.start(h) - 1;
					let round = before - schedule.start(g);
					let mut shift = |ask: &Ask<'_, F>, mut honest: [F; 2], drawn: &[F]| {
						if ask.group == g && ask.round == round {
							let w = if weighting == 0 { F::ONE } else { powers(&drawn[0], i + 1)[i] };
							honest[0] += w * error;
						}
						honest
					};
					assert!(native(&inst, &wrong, Rules::default(), &mut shift, &mut keep_finals).0.is_err(), "short group {h}, longer group {g}, claim {i}, weighting {weighting}: refused natively");
					assert!(circuit.replay(&inst, &wrong, Rules::default(), &mut shift, &mut keep_finals).is_none(), "short group {h}, longer group {g}: the circuit is unsatisfied");
				}
			}
		}
	}
	assert_eq!(pairs, 9, "every pair of a short group and a longer one among lengths 9, 4, 7, 4, 2");
}

/// RT-2 (order mutation, C-3): with the rule switched so that `r_j` is drawn before the last
/// group's coefficients are absorbed, a prover that fits that group's polynomial to `r_j`
/// forges (a false claim is accepted and every outgoing claim is true); with the built rules
/// the same prover is refused. Natively and in circuit.
#[test]
fn rt2_a_challenge_drawn_before_a_groups_coefficients_is_forged_the_built_order_is_not() {
	let inst = Instance::new(700, &specs(4, 2));
	let last = 3;
	let i = 1;
	let error = random(&mut StdRng::seed_from_u64(3));
	let wrong = falsify(&inst.claims, &[(last, i)], error);
	// In the last group's first round, with this round's challenge r known before sending:
	// c0 = c0* + r * alpha^i * e makes the folded claim the true partial sum (c2 is the true
	// one). Without the challenge the prover can only guess it (it guesses 1).
	let mut fit = |ask: &Ask<'_, F>, mut honest: [F; 2], drawn: &[F]| {
		if ask.group == last && ask.round == 0 {
			let r = ask.current.copied().unwrap_or(F::ONE);
			honest[0] += r * powers(&drawn[0], i + 1)[i] * error;
		}
		honest
	};
	let mutated = Rules { draw_before_last_group: true, ..Rules::default() };
	let (result, _) = native(&inst, &wrong, mutated, &mut fit, &mut keep_finals);
	assert!(accepted_true(&inst, &result), "under the mutated order the false claim is reduced to true claims: forged");
	let (result, _) = native(&inst, &wrong, Rules::default(), &mut fit, &mut keep_finals);
	assert!(result.is_err(), "under the built order the same prover is refused");
	assert!(Circuit::build(&inst, mutated).replay(&inst, &wrong, mutated, &mut fit, &mut keep_finals).is_some(), "the mutated circuit is satisfied by the forgery");
	assert!(Circuit::build(&inst, Rules::default()).replay(&inst, &wrong, Rules::default(), &mut fit, &mut keep_finals).is_none(), "the built circuit is not");
}

/// RT-2, first half of C-2 (code referee MINOR-2): with `alpha` drawn before the last bound
/// element (the value of the last group's last claim) is absorbed, a prover that knows
/// `alpha` cancels an error `e` in that group's first claim by adding `e / alpha^(k-1)` to its
/// last claim: the running claim is the honest one, every round and final check passes and
/// every exported claim is true, with two incoming claims false. Under the built order the
/// same prover is refused (its `alpha` moves with the element it fitted).
#[test]
fn rt2_alpha_drawn_before_the_last_bound_element_is_forged_the_built_order_is_not() {
	let inst = Instance::new(720, &specs(4, 2));
	let last = 3;
	let k = inst.claims[last].len();
	assert!(k >= 2);
	let error = random(&mut StdRng::seed_from_u64(6));
	let mutated = Rules { alpha_before_last_bind: true, ..Rules::default() };
	let first = falsify(&inst.claims, &[(last, 0)], error);
	// alpha under the mutated order does not depend on the held element: a dry run gives it.
	let (_, drawn) = native(&inst, &first, mutated, &mut keep, &mut keep_finals);
	let alpha = drawn[0];
	let inverse = binius_field::arithmetic_traits::InvertOrZero::invert_or_zero(powers(&alpha, k)[k - 1]);
	let mut wrong = first.clone();
	wrong[last][k - 1].value += error * inverse;
	let (result, again) = native(&inst, &wrong, mutated, &mut keep, &mut keep_finals);
	assert_eq!(again[0], alpha, "the held element does not move alpha");
	assert!(accepted_true(&inst, &result), "under the mutated order two false claims are reduced to true claims: forged");
	let (result, _) = native(&inst, &wrong, Rules::default(), &mut keep, &mut keep_finals);
	assert!(result.is_err(), "under the built order the same prover is refused");
	assert!(Circuit::build(&inst, mutated).replay(&inst, &wrong, mutated, &mut keep, &mut keep_finals).is_some(), "the mutated circuit is satisfied by the forgery");
	assert!(Circuit::build(&inst, Rules::default()).replay(&inst, &wrong, Rules::default(), &mut keep, &mut keep_finals).is_none(), "the built circuit is not");
}

/// RT-2, second half (C-2): with `mu` drawn before the last group's `s_o` are absorbed, a
/// prover that fits its `s_o` to `mu` passes the final check with a false incoming claim and
/// exports a true claim; with the built order the same prover's exported claim is false (the
/// final check alone can always be met by a prover that names its own `s_o`: what binds them
/// is `mu`, drawn after them).
#[test]
fn rt2_mu_drawn_before_a_groups_values_is_forged_the_built_order_is_not() {
	let inst = Instance::new(710, &specs(4, 2));
	let schedule = inst.schedule();
	let last = 3;
	assert_eq!(inst.specs[last].1, 3, "the last group has three sets");
	let i = 0;
	let error = random(&mut StdRng::seed_from_u64(4));
	let wrong = falsify(&inst.claims, &[(last, i)], error);
	let n = inst.specs[last].0;
	// The prover is honest in every round, so the group's running claim is off by
	// D = alpha^i e r_1 .. r_n (its own rounds). It then names s' = s + d with
	// E . d = D (the final check passes) and, knowing mu, (1, mu, mu^2) . d = 0 (the exported
	// value is the true one): d = (mu d1, d1, 0), d1 = D / (E_0 mu + E_1).
	let mut fit = |g: usize, mut values: Vec<F>, drawn: &[F], mu: Option<&F>| {
		if g == last {
			let alpha = drawn[0];
			let point = &drawn[1 + schedule.n_max - n..1 + schedule.n_max];
			let off = powers(&alpha, i + 1)[i] * error * point.iter().copied().product::<F>();
			let e = (0..2)
				.map(|o| {
					wrong[last]
						.iter()
						.zip(powers(&alpha, wrong[last].len()))
						.map(|(claim, a)| a * claim.weights[o] * claim.point.iter().zip(point).map(|(&z, &r)| F::ONE + z + r).product::<F>())
						.sum::<F>()
				})
				.collect::<Vec<F>>();
			let mu = mu.copied().unwrap_or(F::ONE);
			let d1 = off * binius_field::arithmetic_traits::InvertOrZero::invert_or_zero(e[0] * mu + e[1]);
			values[0] += mu * d1;
			values[1] += d1;
		}
		values
	};
	let mutated = Rules { mu_before_last_finals: true, ..Rules::default() };
	let (result, _) = native(&inst, &wrong, mutated, &mut keep, &mut fit);
	assert!(accepted_true(&inst, &result), "under the mutated order: accepted, every outgoing claim true, an incoming claim false");
	let (result, _) = native(&inst, &wrong, Rules::default(), &mut keep, &mut fit);
	let out = result.expect("the final check alone is met");
	assert!(!out[last].holds(&inst.families[last]), "under the built order the exported claim of that group is false");
	assert!((0..last).all(|g| out[g].holds(&inst.families[g])));
}

/// RT-3 (regression guard for the referee's F-1): the same error added to claim `i` of two
/// groups is refused, natively and in circuit; so are two groups of the same shape with the
/// same error (the case in which a combined form with equal powers would cancel).
#[test]
fn rt3_the_same_error_in_two_groups_is_refused() {
	let inst = Instance::new(800, &[(6, 1, 3), (6, 1, 3), (4, 3, 3), (6, 3, 3)]);
	let circuit = Circuit::build(&inst, Rules::default());
	let error = random(&mut StdRng::seed_from_u64(5));
	for (a, b) in [(0, 1), (0, 2), (2, 3), (1, 3)] {
		for i in 0..3 {
			let wrong = falsify(&inst.claims, &[(a, i), (b, i)], error);
			assert!(native(&inst, &wrong, Rules::default(), &mut keep, &mut keep_finals).0.is_err(), "groups {a} and {b}, claim {i}");
			assert!(circuit.replay(&inst, &wrong, Rules::default(), &mut keep, &mut keep_finals).is_none(), "groups {a} and {b}, claim {i}: unsatisfied");
		}
	}
}

/// RT-4: a shape in which every group has one set draws no `mu` and has `n_max + 1` verifier
/// messages; a group of one claim reduces correctly under the shared `alpha`.
#[test]
fn rt4_shapes_without_mu_and_groups_of_one_claim() {
	let inst = Instance::new(900, &[(7, 1, 1), (3, 1, 4), (5, 1, 1)]);
	let schedule = inst.schedule();
	assert!(!schedule.mu);
	let (result, drawn) = native(&inst, &inst.claims, Rules::default(), &mut keep, &mut keep_finals);
	let out = result.unwrap();
	assert_eq!(drawn.len(), schedule.n_max + 1, "alpha and one challenge a round, no mu");
	assert_eq!(schedule.verifier_messages(), 8);
	for (g, claim) in out.iter().enumerate() {
		assert!(claim.holds(&inst.families[g]));
		assert_eq!(claim.weights, vec![F::ONE], "a group of one set exports its claim with no mu (C-6)");
	}
	// A group of one claim: its coefficient is alpha^0 = 1, and a false value is refused.
	let wrong = falsify(&inst.claims, &[(0, 0)], F::ONE);
	assert!(native(&inst, &wrong, Rules::default(), &mut keep, &mut keep_finals).0.is_err());
	let circuit = Circuit::build(&inst, Rules::default());
	assert!(circuit.replay(&inst, &inst.claims, Rules::default(), &mut keep, &mut keep_finals).is_some());
	assert!(circuit.replay(&inst, &wrong, Rules::default(), &mut keep, &mut keep_finals).is_none());
	// With mu: one group of three sets among them adds exactly one message.
	let with_mu = Instance::new(901, &[(7, 1, 1), (3, 3, 4), (5, 1, 1)]);
	let (result, drawn) = native(&with_mu, &with_mu.claims, Rules::default(), &mut keep, &mut keep_finals);
	assert!(result.is_ok() && drawn.len() == 7 + 2);
}

/// RT-5 (alignment, U-1): a false claim in the shortest group, and one in the longest, with
/// the prover cheating only in rounds where the other is not yet active, is refused. With
/// end alignment the longest group is active from round 1 and the shortest starts last, so
/// those rounds are the rounds before the shortest group starts: in each of them the prover
/// shifts the longest group's `c0` by the constant that would hide the error (both
/// weightings), and, for a false claim in the longest group, also by the fit to a guessed
/// challenge. Every attempt is refused, natively and in circuit.
#[test]
fn rt5_cheating_before_the_shortest_group_starts_is_refused() {
	let inst = Instance::new(1000, &specs(5, 2));
	let schedule = inst.schedule();
	let (shortest, longest) = inst.shortest_longest();
	assert_eq!((inst.specs[shortest].0, inst.specs[longest].0), (2, 9));
	let circuit = Circuit::build(&inst, Rules::default());
	let error = random(&mut StdRng::seed_from_u64(6));
	for false_group in [shortest, longest] {
		let wrong = falsify(&inst.claims, &[(false_group, 1)], error);
		for j in 1..schedule.start(shortest) {
			for mode in 0..3 {
				let mut cheat = |ask: &Ask<'_, F>, mut honest: [F; 2], drawn: &[F]| {
					if ask.group == longest && ask.round == j - 1 {
						honest[0] += match mode {
							0 => error,
							1 => drawn[0] * error,
							// The fit of RT-2 to a guessed challenge (the prover does not have r_j).
							_ => (F::ONE + drawn[0]) * drawn[0] * error,
						};
					}
					honest
				};
				assert!(native(&inst, &wrong, Rules::default(), &mut cheat, &mut keep_finals).0.is_err(), "false claim in group {false_group}, cheating in round {j}, mode {mode}");
				if j == 1 || j + 1 == schedule.start(shortest) {
					assert!(circuit.replay(&inst, &wrong, Rules::default(), &mut cheat, &mut keep_finals).is_none(), "false claim in group {false_group}, round {j}: unsatisfied");
				}
			}
		}
	}
}

fn leaf_layout() -> yugen_proof_b2::node::LeafLayout {
	yugen_proof_b2::node::LeafLayout { n_inner_vars: 9, n_r_x: 3, n_point: [2, 3, 4] }
}

/// PB-T7 at a small shape, and PB-T5 / C-7 at the level of the circuit: a node main built
/// with the parallel step is another circuit than the one built with the sequential step
/// (another constraint system, so another key digest and another statement identifier), and
/// it has fewer rows. The counts of the real shapes are in `docs/parameters.md` section 17.
#[test]
fn pbt5_pbt7_the_parallel_node_is_another_circuit_with_fewer_rows() {
	use yugen_proof_b2::{node::{NodeMain, SlotKind, Statement}, prove::StatementId};
	let kind = SlotKind::Leaf(leaf_layout());
	let parallel = NodeMain::build(Statement::SubBundle, 0, 2, kind.clone());
	let sequential = NodeMain::build_sequential(Statement::SubBundle, 0, 2, kind, None);
	let (p, s) = (parallel.recorded.circuit.constraint_system(), sequential.recorded.circuit.constraint_system());
	let rate = yugen_proof_b2::params::Row::build_rates().0;
	assert_ne!(StatementId::new("bundle/node/mode0", p, rate, false).bytes(), StatementId::new("bundle/node/mode0", s, rate, false).bytes());
	println!("PBT7 small level-0 main (2 slots; groups of 9, 5, 6, 7 variables): AND rows parallel {} sequential {}", p.and_constraints.len(), s.and_constraints.len());
	assert!(p.and_constraints.len() < s.and_constraints.len());
}

/// C-8: the batching step is in node main only. No source file of this crate but `node.rs`
/// calls `pbatch`, and no leaf (wallet) module names `node` or `pbatch`.
#[test]
fn c8_the_step_is_in_node_main_only() {
	let src = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
	let mut callers = Vec::new();
	let mut files = Vec::new();
	let mut dirs = vec![src.clone()];
	while let Some(dir) = dirs.pop() {
		for entry in std::fs::read_dir(&dir).unwrap() {
			let path = entry.unwrap().path();
			if path.is_dir() { dirs.push(path) } else if path.is_file() { files.push(path) }
		}
	}
	files.sort();
	for path in files {
		let name = path.strip_prefix(&src).unwrap().to_string_lossy().replace('\\', "/");
		let text = std::fs::read_to_string(&path).unwrap();
		if name != "pbatch.rs" && name != "lib.rs" && text.contains("pbatch::") {
			callers.push(name.clone());
		}
		if ["statement.rs", "statement1.rs", "witness.rs", "witness1.rs", "prove.rs", "native.rs", "native1.rs", "falcon.rs"].contains(&name.as_str()) {
			assert!(!text.contains("pbatch") && !text.contains("crate::node") && !text.contains("crate::batch"), "{name} is a leaf module and names no batching");
		}
	}
	assert_eq!(callers, ["node.rs"]);
}
