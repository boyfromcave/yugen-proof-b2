//! A slot circuit stamped K times under a main circuit (`src/stamp.rs`): the stamped system is
//! satisfied exactly when its parts are, the pinned prover and verifier run on it, and the
//! three wiring evaluators agree.

use binius_core::{constraint_system::ValueVec, word::Word};
use binius_field::{Field, arch::OptimalPackedChallenge};
use binius_frontend::{Circuit, CircuitBuilder, Wire};
use binius_hash::StdHashSuite;
use binius_prover::Prover;
use binius_transcript::{ProverTranscript, VerifierTranscript};
use binius_verifier::{
	config::{B128, StdChallenger},
	protocols::shift::WiringInfo,
};
use binius_core::constraint_system::InoutSegment;
use binius_field::util::FieldFn;
use rand::{SeedableRng, rngs::StdRng};
use yugen_proof_b2::{
	stamp::{Layout, Link, StampedWiring},
	wiring::{FastWiring, verify_with},
};

/// The slot: inout `a, b, c` with `c = mix(a, b)`, using every operation but IMUL.
fn slot() -> (Circuit, [Wire; 3]) {
	let b = CircuitBuilder::new();
	let (x, y, z) = (b.add_inout(), b.add_inout(), b.add_inout());
	let hidden = b.add_witness();
	let mut acc = b.band(x, b.rotr(y, 7));
	for i in 0..9 {
		let (sum, _) = b.iadd_cin_cout(acc, b.shl(y, i), b.add_constant_64(0));
		acc = b.select(b.shl(sum, 63 - i), b.bxor(sum, x), b.band(sum, hidden));
		acc = b.bxor(acc, b.add_constant_64(0x9e37_79b9 + u64::from(i)));
	}
	b.assert_eq("c", z, b.bxor(acc, b.rotr(b.band(acc, hidden), 3)));
	(b.build(), [x, y, hidden])
}

fn mix(x: u64, y: u64, hidden: u64) -> u64 {
	let mut acc = x & y.rotate_right(7);
	for i in 0..9u32 {
		let sum = acc.wrapping_add(y << i);
		acc = if (sum << (63 - i)) >> 63 == 1 { sum ^ x } else { sum & hidden };
		acc ^= 0x9e37_79b9 + u64::from(i);
	}
	acc ^ (acc & hidden).rotate_right(3)
}

struct Main {
	circuit: Circuit,
	out: Wire,
	/// Per slot: the wires linked to the slot's `a, b, c`.
	slots: Vec<[Wire; 3]>,
}

/// Main: one public word, the xor over the slots of `c_k & (a_k + 1)`.
fn main_circuit(k: usize) -> Main {
	let b = CircuitBuilder::new();
	let out = b.add_inout();
	let slots = (0..k).map(|_| [b.add_witness(), b.add_witness(), b.add_witness()]).collect::<Vec<_>>();
	let mut acc = b.add_constant_64(0x9e37_79b9);
	for [x, _, z] in &slots {
		let (x1, _) = b.iadd_cin_cout(*x, b.add_constant_64(1), b.add_constant_64(0));
		acc = b.bxor(acc, b.band(*z, x1));
	}
	b.assert_eq("out", out, acc);
	Main { circuit: b.build(), out, slots }
}

struct Built {
	main: Main,
	slot: Circuit,
	slot_wires: [Wire; 3],
	layout: Layout,
	whole: binius_core::constraint_system::ConstraintSystem,
}

fn build(k: usize) -> Built {
	let (slot, slot_wires) = slot();
	let main = main_circuit(k);
	let links = main
		.slots
		.iter()
		.enumerate()
		.flat_map(|(s, wires)| {
			let circuit = &main.circuit;
			wires.iter().enumerate().map(move |(j, &wire)| Link {
				main_private: circuit.witness_index(wire).index(),
				slot: s,
				slot_inout: j as u32,
			})
		})
		.collect::<Vec<_>>();
	let layout = Layout::new(main.circuit.constraint_system(), slot.constraint_system(), k, &links);
	let whole = layout.system(main.circuit.constraint_system(), slot.constraint_system(), true);
	whole.validate().unwrap();
	Built { main, slot, slot_wires, layout, whole }
}

/// The slots' and main's value vectors for inputs `(a, b, hidden)` per slot; `bend` is xored
/// into slot 1's `c` as main sees it.
fn values(built: &Built, inputs: &[(u64, u64, u64)], bend: u64) -> ValueVec {
	let mut main = built.main.circuit.new_witness_filler();
	let mut out = 0x9e37_79b9u64;
	let mut slots = Vec::new();
	for (s, &(x, y, hidden)) in inputs.iter().enumerate() {
		let z = mix(x, y, hidden);
		let mut filler = built.slot.new_witness_filler();
		let [wx, wy, wh] = built.slot_wires;
		filler[wx] = Word::from_u64(x);
		filler[wy] = Word::from_u64(y);
		filler[wh] = Word::from_u64(hidden);
		filler[built.slot.inout()[2]] = Word::from_u64(z);
		built.slot.populate_wire_witness(&mut filler).unwrap();
		slots.push(filler.into_value_vec());
		let seen = if s == 1 { z ^ bend } else { z };
		main[built.main.slots[s][0]] = Word::from_u64(x);
		main[built.main.slots[s][1]] = Word::from_u64(y);
		main[built.main.slots[s][2]] = Word::from_u64(seen);
		out ^= seen & x.wrapping_add(1);
	}
	main[built.main.out] = Word::from_u64(out);
	built.main.circuit.populate_wire_witness(&mut main).unwrap();
	let main = main.into_value_vec();
	built.layout.values(&built.whole, &main, &slots.iter().map(|v| (v.inout(), v.non_public())).collect::<Vec<_>>())
}

fn inputs(k: usize) -> Vec<(u64, u64, u64)> {
	(0..k as u64).map(|i| (0x0123_4567_89ab_cdef ^ (i << 17), 0xfedc_ba98_7654_3210 + i, 0x5555_aaaa_0f0f_f0f0 ^ i)).collect()
}

#[test]
fn a_stamped_system_holds_exactly_when_its_parts_do() {
	for k in [1, 2, 3, 4, 5] {
		let built = build(k);
		let good = values(&built, &inputs(k), 0);
		built.whole.verify(&good).unwrap();
		if k >= 2 {
			// Main and every slot hold on their own values, but main read another `c` for slot 1
			// than the slot proved: the linked word has one value, so the whole does not hold.
			let bent = values(&built, &inputs(k), 0x10);
			assert!(built.whole.verify(&bent).is_err(), "k = {k}: a link is one word");
		}
		// A changed private word of one block.
		let mut private = good.non_public().to_vec();
		let at = ((k - 1) << built.layout.log_block) + 5;
		private[at] = Word(private[at].0 ^ 1);
		let bad = built.whole.value_vec_from_data(good.inout(), &private);
		assert!(built.whole.verify(&bad).is_err(), "k = {k}: a slot's constraints hold in every block");
	}
}

#[test]
fn the_three_wiring_evaluators_agree() {
	let mut rng = StdRng::seed_from_u64(7);
	for k in [1, 2, 3, 4, 7] {
		let built = build(k);
		let info = WiringInfo::new(&built.whole, InoutSegment::Public);
		let fast = FastWiring::new(&built.whole);
		let stamped = StampedWiring::new(&built.layout, built.main.circuit.constraint_system(), built.slot.constraint_system());
		assert!(stamped.n_terms() < fast.n_terms() || k == 1);
		let n = 1 + info.hidden_segment().log_len();
		for _ in 0..8 {
			let vals = (0..n).map(|_| <B128 as binius_field::Random>::random(&mut rng)).collect::<Vec<_>>();
			let expected: B128 = info.call_native(&vals);
			assert_eq!(fast.call(&vals), expected, "k = {k}: grouped evaluator");
			assert_eq!(stamped.call(&vals), expected, "k = {k}: one slot and main");
		}
		// On the hypercube too (a term's own address).
		let vals = (0..n).map(|i| if i % 3 == 0 { B128::ONE } else { B128::ZERO }).collect::<Vec<_>>();
		assert_eq!(stamped.call(&vals), info.call_native(&vals));
	}
}

/// Task C-4: the batching family of a stamped system holds one slot's terms once and is the
/// polynomial the pinned verifier evaluates; claims on it reduce to a claim that holds on the
/// expanded family and under the pinned evaluator, and a false claim is refused.
#[test]
fn the_stamped_batching_family_is_the_wiring_of_the_whole() {
	use yugen_proof_b2::batch::{Claim, Family, reduce_native};
	let mut rng = StdRng::seed_from_u64(23);
	for k in [1, 2, 3, 4, 7, 16] {
		let built = build(k);
		let info = WiringInfo::new(&built.whole, InoutSegment::Public);
		let expanded = Family::of_wiring(&info);
		let family = built.layout.family(built.main.circuit.constraint_system(), built.slot.constraint_system());
		assert_eq!(family.n_vars, expanded.n_vars);
		assert!(family.n_terms() < expanded.n_terms() || k == 1, "k = {k}: one slot's terms");
		let random = |rng: &mut StdRng| (0..family.n_vars).map(|_| <B128 as binius_field::Random>::random(&mut *rng)).collect::<Vec<_>>();
		let mut points = (0..4).map(|_| random(&mut rng)).collect::<Vec<_>>();
		// Hypercube points too: copy bits that are 0 or 1.
		points.push((0..family.n_vars).map(|i| if i % 3 == 0 { B128::ONE } else { B128::ZERO }).collect());
		points.push(vec![B128::ONE; family.n_vars]);
		for point in &points {
			let value: B128 = info.call_native(point);
			assert_eq!(family.evaluate(point), vec![value], "k = {k}");
		}
		for n_claims in [1, 3] {
			let claims = (0..n_claims)
				.map(|_| {
					let point = random(&mut rng);
					let value = family.evaluate(&point)[0];
					Claim { point, weights: vec![B128::ONE], value }
				})
				.collect::<Vec<_>>();
			let mut channel = VerifierTranscript::new(StdChallenger::default(), Vec::new());
			let reduced = reduce_native(&mut channel, &family, &claims).unwrap();
			assert!(reduced.holds(&expanded), "k = {k}: the reduced claim holds on the expanded family");
			assert_eq!(reduced.value, FieldFn::<B128>::call_native(&info, &reduced.point));
			// The same transcript with the expanded family's prover gives the same claim.
			let mut channel = VerifierTranscript::new(StdChallenger::default(), Vec::new());
			let other = reduce_native(&mut channel, &expanded, &claims).unwrap();
			assert_eq!((other.point, other.value), (reduced.point.clone(), reduced.value));
			let mut wrong = claims.clone();
			wrong[n_claims - 1].value += B128::ONE;
			let mut channel = VerifierTranscript::new(StdChallenger::default(), Vec::new());
			assert!(reduce_native(&mut channel, &family, &wrong).is_err(), "k = {k}: a false claim");
		}
	}
}

#[test]
fn the_pinned_prover_and_verifier_run_on_a_stamped_system() {
	let k = 3;
	let built = build(k);
	let witness = values(&built, &inputs(k), 0);
	let verifier = yugen_proof_b2::params::Row::of_build(yugen_proof_b2::params::Row::build_rates().0).verifier(built.whole.clone());
	let prover = Prover::<OptimalPackedChallenge, StdHashSuite>::setup(verifier.clone()).unwrap();
	let mut transcript = ProverTranscript::new(StdChallenger::default());
	prover.prove(&witness, &mut transcript).unwrap();
	let proof = transcript.finalize();

	let mut transcript = VerifierTranscript::new(StdChallenger::default(), proof.clone());
	verifier.verify(witness.inout(), &mut transcript).unwrap();
	transcript.finalize().unwrap();

	// The same verification with the claim settled from one slot and main.
	let stamped = StampedWiring::new(&built.layout, built.main.circuit.constraint_system(), built.slot.constraint_system());
	let mut transcript = VerifierTranscript::new(StdChallenger::default(), proof.clone());
	verify_with(&verifier, witness.inout(), &mut transcript, |vals| stamped.call(vals)).unwrap();
	transcript.finalize().unwrap();

	// Refused: another public word; an evaluator of another system (K = 2).
	let mut bad = witness.inout().to_vec();
	bad[0] = Word(bad[0].0 ^ 1);
	let mut transcript = VerifierTranscript::new(StdChallenger::default(), proof.clone());
	assert!(verify_with(&verifier, &bad, &mut transcript, |vals| stamped.call(vals)).is_err());
	let other = build(k + 1);
	let other_wiring = FastWiring::new(&other.whole);
	let mut transcript = VerifierTranscript::new(StdChallenger::default(), proof);
	let refused = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
		verify_with(&verifier, witness.inout(), &mut transcript, |vals| other_wiring.call(vals)).is_err()
	}));
	assert!(refused.unwrap_or(true), "another system's wiring does not settle the claim");
}

/// Parameters section 13 (task C-4): the phased shape of a stamped system is the wiring of the
/// whole, and the phased prover sends the messages of the chunked prover on the same family: the
/// same reduced claim from the same transcript, for 1, 2, 3 and 4 claims, at capacities 1, 2, 3,
/// 4 and 7; the reduced claim holds under the pinned evaluator; a false claim is refused.
#[test]
fn the_phased_prover_sends_the_messages_of_the_chunked_prover() {
	use yugen_proof_b2::batch::{Claim, Family, reduce_native};
	let mut rng = StdRng::seed_from_u64(41);
	for k in [1, 2, 3, 4, 7] {
		let built = build(k);
		let info = WiringInfo::new(&built.whole, InoutSegment::Public);
		let chunked = built.layout.family(built.main.circuit.constraint_system(), built.slot.constraint_system());
		let shape = built.layout.shape(built.main.circuit.constraint_system(), built.slot.constraint_system());
		assert_eq!(shape.n_vars(), chunked.n_vars);
		assert_eq!(shape.n_terms(), chunked.n_terms(), "k = {k}: one slot's terms and main's");
		let phased = Family::of_shape(shape);
		// A system that is not stamped: the whole as two parts.
		let plain = Family::of_shape(yugen_proof_b2::phased::Shape::of_system(&built.whole));
		assert_eq!(plain.n_vars, chunked.n_vars);
		let random = |rng: &mut StdRng| (0..chunked.n_vars).map(|_| <B128 as binius_field::Random>::random(&mut *rng)).collect::<Vec<_>>();
		let mut points = (0..4).map(|_| random(&mut rng)).collect::<Vec<_>>();
		points.push((0..chunked.n_vars).map(|i| if i % 3 == 0 { B128::ONE } else { B128::ZERO }).collect());
		points.push(vec![B128::ONE; chunked.n_vars]);
		points.push(vec![B128::ZERO; chunked.n_vars]);
		for point in &points {
			let value: B128 = info.call_native(point);
			assert_eq!(phased.evaluate(point), vec![value], "k = {k}: the shape's evaluation");
			assert_eq!(plain.evaluate(point), vec![value], "k = {k}: the plain shape's evaluation");
		}
		for n_claims in [1, 2, 3, 4] {
			let mut claims = (0..n_claims)
				.map(|_| {
					let point = random(&mut rng);
					let value = info.call_native(&point);
					Claim { point, weights: vec![B128::ONE], value }
				})
				.collect::<Vec<_>>();
			// One claim at a point of the hypercube (block bits that are 0 or 1).
			if n_claims == 3 {
				let point = (0..chunked.n_vars).map(|i| if i % 2 == 0 { B128::ONE } else { B128::ZERO }).collect::<Vec<_>>();
				let value = info.call_native(&point);
				claims[1] = Claim { point, weights: vec![B128::ONE], value };
			}
			let run = |family: &Family, claims: &[Claim<B128>]| {
				let mut channel = VerifierTranscript::new(StdChallenger::default(), Vec::new());
				reduce_native(&mut channel, family, claims)
			};
			let expected = run(&chunked, &claims).unwrap();
			for (name, family) in [("phased", &phased), ("plain", &plain)] {
				let reduced = run(family, &claims).unwrap();
				assert_eq!((&reduced.point, reduced.value), (&expected.point, expected.value), "k = {k}, {n_claims} claims: {name}");
				assert_eq!(reduced.value, FieldFn::<B128>::call_native(&info, &reduced.point));
				let mut wrong = claims.clone();
				wrong[n_claims - 1].value += B128::ONE;
				assert!(run(family, &wrong).is_err(), "k = {k}: a false claim ({name})");
			}
		}
	}
}

/// VENDOR.md change 40: with the keys of one slot standing for every copy
/// (`Layout::stamped_keys`), the prover writes the proof it writes with the keys of the whole
/// system, byte for byte, at capacities 1, 2, 3, 4 and 7; the proof verifies.
#[test]
fn the_keys_of_one_slot_prove_the_whole() {
	use binius_core::constraint_system::InoutSegment;
	use binius_prover::KeyCollection;
	for k in [1, 2, 3, 4, 7] {
		let built = build(k);
		let witness = values(&built, &inputs(k), 0);
		let row = yugen_proof_b2::params::Row::of_build(yugen_proof_b2::params::Row::build_rates().0);
		let verifier = row.verifier(built.whole.clone());
		let plain = {
			let prover = Prover::<OptimalPackedChallenge, StdHashSuite>::setup(row.verifier(built.whole.clone())).unwrap();
			let mut transcript = ProverTranscript::new(StdChallenger::default());
			prover.prove(&witness, &mut transcript).unwrap();
			transcript.finalize()
		};
		let (main, slot) = (built.main.circuit.constraint_system(), built.slot.constraint_system());
		let slot_keys = KeyCollection::build(&built.layout.slot_only(main, slot), InoutSegment::Public);
		// The slot's keys do not depend on the capacity.
		let stamped = {
			let prover = Prover::<OptimalPackedChallenge, StdHashSuite>::setup_without_keys(row.verifier(built.whole.clone())).unwrap();
			let mut transcript = ProverTranscript::new(StdChallenger::default());
			prover.prove_once_with(&witness, &mut transcript, |_, _| built.layout.stamped_keys(slot_keys, main, slot)).unwrap();
			transcript.finalize()
		};
		assert_eq!(stamped, plain, "k = {k}: the same proof");
		let mut transcript = VerifierTranscript::new(StdChallenger::default(), stamped);
		verifier.verify(witness.inout(), &mut transcript).unwrap();
		transcript.finalize().unwrap();
	}
}
