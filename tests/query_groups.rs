//! Query groups (parameters section 14): a slot that is itself a stamped system, with words
//! every copy shares. A *group* circuit is stamped `q` times under a *residue* circuit
//! (`Layout::with_shared`); the result is the slot of a node, stamped `k` times under main with
//! the block's private words first. The nested system holds exactly when its parts hold on the
//! linked and the shared words, and its wiring polynomial, read from one group, one residue
//! and main (`Layout::pieces`, `shape_of`), is the wiring of the whole system.

use binius_core::{
	constraint_system::{ConstraintSystem, InoutSegment, ValueVec},
	word::Word,
};
use binius_field::{Field, util::FieldFn};
use binius_frontend::{Circuit, CircuitBuilder, Wire};
use binius_transcript::VerifierTranscript;
use binius_verifier::{
	config::{B128, StdChallenger},
	protocols::shift::WiringInfo,
};
use rand::{SeedableRng, rngs::StdRng};
use yugen_proof_b2::{
	phased::Shape,
	stamp::{Layout, Link, plain_pieces},
};

fn mix(x: u64, y: u64, hidden: u64) -> u64 {
	let mut acc = x & y.rotate_right(7);
	for i in 0..9u32 {
		let sum = acc.wrapping_add(y << i);
		acc = if (sum << (63 - i)) >> 63 == 1 { sum ^ x } else { sum & hidden };
		acc ^= 0x9e37_79b9 + u64::from(i);
	}
	acc ^ (acc & hidden).rotate_right(3)
}

/// The group: inout `[z | x, y]` (`z` its own word, `x` and `y` shared by every copy) with
/// `z = mix(x, y, hidden)`, `hidden` a private word of the copy.
fn group() -> (Circuit, Wire) {
	let b = CircuitBuilder::new();
	let (z, x, y) = (b.add_inout(), b.add_inout(), b.add_inout());
	let hidden = b.add_witness();
	let mut acc = b.band(x, b.rotr(y, 7));
	for i in 0..9 {
		let (sum, _) = b.iadd_cin_cout(acc, b.shl(y, i), b.add_constant_64(0));
		acc = b.select(b.shl(sum, 63 - i), b.bxor(sum, x), b.band(sum, hidden));
		acc = b.bxor(acc, b.add_constant_64(0x9e37_79b9 + u64::from(i)));
	}
	b.assert_eq("z", z, b.bxor(acc, b.rotr(b.band(acc, hidden), 3)));
	(b.build(), hidden)
}

/// The residue: inout `[out, seed]`; private `x = seed ^ c`, `y = x + seed`, and the `q`
/// linked words `z_j`; `out` is the xor over the groups of `z_j & (x + j)`.
struct Residue {
	circuit: Circuit,
	x: Wire,
	y: Wire,
	z: Vec<Wire>,
}

fn residue(q: usize) -> Residue {
	let b = CircuitBuilder::new();
	let (out, seed) = (b.add_inout(), b.add_inout());
	let (x, y) = (b.add_witness(), b.add_witness());
	b.assert_eq("x", x, b.bxor(seed, b.add_constant_64(0x0f0f_1234_5678_9abc)));
	let (sum, _) = b.iadd_cin_cout(x, seed, b.add_constant_64(0));
	b.assert_eq("y", y, sum);
	let z = (0..q).map(|_| b.add_witness()).collect::<Vec<_>>();
	let mut acc = b.add_constant_64(0x9e37_79b9);
	for (j, &z) in z.iter().enumerate() {
		let (xj, _) = b.iadd_cin_cout(x, b.add_constant_64(j as u64), b.add_constant_64(0));
		acc = b.bxor(acc, b.band(z, xj));
	}
	b.assert_eq("out", out, acc);
	Residue { circuit: b.build(), x, y, z }
}

/// Main: one public word, the xor over the slots of `out_k & (seed_k + 1)`.
struct Main {
	circuit: Circuit,
	out: Wire,
	slots: Vec<[Wire; 2]>,
}

fn main_circuit(k: usize) -> Main {
	let b = CircuitBuilder::new();
	let out = b.add_inout();
	let slots = (0..k).map(|_| [b.add_witness(), b.add_witness()]).collect::<Vec<_>>();
	let mut acc = b.add_constant_64(0x1234);
	for [slot_out, seed] in &slots {
		let (seed1, _) = b.iadd_cin_cout(*seed, b.add_constant_64(1), b.add_constant_64(0));
		acc = b.bxor(acc, b.band(*slot_out, seed1));
	}
	b.assert_eq("out", out, acc);
	Main { circuit: b.build(), out, slots }
}

struct Nested {
	group: Circuit,
	hidden: Wire,
	residue: Residue,
	inner: Layout,
	slot: ConstraintSystem,
	main: Main,
	outer: Layout,
	whole: ConstraintSystem,
}

fn build(q: usize, k: usize) -> Nested {
	let (group, hidden) = group();
	let residue = residue(q);
	let at = |wire: Wire| residue.circuit.witness_index(wire).index();
	let links = residue.z.iter().enumerate().map(|(j, &z)| Link { main_private: at(z), slot: j, slot_inout: 0 }).collect::<Vec<_>>();
	let inner = Layout::with_shared(residue.circuit.constraint_system(), group.constraint_system(), q, &links, &[at(residue.x), at(residue.y)], false);
	let slot = inner.system(residue.circuit.constraint_system(), group.constraint_system(), true);
	slot.validate().unwrap();
	let main = main_circuit(k);
	let links = main
		.slots
		.iter()
		.enumerate()
		.flat_map(|(s, wires)| {
			let circuit = &main.circuit;
			wires.iter().enumerate().map(move |(j, &wire)| Link { main_private: circuit.witness_index(wire).index(), slot: s, slot_inout: j as u32 })
		})
		.collect::<Vec<_>>();
	let outer = Layout::with_shared(main.circuit.constraint_system(), &slot, k, &links, &[], true);
	let whole = outer.system(main.circuit.constraint_system(), &slot, true);
	whole.validate().unwrap();
	Nested { group, hidden, residue, inner, slot, main, outer, whole }
}

/// The value vector of one slot (a residue and its groups) for `seed`; `bend` is xored into
/// the `x` group 1 is given when its witness is made (the shared word itself is the residue's).
fn slot_values(n: &Nested, seed: u64, bend: u64) -> ValueVec {
	let q = n.residue.z.len();
	let x = seed ^ 0x0f0f_1234_5678_9abc;
	let y = x.wrapping_add(seed);
	let mut residue = n.residue.circuit.new_witness_filler();
	let mut out = 0x9e37_79b9u64;
	let mut groups = Vec::new();
	for j in 0..q {
		let hidden = 0x5555_aaaa_0f0f_f0f0 ^ (j as u64) ^ seed.rotate_left(9);
		let x_seen = if j == 1 { x ^ bend } else { x };
		let z = mix(x_seen, y, hidden);
		let mut filler = n.group.new_witness_filler();
		let inout = n.group.inout();
		filler[inout[0]] = Word::from_u64(z);
		filler[inout[1]] = Word::from_u64(x_seen);
		filler[inout[2]] = Word::from_u64(y);
		filler[n.hidden] = Word::from_u64(hidden);
		n.group.populate_wire_witness(&mut filler).unwrap();
		groups.push(filler.into_value_vec());
		residue[n.residue.z[j]] = Word::from_u64(z);
		out ^= z & x.wrapping_add(j as u64);
	}
	let inout = n.residue.circuit.inout();
	residue[inout[0]] = Word::from_u64(out);
	residue[inout[1]] = Word::from_u64(seed);
	residue[n.residue.x] = Word::from_u64(x);
	residue[n.residue.y] = Word::from_u64(y);
	n.residue.circuit.populate_wire_witness(&mut residue).unwrap();
	let residue = residue.into_value_vec();
	n.inner.values(&n.slot, &residue, &groups.iter().map(|v| (v.inout(), v.non_public())).collect::<Vec<_>>())
}

fn values(n: &Nested, bend: u64) -> ValueVec {
	let k = n.main.slots.len();
	let slots = (0..k as u64).map(|s| slot_values(n, 0x0123_4567_89ab_cdef ^ (s << 21), if s == 0 { bend } else { 0 })).collect::<Vec<_>>();
	let mut main = n.main.circuit.new_witness_filler();
	let mut out = 0x1234u64;
	for (s, slot) in slots.iter().enumerate() {
		let (slot_out, seed) = (slot.inout()[0], slot.inout()[1]);
		main[n.main.slots[s][0]] = slot_out;
		main[n.main.slots[s][1]] = seed;
		out ^= slot_out.as_u64() & seed.as_u64().wrapping_add(1);
	}
	main[n.main.out] = Word::from_u64(out);
	n.main.circuit.populate_wire_witness(&mut main).unwrap();
	n.outer.values(&n.whole, &main.into_value_vec(), &slots.iter().map(|v| (v.inout(), v.non_public())).collect::<Vec<_>>())
}

#[test]
fn a_nested_system_holds_exactly_when_its_parts_do_on_the_shared_words() {
	for (q, k) in [(1, 1), (2, 1), (3, 2), (4, 3), (5, 4), (8, 2)] {
		let n = build(q, k);
		let good = values(&n, 0);
		n.whole.verify(&good).unwrap();
		// A slot alone is an ordinary system too.
		n.slot.verify(&slot_values(&n, 77, 0)).unwrap();
		if q >= 2 {
			// Group 1 of slot 0 holds on another `x` than the residue's: the shared word has
			// one value, the residue's, so the whole does not hold.
			let bent = values(&n, 0x40);
			assert!(n.whole.verify(&bent).is_err(), "q = {q}, k = {k}: a shared word is one word");
		}
		// A changed private word in the last group of the last slot.
		let mut private = good.non_public().to_vec();
		let at = ((k - 1) << n.outer.log_block) + ((q - 1) << n.inner.log_block) + 3;
		private[at] = Word(private[at].0 ^ 1);
		let bad = n.whole.value_vec_from_data(good.inout(), &private);
		assert!(n.whole.verify(&bad).is_err(), "q = {q}, k = {k}: a group's constraints hold in every copy");
	}
}

#[test]
fn the_nested_shape_is_the_wiring_of_the_whole() {
	use yugen_proof_b2::batch::{Claim, Family, reduce_native};
	let mut rng = StdRng::seed_from_u64(1414);
	for (q, k) in [(1, 1), (2, 1), (3, 2), (4, 3), (5, 4), (8, 2)] {
		let n = build(q, k);
		let info = WiringInfo::new(&n.whole, InoutSegment::Public);
		let (main_cs, residue_cs, group_cs) = (n.main.circuit.constraint_system(), n.residue.circuit.constraint_system(), n.group.constraint_system());
		// The slot's pieces: one group's terms with q copies, the residue's.
		let slot_pieces = n.inner.pieces(residue_cs, plain_pieces(group_cs));
		// The slot as a shape of its own equals its plain wiring.
		{
			let slot_info = WiringInfo::new(&n.slot, InoutSegment::Public);
			let shape = n.inner.shape_of(residue_cs, group_cs, n.inner.pieces(residue_cs, plain_pieces(group_cs)));
			for _ in 0..4 {
				let point = (0..shape.n_vars()).map(|_| <B128 as binius_field::Random>::random(&mut rng)).collect::<Vec<_>>();
				let expected: B128 = slot_info.call_native(&point);
				assert_eq!(shape.evaluate(&point), expected, "q = {q}: the slot's shape");
			}
		}
		let shape = n.outer.shape_of(main_cs, &n.slot, n.outer.pieces(main_cs, slot_pieces));
		let plain = Shape::of_system(&n.whole);
		assert_eq!(shape.n_vars(), plain.n_vars());
		let group_terms = plain_pieces(group_cs).iter().map(|piece| piece.terms.len()).sum::<usize>();
		let residue_terms = plain_pieces(residue_cs).iter().map(|piece| piece.terms.len()).sum::<usize>();
		let main_terms = plain_pieces(main_cs).iter().map(|piece| piece.terms.len()).sum::<usize>();
		assert_eq!(shape.n_terms(), group_terms + residue_terms + main_terms, "q = {q}, k = {k}: one group, one residue and main");
		assert_eq!(plain.n_terms(), k * (q * group_terms + residue_terms) + main_terms);
		let n_vars = shape.n_vars();
		let random = |rng: &mut StdRng| (0..n_vars).map(|_| <B128 as binius_field::Random>::random(&mut *rng)).collect::<Vec<_>>();
		let mut points = (0..6).map(|_| random(&mut rng)).collect::<Vec<_>>();
		points.push((0..n_vars).map(|i| if i % 3 == 0 { B128::ONE } else { B128::ZERO }).collect());
		points.push((0..n_vars).map(|i| if i % 2 == 0 { B128::ONE } else { B128::ZERO }).collect());
		points.push(vec![B128::ONE; n_vars]);
		points.push(vec![B128::ZERO; n_vars]);
		for point in &points {
			let expected: B128 = info.call_native(point);
			assert_eq!(shape.evaluate(point), expected, "q = {q}, k = {k}: the nested shape's evaluation");
		}
		// The phased batching prover on the nested shape sends what it sends on the whole.
		let (nested, plain) = (Family::of_shape(shape), Family::of_shape(plain));
		for n_claims in [1, 3] {
			let claims = (0..n_claims)
				.map(|_| {
					let point = random(&mut rng);
					let value = info.call_native(&point);
					Claim { point, weights: vec![B128::ONE], value }
				})
				.collect::<Vec<_>>();
			let run = |family: &Family, claims: &[Claim<B128>]| {
				let mut channel = VerifierTranscript::new(StdChallenger::default(), Vec::new());
				reduce_native(&mut channel, family, claims)
			};
			let expected = run(&plain, &claims).unwrap();
			let reduced = run(&nested, &claims).unwrap();
			assert_eq!((&reduced.point, reduced.value), (&expected.point, expected.value), "q = {q}, k = {k}, {n_claims} claims");
			assert_eq!(reduced.value, FieldFn::<B128>::call_native(&info, &reduced.point));
			let mut wrong = claims.clone();
			wrong[n_claims - 1].value += B128::ONE;
			assert!(run(&nested, &wrong).is_err(), "q = {q}, k = {k}: a false claim");
		}
	}
}

/// A real verifier recorded with query groups (VENDOR.md change 41): the proof of a small
/// circuit is verified by a residue and `q` copies of one group circuit; the slot's system
/// holds on the replayed witness, and does not when an opening or the statement is changed.
#[cfg(feature = "recursion")]
mod recorded {
	use std::rc::Rc;

	use binius_core::word::Word;
	use binius_field::arch::OptimalPackedChallenge;
	use binius_frontend::CircuitBuilder;
	use binius_hash::StdHashSuite;
	use binius_prover::Prover;
	use binius_recursion::{Error, GROUP_QUERIES, PlainRecording, Shared, build_shared};
	use binius_transcript::ProverTranscript;
	use binius_verifier::config::StdChallenger;
	use yugen_proof_b2::{groups::GroupedSlot, params::Row};

	fn run(rate: usize, unit: usize) {
		// The proven circuit: a chain of mixes, one public result.
		let b = CircuitBuilder::new();
		let (out, x) = (b.add_inout(), b.add_inout());
		let y = b.add_witness();
		let mut acc = b.band(x, b.rotr(y, 7));
		for i in 0..40 {
			let (sum, _) = b.iadd_cin_cout(acc, b.shl(y, i % 60), b.add_constant_64(0));
			acc = b.bxor(b.select(b.shl(sum, 63 - i % 60), b.bxor(sum, x), b.band(sum, y)), b.add_constant_64(0x9e37_79b9 + u64::from(i)));
		}
		b.assert_eq("out", out, acc);
		let circuit = b.build();
		let mut filler = circuit.new_witness_filler();
		let (xv, yv) = (0x0123_4567_89ab_cdefu64, 0xfedc_ba98_7654_3210u64);
		let mut acc = xv & yv.rotate_right(7);
		for i in 0..40u32 {
			let sum = acc.wrapping_add(yv << (i % 60));
			acc = (if (sum << (63 - i % 60)) >> 63 == 1 { sum ^ xv } else { sum & yv }) ^ (0x9e37_79b9 + u64::from(i));
		}
		filler[out] = Word::from_u64(acc);
		filler[x] = Word::from_u64(xv);
		filler[y] = Word::from_u64(yv);
		circuit.populate_wire_witness(&mut filler).unwrap();
		let witness = filler.into_value_vec();
		let cs = circuit.constraint_system().clone();
		let row = Row::of_build(rate);
		let message = b"query groups test";
		let prover = Prover::<OptimalPackedChallenge, StdHashSuite>::setup(row.verifier(cs.clone())).unwrap();
		let mut transcript = ProverTranscript::new(StdChallenger::default());
		transcript.bind_statement(yugen_proof_b2::prove::fresh_salt(), message);
		prover.prove(&witness, &mut transcript).unwrap();
		let proof = transcript.finalize();

		let verifier = row.verifier_deferring_wiring(cs);
		let shared = Rc::new(Shared::new());
		let mut recording = PlainRecording::record_with(Rc::clone(&shared), &verifier, Some(message), Some(unit)).unwrap();
		let groups = recording.take_query_groups().expect("the query phase was recorded as groups");
		let statement = recording.statement_wires();
		let public = {
			let b = shared.builder().subcircuit("statement");
			statement.iter().enumerate().map(|(i, &word)| { let public = b.add_inout(); b.assert_eq(format!("{i}"), word, public); public }).collect::<Vec<_>>()
		};
		drop(shared);
		let (slot, shared) = recording.finish();
		let recorded = build_shared(shared);
		let n_queries = groups.n_queries;
		assert_eq!((groups.unit, groups.n_groups()), (unit, n_queries.div_ceil(unit)));
		let (residue_rows, group_rows) = (recorded.circuit.constraint_system().and_constraints.len(), groups.recorded.circuit.constraint_system().and_constraints.len());
		let grouped = GroupedSlot::new(&recorded.circuit, groups);
		println!("rate 1/{}: {n_queries} queries; residue {residue_rows} AND rows, a group of {unit} queries {group_rows}; slot {} AND rows", 1 << rate, grouped.cs.and_constraints.len());
		grouped.cs.validate().unwrap();

		let fill = |inout: &[Word], proof: Vec<u8>| {
			let mut filler = recorded.circuit.new_witness_filler();
			for (&wire, &word) in public.iter().zip(inout) { filler[wire] = word; }
			let kept = slot.fill_groups(&verifier, Some(message), &recorded.inputs, &mut filler, inout, proof, unit)?;
			recorded.circuit.populate_wire_witness(&mut filler).map_err(Error::Unsatisfied)?;
			grouped.values(filler, &kept)
		};
		let values = fill(witness.inout(), proof.clone()).unwrap();
		grouped.cs.verify(&values).unwrap();
		assert_eq!(&values.inout()[..2], witness.inout(), "the slot's public words open with the statement");

		// A changed statement: the transcript derives other challenges, and the proof fails.
		let mut bad = witness.inout().to_vec();
		bad[0] = Word(bad[0].0 ^ 1);
		assert!(fill(&bad, proof.clone()).is_err(), "a changed statement");
		// A changed byte in the openings (the proof's tail is the last tree's openings and the
		// terminal codeword; the middle of the decommitment is leaves and branches).
		for at in [proof.len() * 3 / 4, proof.len() / 2, proof.len() - 40] {
			let mut bad_proof = proof.clone();
			bad_proof[at] ^= 4;
			assert!(fill(witness.inout(), bad_proof).is_err(), "a changed proof byte at {at}");
		}
		// A group's private word changed: the slot's system does not hold.
		let mut private = values.non_public().to_vec();
		let at = ((grouped.groups.n_groups() - 1) << grouped.layout.log_block) + 100;
		private[at] = Word(private[at].0 ^ 1);
		assert!(grouped.cs.verify(&grouped.cs.value_vec_from_data(values.inout(), &private)).is_err());
	}

	#[test]
	fn a_proof_verifies_as_a_residue_and_query_groups() {
		// Rate 1/8 (192 queries at category 1 since calculator revision 9; 184 before) in
		// groups of two, and of six; rate 1/4 (235 queries, odd: the last group of two
		// repeats the last query) in groups of two and of one.
		// In the `johnson` build the rows are the candidates: 111 queries at rate 1/8 (odd;
		// 107 before revision 9) and 82 at rate 1/16 (80 before; referee condition C-7 asked
		// for an 80-query proof verified end to end, natively by the prover's own check and
		// in circuit by the replay: the same is done here at the row's 82).
		assert_eq!(GROUP_QUERIES, 2);
		run(3, GROUP_QUERIES);
		run(3, 6);
		let other = if cfg!(feature = "johnson") { 4 } else { 2 };
		run(other, 2);
		run(other, 1);
	}
}
