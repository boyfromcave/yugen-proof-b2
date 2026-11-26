// Yugen local addition (VENDOR.md change 6). Not part of Binius64 at the pin.

//! The circuit that verifies a zero-knowledge proof, end to end at toy size.

use binius_core::{constraint_system::ValueVec, word::Word};
use binius_field::arch::OptimalPackedChallenge;
use binius_frontend::{Circuit, CircuitBuilder, CircuitStat, Wire};
use binius_hash::StdHashSuite;
use binius_prover::{Prover, zk_config::ZKProver};
use binius_recursion::{Discharge, Error, ZkRecursiveCircuit};
use binius_transcript::{ProverTranscript, VerifierTranscript};
use binius_verifier::{Verifier, config::StdChallenger, zk_config::ZKVerifier};
use rand::{SeedableRng, rngs::StdRng};

/// The inner proof's rate: 1/8, the wallet leaf's rate (116 queries at the pin).
const LOG_INV_RATE: usize = 3;
/// The outer proof's rate.
const OUTER_LOG_INV_RATE: usize = 1;
const MESSAGE: &[u8] = b"zk-recursion test statement identifier";

struct Inner {
	circuit: Circuit,
	input: [Wire; 2],
	secret: Wire,
}

/// A small statement with a private word: `out = ((a ^ s) & b) ^ rotl(s & a, 7)` for public
/// `a`, `b`, `out` and private `s`.
fn inner_circuit() -> Inner {
	let builder = CircuitBuilder::new();
	let input: [Wire; 2] = std::array::from_fn(|_| builder.add_inout());
	let secret = builder.add_witness();
	let mut acc = builder.band(builder.bxor(input[0], secret), input[1]);
	for round in 0..24 {
		let mixed = builder.band(builder.bxor(acc, secret), input[round % 2]);
		acc = builder.bxor(builder.shl(mixed, 7), builder.shr(acc, 3));
	}
	builder.mark_inout(acc);
	Inner {
		circuit: builder.build(),
		input,
		secret,
	}
}

fn inner_witness(inner: &Inner, a: u64, b: u64, s: u64) -> ValueVec {
	let mut filler = inner.circuit.new_witness_filler();
	filler[inner.input[0]] = Word::from_u64(a);
	filler[inner.input[1]] = Word::from_u64(b);
	filler[inner.secret] = Word::from_u64(s);
	inner.circuit.populate_wire_witness(&mut filler).unwrap();
	filler.into_value_vec()
}

struct Proved {
	verifier: ZKVerifier<StdHashSuite>,
	inout: Vec<Word>,
	proof: Vec<u8>,
}

fn prove_inner(message: &[u8]) -> Proved {
	let inner = inner_circuit();
	let witness = inner_witness(&inner, 0x0123_4567_89ab_cdef, 0xfedc_ba98_7654_3210, 0x5eed);
	let verifier =
		ZKVerifier::<StdHashSuite>::setup(inner.circuit.constraint_system().clone(), LOG_INV_RATE)
			.unwrap();
	let prover = ZKProver::<OptimalPackedChallenge, StdHashSuite>::setup(&verifier).unwrap();
	let mut transcript = ProverTranscript::new(StdChallenger::default());
	prover
		.prove_sig(&witness, message, StdRng::seed_from_u64(11), &mut transcript)
		.unwrap();
	let proof = transcript.finalize();

	let mut transcript = VerifierTranscript::new(StdChallenger::default(), proof.clone());
	verifier
		.verify_sig(witness.inout(), message, &mut transcript)
		.unwrap();
	transcript.finalize().unwrap();

	Proved {
		verifier,
		inout: witness.inout().to_vec(),
		proof,
	}
}

fn stats(label: &str, circuit: &Circuit, n_inputs: usize) {
	let stat = CircuitStat::collect(circuit);
	println!(
		"ZKREC {label}: {} gates, {} AND, {} BMUL, {} ZERO, {} recorded input wires",
		stat.n_gates,
		stat.n_and_constraints,
		stat.n_bmul_constraints,
		stat.n_zero_constraints,
		n_inputs
	);
}

/// One build serves every test below: the circuit is the expensive part.
fn with_circuit(test: impl FnOnce(&Proved, &ZkRecursiveCircuit)) {
	// With every frontend pass on, compiling this circuit needs more than 5.3 GB. Unless the
	// caller chose the passes, switch fusion and common-subexpression elimination off (peak
	// 3.8 GB). This binary holds one test, so nothing else reads the environment meanwhile.
	if std::env::var_os("ZKREC_PASSES").is_none() {
		// SAFETY: single-threaded at this point: the only test of this binary has just started.
		unsafe { std::env::set_var("ZKREC_PASSES", "fusion,cse") };
	}
	let proved = prove_inner(MESSAGE);
	let outer_cs = proved.verifier.outer_iop_verifier().constraint_system();
	println!(
		"ZKREC inner: {} AND rows; wrapper: log_public {}, {} mul constraints, private {}; proof {} bytes",
		proved.verifier.constraint_system().and_constraints.len(),
		outer_cs.log_public(),
		outer_cs.mul_constraints().len(),
		outer_cs.private_len(),
		proved.proof.len()
	);
	let recursive =
		ZkRecursiveCircuit::build(proved.verifier.clone(), Some(MESSAGE), Discharge::Deferred)
			.unwrap();
	stats("zero-knowledge verifier circuit, wiring deferred", recursive.circuit(), 0);
	test(&proved, &recursive);
}

#[test]
fn the_zk_recursive_circuit_accepts_what_the_zk_verifier_accepts() {
	with_circuit(|proved, recursive| {
		// A real proof satisfies the circuit, and the public values are the inner statement
		// followed by a wiring claim that holds.
		let witness = recursive
			.witness(&proved.inout, proved.proof.clone())
			.unwrap();
		let n = proved.inout.len();
		assert_eq!(&witness.inout()[..n], &proved.inout[..]);
		recursive.check_deferred(witness.inout()).unwrap();

		// A changed claim word is refused by the native check.
		let mut bad = witness.inout().to_vec();
		let last = bad.len() - 1;
		bad[last] = Word(bad[last].0 ^ 1);
		assert!(recursive.check_deferred(&bad).is_err());

		// Every kind of proof data is bound: flipping one bit of the first recorded wire of
		// each kind leaves the circuit unsatisfied.
		let mut kinds = Vec::<&'static str>::new();
		for input in &recursive_inputs(recursive) {
			if !kinds.contains(&input.1) {
				kinds.push(input.1);
			}
		}
		println!("ZKREC recorded input kinds: {kinds:?}");
		for kind in kinds {
			let mut filler = recursive.fill(&proved.inout, proved.proof.clone()).unwrap();
			let wire = recursive_inputs(recursive)
				.into_iter()
				.find(|input| input.1 == kind)
				.unwrap()
				.0;
			filler[wire] = Word(filler[wire].0 ^ 1);
			assert!(
				recursive.circuit().populate_wire_witness(&mut filler).is_err(),
				"a flipped `{kind}` wire must leave the circuit unsatisfied"
			);
		}

		// The statement on the public wires must be the one the proof is for.
		let mut filler = recursive.fill(&proved.inout, proved.proof.clone()).unwrap();
		let public = recursive.statement()[0];
		filler[public] = Word(filler[public].0 ^ 1);
		assert!(recursive.circuit().populate_wire_witness(&mut filler).is_err());

		// A proof under another message (another statement identifier) does not satisfy the
		// circuit: the identifier's digest is a constant of the circuit.
		let other = prove_inner(b"another statement identifier");
		match recursive.witness(&other.inout, other.proof) {
			Err(Error::Unsatisfied(_)) => {}
			Err(error) => println!("ZKREC other message refused earlier: {error}"),
			Ok(_) => panic!("a proof bound to another message satisfied the circuit"),
		}

		if std::env::var("ZKREC_OUTER_PROOF").is_err() {
			println!("ZKREC outer proof not run (set ZKREC_OUTER_PROOF=1)");
			return;
		}
		// The outer proof: the circuit proves and verifies transparently, and carries the
		// statement and the claim.
		let verifier = Verifier::<StdHashSuite>::setup(
			recursive.circuit().constraint_system().clone(),
			OUTER_LOG_INV_RATE,
		)
		.unwrap();
		let prover = Prover::<OptimalPackedChallenge, StdHashSuite>::setup(verifier.clone()).unwrap();
		let mut transcript = ProverTranscript::new(StdChallenger::default());
		prover.prove(&witness, &mut transcript).unwrap();
		let outer_proof = transcript.finalize();
		println!("ZKREC outer proof {} bytes", outer_proof.len());
		let mut transcript = VerifierTranscript::new(StdChallenger::default(), outer_proof);
		verifier.verify(witness.inout(), &mut transcript).unwrap();
		transcript.finalize().unwrap();
	});
}

fn recursive_inputs(recursive: &ZkRecursiveCircuit) -> Vec<(Wire, &'static str)> {
	recursive
		.recorded()
		.inputs
		.iter()
		.map(|input| (input.wire, input.kind))
		.collect()
}
