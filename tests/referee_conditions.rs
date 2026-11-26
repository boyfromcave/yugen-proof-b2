//! Conditions of the second referee report on the candidate rows
//! (`yugen-proofs/docs/johnson-row-referee-2.md` section 7) that are tests of this build:
//! C-6 (a) and C-6 (b). They run in every build; the record is `docs/parameters.md` 14.7.

use binius_core::word::Word;
use binius_field::{Field, Random, arch::OptimalPackedChallenge};
use binius_frontend::CircuitBuilder;
use binius_hash::StdHashSuite;
use binius_iop::{
	fri::{FRIParams, verify::evaluate_first_coset},
	merkle_channel::VerifierMerkleTranscriptChannel,
};
use binius_math::{
	FieldBuffer,
	ntt::{NeighborsLastSingleThread, domain_context::GaoMateerOnTheFly},
	reed_solomon::ReedSolomonCode,
};
use binius_prover::Prover;
use binius_transcript::{ProverTranscript, VerifierTranscript};
use binius_verifier::config::{B128, StdChallenger};
use rand::{SeedableRng, rngs::StdRng};
use yugen_proof_b2::params::Row;

/// C-6 (a), deviation D-pre: the statement identifier fixes the number of public words; a
/// proof presented with a public-word vector one word longer or one word shorter is refused.
#[test]
fn a_public_word_vector_of_another_length_is_refused() {
	let b = CircuitBuilder::new();
	let (out, x, pad) = (b.add_inout(), b.add_inout(), b.add_inout());
	let y = b.add_witness();
	b.assert_eq("out", out, b.bxor(b.band(x, y), b.rotr(y, 5)));
	b.assert_eq("pad", pad, b.add_constant_64(0));
	let circuit = b.build();
	let mut filler = circuit.new_witness_filler();
	let (xv, yv) = (0x0123_4567_89ab_cdefu64, 0xfedc_ba98_7654_3210u64);
	filler[out] = Word::from_u64((xv & yv) ^ yv.rotate_right(5));
	filler[x] = Word::from_u64(xv);
	filler[pad] = Word::from_u64(0);
	filler[y] = Word::from_u64(yv);
	circuit.populate_wire_witness(&mut filler).unwrap();
	let witness = filler.into_value_vec();
	let verifier = Row::of_build(3).verifier(circuit.constraint_system().clone());
	let message = b"public word length";
	let prover = Prover::<OptimalPackedChallenge, StdHashSuite>::setup(verifier.clone()).unwrap();
	let mut transcript = ProverTranscript::new(StdChallenger::default());
	transcript.bind_statement(yugen_proof_b2::prove::fresh_salt(), message);
	prover.prove(&witness, &mut transcript).unwrap();
	let proof = transcript.finalize();
	let verify = |inout: &[Word]| {
		let inout = inout.to_vec();
		let (verifier, proof) = (verifier.clone(), proof.clone());
		// A refusal is an error; a panic on the length is a refusal too, and is reported apart.
		std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
			let mut transcript = VerifierTranscript::new(StdChallenger::default(), proof);
			transcript.bind_statement(message).expect("a proof opens with its salt");
			verifier.verify(&inout, &mut transcript).is_ok() && transcript.finalize().is_ok()
		}))
	};
	assert!(matches!(verify(witness.inout()), Ok(true)), "the proof verifies on its own public words");
	// One word shorter: the last public word (zero) dropped. One word longer: a zero appended.
	// Both leave every remaining word as it was, so only the length differs.
	let shorter = &witness.inout()[..2];
	let mut longer = witness.inout().to_vec();
	longer.push(Word::from_u64(0));
	for (name, inout) in [("shorter", shorter), ("longer", &longer[..])] {
		let outcome = verify(inout);
		assert!(!matches!(outcome, Ok(true)), "a public-word vector one word {name} is refused");
		assert!(outcome.is_ok(), "the refusal of a vector one word {name} is an error, not a panic");
	}
}

fn codeword(rng: &mut StdRng, log_dim: usize, log_inv_rate: usize) -> Vec<B128> {
	let rs_code = ReedSolomonCode::<B128>::new(log_dim, log_inv_rate);
	let params = FRIParams::new(rs_code, 0, vec![], 1);
	let ntt = NeighborsLastSingleThread::new(GaoMateerOnTheFly::generate(log_dim + log_inv_rate));
	let message = FieldBuffer::<B128>::new(log_dim, (0..1 << log_dim).map(|_| B128::random(&mut *rng)).collect::<Vec<_>>());
	let encoded = binius_iop_prover::fri::encode_interleaved(&params, 0, &ntt, message.as_view(), &binius_compute::GlobalAllocator);
	encoded.iter_scalars().collect()
}

/// C-6 (b), deviation D-term, in the build's challenge field (256 bits with `cat1t`): for a
/// terminal vector that is NOT a codeword, `evaluate_first_coset` returns, at every position,
/// the symbol of the codeword that interpolates the vector's first coset, and the value does
/// not move when the cosets other than the first are altered. (A codeword's first coset is a
/// uniformly random vector here: the terminal code is MDS, so its first `2^log_dim` symbols
/// are in bijection with the message.) Also the vendored test's property in this field: every
/// symbol of a codeword from its first coset.
#[test]
fn the_first_coset_of_a_vector_that_is_no_codeword_gives_the_interpolating_codeword() {
	let mut rng = StdRng::seed_from_u64(36);
	assert_eq!(std::mem::size_of::<B128>() * 8, if cfg!(feature = "cat1") { 256 } else { 128 });
	for (log_dim, log_inv_rate) in [(1usize, 1usize), (3, 1), (4, 3), (7, 3), (7, 2), (5, 4), (7, 4)] {
		let log_len = log_dim + log_inv_rate;
		let symbols = codeword(&mut rng, log_dim, log_inv_rate);
		assert_eq!(symbols.len(), 1 << log_len);
		let domain_context = GaoMateerOnTheFly::generate(log_len);
		let transcript = VerifierTranscript::new(StdChallenger::default(), Vec::new());
		let mut channel = VerifierMerkleTranscriptChannel::<_, StdChallenger, B128, StdHashSuite>::new(transcript);
		let mut eval = |vector: &[B128], index: usize| {
			evaluate_first_coset(&domain_context, log_len, log_dim, &Word::from_u64(index as u64), &vector[..1 << log_dim], &mut channel)
		};
		// The vector: the codeword on its first coset, random elsewhere.
		let mut vector = symbols.clone();
		for symbol in &mut vector[1 << log_dim..] {
			*symbol = B128::random(&mut rng);
		}
		assert!(vector != symbols, "the vector is not the codeword");
		let mut other = vector.clone();
		for symbol in &mut other[1 << log_dim..] {
			*symbol += B128::ONE;
		}
		let mut differs = 0;
		for index in 0..1 << log_len {
			let value = eval(&vector, index);
			assert_eq!(value, symbols[index], "dimension 2^{log_dim}, rate 2^-{log_inv_rate}, position {index}: the interpolating codeword's symbol");
			assert_eq!(eval(&other, index), value, "position {index}: cosets other than the first do not enter");
			assert_eq!(eval(&symbols, index), symbols[index], "position {index}: a codeword's own symbol");
			differs += usize::from(value != vector[index]);
		}
		assert!(differs > 0, "the evaluation is not a lookup in the vector");
	}
}
