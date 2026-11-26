//! The mixed form T (`cat1t` build; VENDOR.md change 27): 128-bit cells of the trace under
//! 256-bit challenges.
//!
//! The ring switch is Construction 3.1 of Diamond and Posen, "Polylogarithmic Proofs for
//! Multilinears over Binary Towers", ePrint 2024/504, for `GF(2) < K`, `K` the 256-bit field, at a
//! point whose eighth packing coordinate is 0, with the zero upper half of the message not sent
//! (Theorem 3.5 there; `yugen-proofs/docs/binius-extension-challenges.md`, Theorem 1, adapted by
//! the Ycash developers, 2026). The tests are ports of `ext-challenge/test_ring_switch.py`
//! (completeness; a message changed in a column outside the subfield) to the vendored field.
#![cfg(feature = "cat1t")]

use binius_field::{BinaryField1b as B1, ExtensionField, Field, arch::{CELL_WORDS, ChallengeField as K, LOG_CELL_BITS, cell_from_words}};
use binius_hash::StdDigest;
use binius_ip_prover::channel::IPProverChannel;
use binius_math::{FieldBuffer, multilinear::eq::eq_ind_partial_eval};
use binius_prover::ring_switch::{RingSwitchOutput, prove};
use binius_transcript::{ProverTranscript, fiat_shamir::HasherChallenger};
use binius_verifier::ring_switch::{RingSwitchVerifyOutput, eval_rs_eq, verify};
use rand::{RngExt, SeedableRng, rngs::StdRng};

type Challenger = HasherChallenger<StdDigest>;
const N_VARS: usize = 3;

fn random_k(rng: &mut StdRng) -> K {
	binius_field::arch::challenge_from_words(&[rng.random(), rng.random(), rng.random(), rng.random()])
}

/// A trace of `2^N_VARS` cells of two words, a point, and the claim over its bits.
fn instance(rng: &mut StdRng) -> (Vec<[u64; 2]>, FieldBuffer<K>, Vec<K>, K) {
	let words = (0..1 << N_VARS).map(|_| [rng.random::<u64>(), rng.random::<u64>()]).collect::<Vec<_>>();
	let cells = words.iter().map(|w| cell_from_words(w)).collect::<Vec<K>>();
	let point = (0..LOG_CELL_BITS + N_VARS).map(|_| random_k(rng)).collect::<Vec<_>>();
	let tensor = eq_ind_partial_eval::<K>(&point);
	let mut claim = K::ZERO;
	for (y, w) in words.iter().enumerate() {
		for bit in 0..128 {
			if (w[bit / 64] >> (bit % 64)) & 1 == 1 {
				claim += tensor.get((y << LOG_CELL_BITS) | bit);
			}
		}
	}
	(words, FieldBuffer::from_values(&cells), point, claim)
}

/// `sum_y pi(y) A(y)` with the verifier's own indicator.
fn opened(cells: &FieldBuffer<K>, point: &[K], eq_r: &[K]) -> K {
	(0..1usize << N_VARS)
		.map(|y| {
			let bits = (0..N_VARS).map(|i| if (y >> i) & 1 == 1 { K::ONE } else { K::ZERO }).collect::<Vec<_>>();
			cells.get(y) * eval_rs_eq::<K>(1 << N_VARS, &point[LOG_CELL_BITS..], &bits, eq_r)
		})
		.sum()
}

#[test]
fn a_cell_is_two_words_and_the_upper_half_is_zero() {
	assert_eq!((CELL_WORDS, LOG_CELL_BITS, <K as ExtensionField<B1>>::LOG_DEGREE), (2, 7, 8));
	let cell = cell_from_words(&[3, 5]);
	assert_eq!(binius_field::arch::challenge_to_words(cell), [3, 5, 0, 0]);
}

#[test]
fn form_t_is_complete_and_its_message_is_128_elements() {
	let mut rng = StdRng::seed_from_u64(1);
	for _ in 0..4 {
		let (_, cells, point, claim) = instance(&mut rng);
		let mut pt = ProverTranscript::new(Challenger::default());
		let RingSwitchOutput { rs_eq_ind, sumcheck_claim } =
			prove(&binius_compute::GlobalAllocator, cells.as_view(), 1 << N_VARS, &point, &mut pt);
		let proof = pt.finalize();
		assert_eq!(proof.len(), 128 * 32, "the message is 128 elements of the 256-bit field");
		let mut vt = binius_transcript::VerifierTranscript::new(Challenger::default(), proof);
		let RingSwitchVerifyOutput { eq_r_double_prime, sumcheck_claim: v_claim } =
			verify::<K, _>(claim, &point, &mut vt).unwrap();
		assert_eq!(eq_r_double_prime.len(), 256, "the row-batching challenge has 8 coordinates");
		assert_eq!(v_claim, sumcheck_claim);
		assert_eq!(binius_math::inner_product::inner_product_buffers(&cells, &rs_eq_ind), sumcheck_claim);
		assert_eq!(opened(&cells, &point, &eq_r_double_prime), v_claim);
		// A false claim is refused at the verifier's first check.
		let mut vt = binius_transcript::VerifierTranscript::new(Challenger::default(), {
			let mut pt = ProverTranscript::new(Challenger::default());
			prove(&binius_compute::GlobalAllocator, cells.as_view(), 1 << N_VARS, &point, &mut pt);
			pt.finalize()
		});
		assert!(verify::<K, _>(claim + K::ONE, &point, &mut vt).is_err());
	}
}

/// A message that differs from the honest one and still passes the verifier's first check (two
/// entries moved against each other) leaves a claim the committed trace does not open to. The
/// difference is put in the subfield in one case and outside it (a `Y beta_i` column, which the
/// pin's 128-column functional would not see) in the other.
#[test]
fn a_wrong_message_that_passes_the_partial_evaluation_check_is_caught_by_the_opening() {
	let mut rng = StdRng::seed_from_u64(2);
	let (words, cells, point, claim) = instance(&mut rng);
	let a = eq_ind_partial_eval::<K>(&point[..LOG_CELL_BITS]);
	let b = eq_ind_partial_eval::<K>(&point[LOG_CELL_BITS..]);
	let honest = (0..128)
		.map(|bit| {
			(0..1usize << N_VARS)
				.filter(|&y| (words[y][bit / 64] >> (bit % 64)) & 1 == 1)
				.map(|y| b.get(y))
				.sum::<K>()
		})
		.collect::<Vec<K>>();
	let in_subfield = cell_from_words(&[0x9d, 0]);
	let outside = binius_field::arch::challenge_from_words(&[0, 0, 1, 0]);
	for (label, delta) in [("honest", K::ZERO), ("subfield", in_subfield), ("outside the subfield", outside)] {
		let mut message = honest.clone();
		message[0] += delta * a.get(1);
		message[1] += delta * a.get(0);
		let mut pt = ProverTranscript::new(Challenger::default());
		IPProverChannel::<K>::send_many(&mut pt, &message);
		let mut vt = binius_transcript::VerifierTranscript::new(Challenger::default(), pt.finalize());
		let out = verify::<K, _>(claim, &point, &mut vt).expect("the first check passes by construction");
		let holds = opened(&cells, &point, &out.eq_r_double_prime) == out.sumcheck_claim;
		assert_eq!(holds, delta == K::ZERO, "{label}");
	}
}
