//! A statistical test on real zero-knowledge proofs of the wallet statement.
//!
//! Two witnesses for the same public inputs: the instance has one dummy spend, and the dummy's
//! unused opening (its key material, `rho`, `rcm` and whole tree path) is free, so the second
//! witness replaces all of it. About a quarter of the committed trace differs. For each bit
//! position of the proof the test compares how often the bit is set over proofs of witness A
//! and over proofs of witness B. If proofs leak nothing, the two-sample statistic of a bit is
//! approximately a squared standard normal: its mean over all varying bits is 1.
//!
//! What this shows and does not: it would catch a proof byte that is a deterministic or biased
//! function of the changed witness words (the control below shows the transparent proof fails
//! it at once). It is not a proof of zero knowledge and cannot see leakage that is not a
//! per-bit bias.

mod common;

use yugen_proof_b2::{
	prove::{PlainLeaf, WALLET_MODE0, ZkLeaf},
	statement,
	witness::{Public, Witness, fill},
};

const N: usize = 96; // proofs per witness

fn witnesses() -> (Public, Witness, Witness) {
	let vectors = common::load("statement");
	let v = vectors.iter().find(|v| v["name"] == "valid-shape-0").unwrap();
	let public = Public::from_json(&v["public"]).unwrap();
	let a = Witness::from_json(&v["witness"]).unwrap();
	assert_eq!(a.spends[1].dummy, 1);
	let mut b = a.clone();
	let mut x = 0x1234_5678_9abc_def1u64;
	let mut fillr = |buf: &mut [u8]| {
		for byte in buf {
			x ^= x << 13;
			x ^= x >> 7;
			x ^= x << 17;
			*byte = x as u8;
		}
	};
	let s = &mut b.spends[1];
	fillr(&mut s.nk);
	fillr(&mut s.rho);
	fillr(&mut s.rcm);
	fillr(&mut s.salt);
	fillr(&mut s.rkh);
	s.pos = 0x12_3456_789a;
	for level in s.path.iter_mut() {
		for sib in level {
			fillr(sib);
		}
	}
	(public, a, b)
}

fn ones(proofs: &[Vec<u8>]) -> Vec<u32> {
	let mut c = vec![0u32; proofs[0].len() * 8];
	for p in proofs {
		assert_eq!(p.len(), proofs[0].len(), "the expanded tape's length depends on nothing but the circuit");
		for (i, byte) in p.iter().enumerate() {
			for bit in 0..8 {
				c[8 * i + bit] += (byte >> bit & 1) as u32;
			}
		}
	}
	c
}

#[test]
fn proof_bits_do_not_depend_on_the_witness() {
	let st = statement::build(None);
	let (public, wa, wb) = witnesses();
	let va = fill(&st, &public, &wa.raw(&public)).unwrap();
	let vb = fill(&st, &public, &wb.raw(&public)).unwrap();
	let differing = va.non_public().iter().zip(vb.non_public()).filter(|(x, y)| x != y).count();
	let cs = st.circuit.constraint_system();

	// Control: transparent proofs under one salt are deterministic and differ between the witnesses.
	let plain = PlainLeaf::setup(WALLET_MODE0, cs, yugen_proof_b2::params::Row::build_rates().0);
	// Under one proof salt (every proof draws a fresh one since the spBCS transcript).
	let salt = [7u8; binius_transcript::fiat_shamir::spbcs::SALT_BYTES];
	let (pa, pa2, pb) = (plain.prove_with_salt(&va, salt), plain.prove_with_salt(&va, salt), plain.prove_with_salt(&vb, salt));
	assert_eq!(pa, pa2);
	let plain_diff = pa.iter().zip(&pb).filter(|(x, y)| x != y).count();
	assert!(plain_diff > pa.len() / 2, "control: the transparent proof separates the witnesses");

	let zk = ZkLeaf::setup(WALLET_MODE0, cs, yugen_proof_b2::params::Row::build_rates().0);
	// Query positions are de-duplicated in a proof (VENDOR.md change 34), so a proof's length
	// and the place of every byte after the first repeated position depend on the indices. The
	// statistic by bit position is taken on the expanded tapes (one opening a query, repeats
	// included), which all have one layout. A proof is its expanded tape with the repeated
	// openings removed, a map that depends on the query indices only, and the indices are a
	// function of the tape's own head: if the expanded tape does not depend on the witness,
	// neither does the proof.
	let words: Vec<binius_core::word::Word> = public.words().into_iter().map(binius_core::word::Word::from_u64).collect();
	let short = zk.prove(&va);
	zk.verify_words(&words, &short).expect("a proof verifies");
	binius_iop_prover::merkle_channel::measurement::expand_repeated_openings(true);
	let a: Vec<Vec<u8>> = (0..N).map(|_| zk.prove(&va)).collect();
	let b: Vec<Vec<u8>> = (0..N).map(|_| zk.prove(&vb)).collect();
	binius_iop_prover::merkle_channel::measurement::expand_repeated_openings(false);
	assert!(short.len() <= a[0].len(), "a proof is its expanded tape less the repeated openings");
	assert!(zk.verify_words(&words, &a[0]).is_err(), "an expanded tape is not a proof");
	let (ca, cb) = (ones(&a), ones(&b));
	let (mut constant, mut varying, mut sum, mut max) = (0usize, 0usize, 0f64, 0f64);
	for (&x, &y) in ca.iter().zip(&cb) {
		let n = N as f64;
		let p = (x + y) as f64 / (2.0 * n);
		if x + y == 0 || x + y == 2 * N as u32 {
			// The same value in every proof of both witnesses: public structure.
			constant += 1;
			continue;
		}
		let z2 = (x as f64 - y as f64).powi(2) / (2.0 * n * p * (1.0 - p));
		sum += z2;
		max = f64::max(max, z2);
		varying += 1;
	}
	let mean = sum / varying as f64;
	let sd_of_mean = (2.0 / varying as f64).sqrt();
	println!(
		"ZKSTAT witness words differing {differing}; proofs 2 x {N} of {} bytes; bits constant {constant}, varying {varying}; \
		 mean z^2 {mean:.5} (sd of the mean {sd_of_mean:.5}); max z^2 {max:.1}; control: {plain_diff} of {} transparent proof bytes differ",
		a[0].len(),
		pa.len()
	);
	// A bit that is constant under one witness and not the other is a distinguisher: with 96
	// proofs each its z^2 is at least 96 * 96 / (2 * 96 * 0.25) = 192 when the other side is fair.
	assert!(max < 60.0, "a proof bit separates the two witnesses");
	// The discrete statistic's mean is 2N / (2N - 1) = 1.0052 under independence.
	let expect = 2.0 * N as f64 / (2.0 * N as f64 - 1.0);
	assert!((mean - expect).abs() < 8.0 * sd_of_mean, "mean z^2 {mean} is not {expect}");
}
