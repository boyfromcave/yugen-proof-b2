//! Test vectors of the spBCS transcript of system B (`yugen-proofs/docs/qrom-compilation.md`
//! section 2, task T-2): every byte absorbed, every key and every stream of one real proof, as
//! the verifier computes them. `vectors/spbcs-b.json` is written with `YUGEN_WRITE_VECTORS=1`
//! and checked by `vectors/check_spbcs.py` with Python's `hashlib` (an independent SHA-256 and
//! SHAKE256). Without the variable the test recomputes the transcript and compares.

mod common;

use binius_core::word::Word;
use binius_transcript::fiat_shamir::spbcs::{Event, trace};
use yugen_proof_b2::{
	prove::{PlainLeaf, WALLET_MODE0},
	statement,
	witness::{Public, Witness, fill},
};

/// The build's lowest rate (1/2; 1/8 in the `johnson` build).
const RATE: usize = yugen_proof_b2::params::Row::build_rates().0;

fn hex(bytes: &[u8]) -> String {
	bytes.iter().map(|b| format!("{b:02x}")).collect()
}

#[test]
fn the_transcript_of_a_wallet_proof_is_the_recorded_vector() {
	let vectors = common::load("statement");
	let v = vectors.iter().find(|v| v["name"] == "valid-shape-1").unwrap();
	let (public, witness) = (Public::from_json(&v["public"]).unwrap(), Witness::from_json(&v["witness"]).unwrap());
	let st = statement::build(None);
	let values = fill(&st, &public, &witness.raw(&public)).unwrap();
	let leaf = PlainLeaf::setup(WALLET_MODE0, st.circuit.constraint_system(), RATE);
	let salt: [u8; binius_transcript::fiat_shamir::spbcs::SALT_BYTES] = std::array::from_fn(|i| i as u8);
	let proof = leaf.prove_with_salt(&values, salt);
	assert_eq!(&proof[..salt.len()], &salt, "a proof opens with its salt");

	let words: Vec<Word> = public.words().into_iter().map(Word::from_u64).collect();
	trace::start();
	leaf.verify_words(&words, &proof).unwrap();
	let mut events = trace::take();
	// The verifier's transcript object exists before the proof's salt is read: the bytes of that
	// unbound object (zero salt, empty statement: 101 bytes) precede the bound transcript's and
	// are no part of it.
	let Event::Absorb(first) = &mut events[0] else { panic!("a transcript begins by absorbing") };
	let unbound: Vec<u8> = [&[0x20u8][..], b"Yugen/spBCS/B/v1", &[0u8; binius_transcript::fiat_shamir::spbcs::SALT_BYTES], &[0u8; 4]].concat();
	assert_eq!(&first[..unbound.len()], &unbound[..]);
	first.drain(..unbound.len());

	let (mut n_msg, mut l_max, mut absorbed) = (0usize, 0usize, 0usize);
	let list = events
		.iter()
		.map(|event| match event {
			Event::Absorb(bytes) => {
				absorbed += bytes.len();
				serde_json::json!({ "absorb": hex(bytes) })
			}
			Event::Key(key) => {
				n_msg += 1;
				serde_json::json!({ "key": hex(key) })
			}
			Event::Stream(bytes) => {
				l_max = l_max.max(bytes.len());
				serde_json::json!({ "stream": hex(bytes) })
			}
		})
		.collect::<Vec<_>>();
	let stream = format!("{:?}", yugen_proof_b2::params::Stream::of_build());
	let doc = serde_json::json!({
		"what": format!("spBCS transcript of proof system B: one transparent wallet proof (statement vector valid-shape-1, rate 1/{}), as its verifier computes it", 1 << RATE),
		"build": { "field_bits": yugen_proof_b2::params::FieldId::of_build().bits(), "merkle_hash": format!("{:?}", yugen_proof_b2::params::MerkleHash::of_build()), "stream": stream },
		"tag_key": "20", "tag_stream": "23", "label": hex(b"Yugen/spBCS/B/v1"),
		"salt": hex(&salt),
		"statement": hex(&leaf.id.bytes()),
		"n_verifier_messages": n_msg, "longest_stream_bytes": l_max, "absorbed_bytes": absorbed,
		"events": list,
	});
	println!("SPBCS VECTOR: N_msg (verifier messages) {n_msg}, longest stream {l_max} bytes, absorbed {absorbed} bytes, proof {} bytes", proof.len());
	let name = format!(
		"vectors/spbcs-b-{}-{}-{}{}.json",
		yugen_proof_b2::params::FieldId::of_build().bits(),
		format!("{:?}", yugen_proof_b2::params::MerkleHash::of_build()).to_lowercase(),
		stream.to_lowercase(),
		// The `johnson` build proves at its own row (rate 1/8, 111 queries): another vector.
		if cfg!(feature = "johnson") { "-johnson" } else { "" }
	);
	let text = serde_json::to_string_pretty(&doc).unwrap();
	if std::env::var_os("YUGEN_WRITE_VECTORS").is_some() {
		std::fs::write(&name, &text).unwrap();
	} else {
		let stored = std::fs::read_to_string(&name).unwrap_or_else(|_| panic!("{name} is missing: run with YUGEN_WRITE_VECTORS=1"));
		assert_eq!(stored, text, "the transcript changed: {name}");
	}

	// The write-back: the absorption that follows a key begins with the first 32 bytes of the
	// stream that key opens (the stream event carries only the bytes the challenges consumed).
	for window in events.windows(3) {
		if let [Event::Key(_), Event::Absorb(back), Event::Stream(read)] = window {
			let n = read.len().min(32);
			assert_eq!(&back[..n], &read[..n]);
		}
	}
	// A proof under another salt is another transcript, and the salt is bound: changing one
	// salt byte of the proof makes it fail.
	let mut bad = proof.clone();
	bad[5] ^= 1;
	assert!(leaf.verify_words(&words, &bad).is_err());
}
