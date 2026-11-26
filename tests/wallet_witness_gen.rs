//! The stored witness generator (`artefact::WitnessGen`, task L-6) fills the same value vector
//! as the circuit's own filler, and refuses what the filler refuses.

mod common;

use yugen_proof_b2::{
	artefact::{KeyError, WitnessGen, input_values},
	statement,
	witness::{Public, Witness, fill},
};

#[test]
fn the_stored_generator_fills_what_the_circuit_fills() {
	let st = statement::build(None);
	let cs = st.circuit.constraint_system();
	let bytes = WitnessGen::of_statement(&st).to_bytes();
	let digest = WitnessGen::digest(&bytes);
	let generator = WitnessGen::from_bytes(&bytes, &digest).unwrap_or_else(|e| panic!("{e:?}"));

	let mut other = digest;
	other[31] ^= 1;
	assert!(matches!(WitnessGen::from_bytes(&bytes, &other), Err(KeyError::KeyDigest)));

	let mut n = 0;
	for v in common::load("statement") {
		let (Ok(public), Ok(witness)) = (Public::from_json(&v["public"]), Witness::from_json(&v["witness"])) else { continue };
		let raw = witness.raw(&public);
		let inputs = input_values(&public, &raw);
		match (fill(&st, &public, &raw), generator.fill(&inputs, cs)) {
			(Ok(a), Ok(b)) => {
				assert_eq!(a.public(), b.public(), "{}", v["name"]);
				assert_eq!(a.non_public(), b.non_public(), "{}", v["name"]);
				n += 1;
				// One changed input word is refused.
				let mut bad = inputs.clone();
				let last = bad.len() - 1;
				bad[last] ^= 1;
				assert!(generator.fill(&bad, cs).is_err());
			}
			(Err(_), Err(_)) => {}
			(a, b) => panic!("{}: the filler and the stored generator disagree ({} / {})", v["name"], a.is_ok(), b.is_ok()),
		}
	}
	assert!(n >= 1, "at least one valid vector was compared");
}
