//! Light tests of the library node verifier (no plan, no proof: those need the heavy slot,
//! `bench/b2verify-20261124.sh`).
use yugen_proof_b2::nodeverify::{Kind, Plan};

#[test]
fn kinds_parse() {
	assert_eq!(Kind::parse("t0"), Some(Kind::Top0));
	assert_eq!(Kind::parse("t"), Some(Kind::Top));
	assert_eq!(Kind::parse("i"), Some(Kind::Internal));
	assert_eq!(Kind::parse("i0"), Some(Kind::Internal0));
	assert_eq!(Kind::parse("x"), None);
	assert_eq!(Kind::ALL.map(|k| k as usize), [0, 1, 2, 3]);
}

#[test]
fn missing_plan_is_an_error() {
	assert!(Plan::load("/nonexistent-plan-dir", 2, 0).is_err());
}
