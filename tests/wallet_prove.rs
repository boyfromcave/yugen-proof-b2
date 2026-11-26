mod common;

use std::time::Instant;

use yugen_proof_b2::{
	prove::{PlainLeaf, VerifyError, WALLET_MODE0, ZkLeaf, verify_wallet_plain, verify_wallet_zk},
	statement,
	witness::{Public, Witness, fill},
};

fn rss_mb() -> u64 {
	let out = std::process::Command::new("ps").args(["-o", "rss=", "-p", &std::process::id().to_string()]).output().unwrap();
	String::from_utf8_lossy(&out.stdout).trim().parse::<u64>().unwrap_or(0) / 1024
}

#[test]
fn first_valid_vector_proves_and_verifies_plain_and_zk() {
	let st = statement::build(None);
	let vectors = common::load("statement");
	let v = &vectors[0];
	let public = Public::from_json(&v["public"]).unwrap();
	let witness = Witness::from_json(&v["witness"]).unwrap();
	let values = fill(&st, &public, &witness.raw(&public)).unwrap();
	println!("rss after circuit+witness {} MB", rss_mb());
	let cs = st.circuit.constraint_system();

	let t = Instant::now();
	let plain = PlainLeaf::setup(WALLET_MODE0, cs, yugen_proof_b2::params::Row::build_rates().0);
	println!("plain setup {:.3}s rss {} MB", t.elapsed().as_secs_f64(), rss_mb());
	let t = Instant::now();
	let proof = plain.prove(&values);
	println!("plain prove {:.3}s proof {} B rss {} MB", t.elapsed().as_secs_f64(), proof.len(), rss_mb());
	let t = Instant::now();
	verify_wallet_plain(&plain, 0, &public, &proof).unwrap();
	println!("plain verify {:.2}ms", t.elapsed().as_secs_f64() * 1e3);
	let mut other = public.clone();
	other.fee += 1;
	assert!(matches!(verify_wallet_plain(&plain, 0, &other, &proof), Err(VerifyError::Proof(_))));

	let t = Instant::now();
	let zk = ZkLeaf::setup(WALLET_MODE0, cs, yugen_proof_b2::params::Row::build_rates().0);
	println!("zk setup {:.3}s rss {} MB", t.elapsed().as_secs_f64(), rss_mb());
	let t = Instant::now();
	let proof = zk.prove(&values);
	println!("zk prove {:.3}s proof {} B rss {} MB", t.elapsed().as_secs_f64(), proof.len(), rss_mb());
	let t = Instant::now();
	verify_wallet_zk(&zk, 0, &public, &proof).unwrap();
	println!("zk verify {:.2}ms", t.elapsed().as_secs_f64() * 1e3);
	let mut other = public.clone();
	other.reg_root[0] ^= 1;
	assert!(matches!(verify_wallet_zk(&zk, 0, &other, &proof), Err(VerifyError::Proof(_))));
}
