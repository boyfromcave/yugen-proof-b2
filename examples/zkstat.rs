//! Prints the shape of the zero-knowledge wrapper of the wallet leaf proof.
use yugen_proof_b2::statement;

fn main() {
	let rate: usize = std::env::args().nth(1).map(|s| s.parse().unwrap()).unwrap_or(3);
	let built = statement::build(None);
	let v = yugen_proof_b2::params::Row::of_build(rate).zk_verifier(built.circuit.constraint_system().clone(), false);
	let cs = v.outer_iop_verifier().constraint_system();
	println!(
		"ZKSTAT rate 1/{}: wrapper log_public {} precommit_len {} private_len {} mul_constraints {} mask_dims {:?}",
		1 << rate,
		cs.log_public(),
		cs.precommit_len(),
		cs.private_len(),
		cs.mul_constraints().len(),
		cs.mask_dims()
	);
	let c = v.basefold_compiler();
	println!("ZKSTAT queries {} layouts {:?}", c.fri_params().n_test_queries(), c.layouts());
	println!("ZKSTAT schedule {:?}", c.oracle_schedule());
	println!("ZKSTAT fri arities {:?} log_dim {} ", c.fri_params().fold_arities(), c.fri_params().rs_code().log_dim());
}
