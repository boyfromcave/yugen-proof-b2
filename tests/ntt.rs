//! The transform schedule against a second definition, and the lazy arithmetic against exact
//! residues, on real circuit evaluations.

use binius_core::word::Word;
use binius_frontend::{CircuitBuilder, CircuitStat, Wire};
use yugen_proof_b2::{
	lazy::{Lz, Q, pow_mod_q},
	native::negacyclic_mul,
	ntt::{self, N},
};

#[test]
fn schedule_is_the_crt_map() {
	let psi = ntt::psi();
	assert_eq!(pow_mod_q(psi, 512), Q - 1);
	let roots = ntt::roots();
	let mut seen = std::collections::HashSet::new();
	for &r in &roots {
		assert_eq!(pow_mod_q(r, 512), Q - 1, "root of x^512 + 1");
		assert!(seen.insert(r), "roots are distinct");
	}
	// Outputs are Horner evaluations at the roots.
	let mut x = 0x9e3779b97f4a7c15u64;
	let mut rnd = || {
		x ^= x << 13;
		x ^= x >> 7;
		x ^= x << 17;
		x % Q
	};
	let f: [u64; N] = std::array::from_fn(|_| rnd());
	let g: [u64; N] = std::array::from_fn(|_| rnd());
	let (ff, gg) = (ntt::ntt_ref(&f), ntt::ntt_ref(&g));
	for p in 0..N {
		let horner = f.iter().rev().fold(0, |acc, &c| (acc * roots[p] + c) % Q);
		assert_eq!(ff[p], horner);
	}
	// Pointwise product is the schoolbook negacyclic product.
	let prod = negacyclic_mul(&f.map(|v| v as i64), &g.map(|v| v as i64));
	let pp = ntt::ntt_ref(&prod);
	for p in 0..N {
		assert_eq!(pp[p], ff[p] * gg[p] % Q);
	}
}

fn run_circuit(in_max: u64, off: u64, inputs: &[[u64; N]]) -> (usize, usize) {
	let b = CircuitBuilder::new();
	let plan = ntt::plan(77827);
	let ins: Vec<Wire> = (0..N / 2).map(|_| b.add_inout()).collect();
	let lz: Vec<Lz> = ins.iter().map(|&w| Lz::input(w, in_max, off)).collect();
	let out = ntt::ntt_circuit(&b, &lz, &plan);
	for o in &out {
		b.force_commit(o.w);
	}
	let circuit = b.build();
	let stat = CircuitStat::collect(&circuit);
	for vals in inputs {
		let mut f = circuit.new_witness_filler();
		for (w, v) in ins.iter().zip(ntt::pack(vals)) {
			f[*w] = Word::from_u64(v);
		}
		circuit.populate_wire_witness(&mut f).unwrap();
		let truth = ntt::ntt_ref(&vals.map(|v| (v + Q * 8 - off) % Q));
		for (i, o) in out.iter().enumerate() {
			let w = f[o.w].as_u64();
			for lane in 0..2 {
				let v = (w >> (32 * lane)) & 0xffff_ffff;
				assert!(v <= o.max, "bound");
				assert_eq!(o.scale, 1);
				assert_eq!(v % Q, (truth[2 * i + lane] + o.off[lane]) % Q, "word {i} lane {lane}");
			}
		}
	}
	(stat.n_and_constraints, stat.n_zero_constraints)
}

#[test]
fn circuit_transform_is_congruent_to_the_reference() {
	let mut x = 0x243f6a8885a308d3u64;
	let mut rnd = |m: u64| {
		x ^= x << 13;
		x ^= x >> 7;
		x ^= x << 17;
		x % (m + 1)
	};
	for (in_max, off) in [(12288u64, 0u64), (4095, 2048), (77827, 10239)] {
		let mut cases: Vec<[u64; N]> = vec![[0; N], [in_max; N]];
		cases.push(std::array::from_fn(|i| if i % 2 == 0 { in_max } else { 0 }));
		cases.push(std::array::from_fn(|i| if i % 3 == 0 { 0 } else { in_max }));
		for _ in 0..6 {
			cases.push(std::array::from_fn(|_| rnd(in_max)));
		}
		let (n_and, n_zero) = run_circuit(in_max, off, &cases);
		println!("ntt in_max {in_max}: AND {n_and} ZERO {n_zero}");
	}
	let plan = ntt::plan(77827);
	let terms: usize = plan.mults.iter().flatten().map(|m| m.terms.len()).sum();
	let n: usize = plan.mults.iter().map(|l| l.len()).sum();
	println!("plan: {n} twiddles, mean terms {:.2}, bounds {:?}", terms as f64 / n as f64, plan.bounds);
	for (l, row) in plan.mults.iter().enumerate() {
		let t: usize = row.iter().map(|m| m.terms.len()).sum();
		println!("layer {l}: blocks {} mean terms {:.2}", row.len(), t as f64 / row.len() as f64);
	}
}
