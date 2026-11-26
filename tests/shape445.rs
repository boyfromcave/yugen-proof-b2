//! The 4/4/5 tree shape (`shape445`; decision-tree-shape.md section 5): BC-3 takes a child of
//! depth 4 (a merge of depth 5) and refuses depth 5; the merge's depth is `1 + max depth_c` for
//! every child depth.
#![cfg(all(feature = "recursion", not(feature = "shape16")))]

use binius_core::word::Word;
use binius_frontend::{CircuitBuilder, Wire};
use yugen_proof_b2::bundle::{self, ChildCells, Rules, merge_statement_with, native, words_of_digest};

fn holds(depths: &[u8], k: u64, claimed: u8, rules: Rules) -> bool {
	let b = CircuitBuilder::new();
	let children = depths
		.iter()
		.map(|_| ChildCells {
			depth: b.add_witness(),
			count: b.add_witness(),
			content: std::array::from_fn(|_| b.add_witness()),
			attr: std::array::from_fn(|_| b.add_witness()),
			proofs: b.add_witness(),
		})
		.collect::<Vec<_>>();
	let kw = b.add_witness();
	let out: [Wire; 4] = std::array::from_fn(|_| b.add_inout());
	let (d, _) = merge_statement_with(&b, 0, &children, kw, rules);
	for i in 0..4 {
		b.assert_eq(format!("D[{i}]"), out[i], d[i]);
	}
	let circuit = b.build();
	let content = [7u8; 32];
	let digests = depths.iter().map(|&d| native::node(d, 0, 1, &content, &[0; 32], 2)).collect::<Vec<_>>();
	let want = native::merge_digest(claimed, 0, &digests[..k as usize], 1 + 2 * k as u32);
	let mut w = circuit.new_witness_filler();
	for (c, &d) in children.iter().zip(depths) {
		w[c.depth] = Word::from_u64(d.into());
		w[c.count] = Word::from_u64(1);
		for (&x, v) in c.content.iter().zip(words_of_digest(&content)) {
			w[x] = v;
		}
		for &x in &c.attr {
			w[x] = Word::ZERO;
		}
		w[c.proofs] = Word::from_u64(2);
	}
	w[kw] = Word::from_u64(k);
	for (&x, v) in out.iter().zip(words_of_digest(&want)) {
		w[x] = v;
	}
	circuit.populate_wire_witness(&mut w).is_ok()
}

#[test]
fn depth_five_is_the_root_and_no_deeper() {
	assert_eq!((bundle::BUNDLE_LEAVES_MAX, bundle::BUNDLE_ARITY_MAX, bundle::BUNDLE_DEPTH_MAX, bundle::CHILD_DEPTH_MAX), (4, 4, 5, 4));
	let full = Rules::default();
	for d in 0..=4u8 {
		assert!(holds(&[d, 0], 2, d + 1, full), "child depth {d}");
		assert!(holds(&[0, d], 2, d + 1, full), "second child depth {d}");
		assert!(!holds(&[d, 0], 2, d, full) && !holds(&[d, 0], 2, d + 2, full), "only 1 + max at {d}");
	}
	// An unoccupied slot's depth does not count.
	assert!(holds(&[1, 4], 1, 2, full));
	// Depth 5: no satisfying assignment; the mutant without the bound takes it.
	for claimed in 1..=6 {
		assert!(!holds(&[5, 0], 2, claimed, full), "a child of depth 5 claimed {claimed}");
	}
	assert!(holds(&[5, 0], 2, 1, Rules { depth_bound: false, ..full }));
}
