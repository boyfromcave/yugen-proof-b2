//! Mutation pass: for every constraint group, a witness that the statement refuses (through
//! that group alone) and that the circuit built without the group accepts, at witness level and
//! with a real proof of the mutant circuit.

mod common;

use std::collections::HashMap;

use yugen_proof_b2::{
	cx::{Config, Group},
	native::FALCON_BOUND,
	prove::PlainLeaf,
	statement::{self, Statement},
	witness::{Public, Raw, Witness, fill, fill_unchecked},
};

const BIG_BOUND: u64 = 1 << 40;

struct Case {
	public: Public,
	raw: Raw,
	bound: u64,
}

fn vector(name: &str) -> (Public, Witness) {
	let vectors = common::load("statement");
	let v = vectors.iter().find(|v| v["name"] == name).unwrap();
	(Public::from_json(&v["public"]).unwrap(), Witness::from_json(&v["witness"]).unwrap())
}

fn base(name: &str) -> Case {
	let (public, w) = vector(name);
	let raw = w.raw(&public);
	Case { public, raw, bound: FALCON_BOUND }
}

/// Two dummy spends (so the key is bound to nothing), `h = 0`, and a chosen small `s2`: F4 holds
/// with `s1 = c`, whose norm is far above the bound. With the bound raised this is an accepted
/// instance in which single coefficients can take values no valid signature has.
fn synthetic(s2_at_0: i16, bound: u64) -> Case {
	let (public, mut w) = vector("valid-shape-3");
	assert!(w.spends.iter().all(|s| s.dummy == 1));
	w.h = [0; 512];
	w.s2 = std::array::from_fn(|i| ((i * 7) % 11) as i16 - 5);
	w.s2[0] = s2_at_0;
	let raw = w.raw(&public);
	Case { public, raw, bound }
}

/// A two-dummy instance whose key coefficient `t` (even, in the half that the first transform
/// layer multiplies) is replaced by `low(h[t])` plus `high` in the witness word.
fn key_fault(pick: impl Fn(u16) -> bool, low: impl Fn(u16) -> u16, high: u64) -> Case {
	let (public, w) = vector("valid-shape-3");
	let t = (128..256).map(|i| 2 * i).find(|&t| pick(w.h[t])).unwrap();
	let truth = w.raw(&public);
	let mut changed = w.clone();
	changed.h[t] = low(w.h[t]);
	let mut raw = changed.raw(&public);
	raw.s1 = truth.s1;
	raw.h[t / 2] += high;
	Case { public, raw, bound: FALCON_BOUND }
}

fn lane0(word: u64) -> u64 {
	word & 0xffff_ffff
}

/// The faulty instance of a group, or `None` for the one group shown at gadget level.
fn fault(g: Group) -> Option<Case> {
	let mut c;
	match g {
		Group::Mode => {
			c = base("valid-shape-1");
			c.public.auth_mode = 1;
		}
		Group::DummyBit => {
			c = base("valid-shape-1");
			c.raw.spends[1].dummy = 2;
		}
		Group::PosRange => {
			c = base("valid-shape-1");
			c.raw.spends[0].pos |= 1 << 40;
		}
		Group::DummyValue => {
			// The dummy's value is 1 (its own unused opening recomputed for it); the fee is
			// raised by 1 so that C7 still holds.
			let (mut public, mut w) = vector("valid-shape-0");
			assert_eq!(w.spends[1].dummy, 1);
			w.spends[1].v = 1;
			public.fee += 1;
			c = Case { raw: w.raw(&public), public, bound: FALCON_BOUND };
		}
		Group::NfDummy => {
			c = base("valid-shape-0");
			c.raw.spends[1].dx[0] ^= 1;
		}
		Group::NfReal => {
			c = base("valid-shape-1");
			c.public.nf[1][0] ^= 1;
		}
		Group::PathChild => {
			// Another digit of pos at level 5, same nodes: the selected slot holds a sibling.
			c = base("valid-shape-1");
			c.raw.spends[0].pos ^= 1 << 8;
		}
		Group::Root => {
			c = base("valid-shape-1");
			c.public.anchor_root[0] ^= 1;
		}
		Group::OutputCm => {
			c = base("valid-shape-1");
			c.public.cm[1][5] ^= 1;
		}
		Group::BalanceLow => {
			c = base("valid-shape-1");
			c.public.fee += 1;
		}
		Group::BalanceCarry => {
			// The right side grows by 2^64: equal modulo 2^64, different as integers.
			c = base("valid-shape-1");
			c.public.fee += 1 << 63;
			c.public.vb_out += 1 << 63;
		}
		Group::HWidth => {
			// h written as (h - 8) + 6 * 2^14 = h + 8 q: bits above 14 set, the low 14 bits pass
			// the comparison with 12288, and the transform sees a value congruent to h. The key
			// encoding takes the low 14 bits, so the (unused) openings of the dummies are
			// computed for h - 8; s1 is the one of the true key.
			c = key_fault(|h| h >= 8, |h| h - 8, 6 << 14);
		}
		Group::HMax => {
			c = key_fault(|h| h < 4095, |h| h + 12289, 0);
		}
		Group::S2Width => {
			c = synthetic(1, BIG_BOUND);
			assert!(lane0(c.raw.s2[0]) >= 3);
			c.raw.s2[0] += 24576 - 2;
		}
		Group::S2Min => {
			c = synthetic(-2048, BIG_BOUND);
			assert_eq!(lane0(c.raw.s2[0]), 0);
		}
		Group::S1Width => {
			c = synthetic(1, BIG_BOUND);
			c.raw.s1[0] += 20479;
		}
		Group::HtpCount => return None,
		Group::Product => {
			// One coefficient of s1 moved by one, towards zero so that the norm does not grow.
			c = base("valid-shape-3");
			if lane0(c.raw.s1[0]) > 6144 { c.raw.s1[0] -= 1 } else { c.raw.s1[0] += 1 }
		}
		Group::Norm => {
			c = synthetic(1, FALCON_BOUND);
		}
	}
	Some(c)
}

#[test]
fn every_constraint_group_is_live() {
	let mut reals: HashMap<u64, Statement> = HashMap::new();
	for bound in [FALCON_BOUND, BIG_BOUND] {
		reals.insert(bound, statement::build_with(Config { skip: None, norm_bound: bound }));
	}
	// The synthetic instance is accepted when the bound is raised: its faults are single faults.
	let ok = synthetic(1, BIG_BOUND);
	fill(&reals[&BIG_BOUND], &ok.public, &ok.raw).expect("synthetic instance under the raised bound");

	let mut shown = Vec::new();
	for &g in Group::ALL {
		let Some(case) = fault(g) else {
			// HtpCount needs 169 rejected draws, which no nonce is known to give (2^-178): it is
			// shown on the compaction gadget with chosen draws, in tests/falcon.rs.
			assert_eq!(g, Group::HtpCount);
			continue;
		};
		// The statement refuses, and through this group only.
		let real = &reals[&case.bound];
		let err = fill(real, &case.public, &case.raw).expect_err(&format!("{g:?}: statement accepts the faulty witness"));
		let msg = err.0.join("\n");
		assert!(msg.contains(&format!(".{g:?}:")), "{g:?}: refused for another reason: {msg}");
		for &other in Group::ALL {
			assert!(other == g || !msg.contains(&format!(".{other:?}:")), "{g:?}: {other:?} also fails: {msg}");
		}
		// The mutant accepts: witness level, then a proof that verifies.
		let mutant = statement::build_with(Config { skip: Some(g), norm_bound: case.bound });
		let (values, verdict) = fill_unchecked(&mutant, &case.public, &case.raw);
		verdict.unwrap_or_else(|e| panic!("{g:?}: mutant refuses: {e:?}"));
		let leaf = PlainLeaf::setup("mutant", mutant.circuit.constraint_system(), yugen_proof_b2::params::Row::build_rates().0);
		let proof = leaf.prove(&values);
		let words: Vec<_> = case.public.words().into_iter().map(binius_core::word::Word::from_u64).collect();
		leaf.verify_words(&words, &proof).unwrap_or_else(|e| panic!("{g:?}: mutant proof: {e:?}"));
		shown.push(g);
	}
	println!("groups live: {} of {}: {shown:?}", shown.len(), Group::ALL.len());
	assert_eq!(shown.len(), Group::ALL.len() - 1);
}
