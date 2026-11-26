//! Mutation pass of the mode-1 circuit: for every constraint group it has (the five of mode 1
//! and the mode-1 forms of the thirteen shared with mode 0), a witness that the statement
//! refuses through that group alone and that the circuit built without the group accepts, at
//! witness level and with a real proof of the mutant circuit. Then the two gadgets that have no
//! group of their own: the 256-bit comparison and the direction bits of the registry path.

mod common;

use binius_core::word::Word;
use binius_frontend::CircuitBuilder;
use yugen_proof_b2::{
	cx::Group,
	native::H32,
	native1::{self as nat1, REG_DEPTH},
	prove::PlainLeaf,
	statement1::{self, Group1, SHARED_GROUPS, Skip, be_limbs, lt_limbs},
	witness::Public,
	witness1::{Raw1, Witness1, fill1, fill1_unchecked},
};

struct Case {
	public: Public,
	raw: Raw1,
}

fn vector(name: &str) -> (Public, Witness1) {
	let vectors = common::load("statement");
	let v = vectors.iter().find(|v| v["name"] == name).unwrap();
	(Public::from_json(&v["public"]).unwrap(), Witness1::from_json(&v["witness"]).unwrap())
}

/// Spend 1 real, spend 2 dummy.
const NOTE_DUMMY: &str = "recovery-valid-note-and-dummy";
/// Spend 1 dummy, spend 2 real.
const DUMMY_NOTE: &str = "recovery-valid-dummy-and-note";

fn base(name: &str) -> Case {
	let (public, w) = vector(name);
	Case { raw: w.raw(), public }
}

/// An instance built from a changed witness: the public inputs are the ones it opens.
fn rebuilt(name: &str, change: impl FnOnce(&mut Witness1)) -> (Case, Witness1) {
	let (public, mut w) = vector(name);
	change(&mut w);
	let public = w.public_for(&public);
	(Case { raw: w.raw(), public }, w)
}

fn all_groups() -> Vec<Skip> {
	SHARED_GROUPS.iter().map(|&g| Skip::Shared(g)).chain(Group1::ALL.iter().map(|&g| Skip::Mode1(g))).collect()
}

fn name_of(s: Skip) -> String {
	match s {
		Skip::Shared(g) => format!("{g:?}"),
		Skip::Mode1(g) => format!("{g:?}"),
	}
}

/// The faulty instance of a group and the label the native evaluation gives it (`None` where
/// the fault is in the witness words and has no form in the decoded witness).
fn fault(g: Skip) -> (Case, Option<&'static str>) {
	let (w0_public, w0) = vector(NOTE_DUMMY);
	assert_eq!((w0.spends[0].base.dummy, w0.spends[1].base.dummy), (0, 1));
	let (_, w1) = vector(DUMMY_NOTE);
	assert_eq!((w1.spends[0].base.dummy, w1.spends[1].base.dummy), (1, 0));
	let mut c;
	let label;
	match g {
		Skip::Shared(Group::Mode) => {
			c = base(NOTE_DUMMY);
			c.public.auth_mode = 0;
			label = Some("C1");
		}
		Skip::Shared(Group::DummyBit) => {
			// 2 reads as "real" in both conditions (bit 0 is clear), so nothing else fails.
			c = base(NOTE_DUMMY);
			c.raw.spends[0].base.dummy = 2;
			label = Some("C1");
		}
		Skip::Shared(Group::PosRange) => {
			c = base(NOTE_DUMMY);
			c.raw.spends[0].base.pos |= 1 << 40;
			label = Some("C2");
		}
		Skip::Shared(Group::DummyValue) => {
			// The dummy's value is 1; the fee is raised by 1 so that C7 still holds.
			let (mut public, mut w) = (w0_public.clone(), w0.clone());
			w.spends[1].base.v = 1;
			public.fee += 1;
			c = Case { raw: w.raw(), public };
			label = Some("C3.2");
		}
		Skip::Shared(Group::NfDummy) => {
			c = base(NOTE_DUMMY);
			c.raw.spends[1].base.dx[0] ^= 1;
			label = Some("C3.2");
		}
		Skip::Shared(Group::NfReal) => {
			// The nullifier of spend 2, which no output reads.
			c = base(DUMMY_NOTE);
			c.public.nf[1][0] ^= 1;
			label = Some("C4.2");
		}
		Skip::Shared(Group::PathChild) => {
			// Another digit of pos at level 5, same nodes: the selected slot holds a sibling.
			c = base(NOTE_DUMMY);
			c.raw.spends[0].base.pos ^= 1 << 8;
			label = None;
		}
		Skip::Shared(Group::Root) => {
			c = base(NOTE_DUMMY);
			c.public.anchor_root[0] ^= 1;
			label = Some("C5.1");
		}
		Skip::Shared(Group::OutputCm) => {
			c = base(NOTE_DUMMY);
			c.public.cm[1][5] ^= 1;
			label = Some("C6.2");
		}
		Skip::Shared(Group::BalanceLow) => {
			c = base(NOTE_DUMMY);
			c.public.fee += 1;
			label = Some("C7");
		}
		Skip::Shared(Group::BalanceCarry) => {
			// The right side grows by 2^64: equal modulo 2^64, different as integers.
			c = base(NOTE_DUMMY);
			c.public.fee += 1 << 63;
			c.public.vb_out += 1 << 63;
			label = Some("C7");
		}
		Skip::Shared(Group::HWidth) => {
			// Bit 15 of the first coefficient of a word: the key encoding drops it (it falls
			// in the byte that the packing discards) and the comparison with 12288 looks at
			// bit 14 of h + 4095, so the opening of the real spend is unchanged.
			c = base(NOTE_DUMMY);
			c.raw.h[0] |= 1 << 15;
			label = None;
		}
		Skip::Shared(Group::HMax) => {
			// A real note made for the non-canonical encoding h[t] + q of the same key: its
			// opening, nullifier and path are those of that encoding, so C8 alone refuses it.
			let t = (0..512).find(|&t| w0.h[t] < 4095).unwrap();
			c = rebuilt(NOTE_DUMMY, |w| w.h[t] += 12289).0;
			label = Some("C8");
		}
		Skip::Shared(other) => panic!("{other:?} is not a group of the mode-1 circuit"),
		Skip::Mode1(Group1::RPosRange) => {
			c = base(NOTE_DUMMY);
			c.raw.spends[0].rpos |= 1 << 40;
			label = Some("C2");
		}
		Skip::Mode1(Group1::RecoveryKey) => {
			// Another recovery key under the same rkh. Its tag is another one too, and still
			// inside the range leaf (0, 2^256 - 1) of the vector.
			assert_eq!((w0.spends[0].lo, w0.spends[0].hi), ([0u8; 32], [0xffu8; 32]));
			let (public, mut w) = (w0_public.clone(), w0.clone());
			w.spends[0].rk[0] ^= 1;
			c = Case { raw: w.raw(), public };
			label = Some("C10.1");
		}
		Skip::Mode1(Group1::RegLow) => {
			// The registry holds the range leaf (t, hi): lo = t is not below t.
			let tag = w0.derive(0).tag;
			c = rebuilt(NOTE_DUMMY, |w| w.spends[0].lo = tag).0;
			label = Some("C11.1");
		}
		Skip::Mode1(Group1::RegHigh) => {
			let tag = w0.derive(0).tag;
			c = rebuilt(NOTE_DUMMY, |w| w.spends[0].hi = tag).0;
			label = Some("C11.1");
		}
		Skip::Mode1(Group1::RegRoot) => {
			c = base(NOTE_DUMMY);
			c.public.reg_root[0] ^= 1;
			label = Some("C11.1");
		}
	}
	(c, label)
}

#[test]
fn every_mode1_constraint_group_is_live() {
	let real = statement1::build(None);
	let groups = all_groups();
	assert_eq!(groups.len(), 18);
	let names: Vec<String> = groups.iter().map(|&g| name_of(g)).collect();
	let mut shown = Vec::new();
	for &g in &groups {
		let me = name_of(g);
		let (case, _) = fault(g);
		// The statement refuses, and through this group only.
		let err = fill1(&real, &case.public, &case.raw).expect_err(&format!("{me}: statement accepts the faulty witness"));
		let msg = err.0.join("\n");
		assert!(msg.contains(&format!(".{me}:")), "{me}: refused for another reason: {msg}");
		for other in &names {
			assert!(*other == me || !msg.contains(&format!(".{other}:")), "{me}: {other} also fails: {msg}");
		}
		// The mutant accepts: witness level, then a proof that verifies.
		let mutant = statement1::build(Some(g));
		let (values, verdict) = fill1_unchecked(&mutant, &case.public, &case.raw);
		verdict.unwrap_or_else(|e| panic!("{me}: mutant refuses: {e:?}"));
		let leaf = PlainLeaf::setup("mutant1", mutant.circuit.constraint_system(), yugen_proof_b2::params::Row::build_rates().0);
		let proof = leaf.prove(&values);
		let words: Vec<_> = case.public.words().into_iter().map(Word::from_u64).collect();
		leaf.verify_words(&words, &proof).unwrap_or_else(|e| panic!("{me}: mutant proof: {e:?}"));
		shown.push(me);
	}
	println!("mode-1 groups live: {} of {}: {shown:?}", shown.len(), groups.len());
	assert_eq!(shown.len(), 18);
}

/// The faults above, where they have a form in the decoded witness, are refused by the native
/// evaluation under the label of the constraint the group belongs to.
#[test]
fn faults_carry_the_label_of_their_constraint() {
	let (p0, w0) = vector(NOTE_DUMMY);
	let (p1, w1) = vector(DUMMY_NOTE);
	let tag = w0.derive(0).tag;
	let t = (0..512).find(|&t| w0.h[t] < 4095).unwrap();
	let with = |w: &Witness1, f: &dyn Fn(&mut Witness1)| {
		let mut w = w.clone();
		f(&mut w);
		w
	};
	let on = |p: &Public, f: &dyn Fn(&mut Public)| {
		let mut p = p.clone();
		f(&mut p);
		p
	};
	let reopened = |w: Witness1| (w.public_for(&p0), w);
	let cases: Vec<(&str, Public, Witness1, &str)> = vec![
		("Mode", on(&p0, &|p| p.auth_mode = 0), w0.clone(), "C1"),
		("DummyBit", p0.clone(), with(&w0, &|w| w.spends[0].base.dummy = 2), "C1"),
		("PosRange", p0.clone(), with(&w0, &|w| w.spends[0].base.pos |= 1 << 40), "C2"),
		("RPosRange", p0.clone(), with(&w0, &|w| w.spends[0].rpos |= 1 << 40), "C2"),
		("DummyValue", on(&p0, &|p| p.fee += 1), with(&w0, &|w| w.spends[1].base.v = 1), "C3.2"),
		("NfDummy", p0.clone(), with(&w0, &|w| w.spends[1].base.dx[0] ^= 1), "C3.2"),
		("NfReal", on(&p1, &|p| p.nf[1][0] ^= 1), w1.clone(), "C4.2"),
		("Root", on(&p0, &|p| p.anchor_root[0] ^= 1), w0.clone(), "C5.1"),
		("OutputCm", on(&p0, &|p| p.cm[1][5] ^= 1), w0.clone(), "C6.2"),
		("BalanceLow", on(&p0, &|p| p.fee += 1), w0.clone(), "C7"),
		("BalanceCarry", on(&p0, &|p| { p.fee += 1 << 63; p.vb_out += 1 << 63 }), w0.clone(), "C7"),
		("RecoveryKey", p0.clone(), with(&w0, &|w| w.spends[0].rk[0] ^= 1), "C10.1"),
		("RegRoot", on(&p0, &|p| p.reg_root[0] ^= 1), w0.clone(), "C11.1"),
	];
	for (name, p, w, label) in cases {
		assert_eq!(w.check(&p), Err(label.to_string()), "{name}");
	}
	for (name, (p, w), label) in [
		("HMax", reopened(with(&w0, &|w| w.h[t] += 12289)), "C8"),
		("RegLow", reopened(with(&w0, &|w| w.spends[0].lo = tag)), "C11.1"),
		("RegHigh", reopened(with(&w0, &|w| w.spends[0].hi = tag)), "C11.1"),
	] {
		assert_eq!(w.check(&p), Err(label.to_string()), "{name}");
	}
}

/// The comparison of C11 against the native one: strict, and big-endian over all 32 bytes.
#[test]
fn registry_comparison_is_strict_and_big_endian() {
	let b = CircuitBuilder::new();
	let x: [_; 4] = std::array::from_fn(|_| b.add_witness());
	let y: [_; 4] = std::array::from_fn(|_| b.add_witness());
	let verdict = b.add_inout();
	b.assert_eq("lt", lt_limbs(&b, &be_limbs(&b, &x), &be_limbs(&b, &y)), verdict);
	let circuit = b.build();
	let holds = |xv: &H32, yv: &H32, claim: u64| {
		let mut f = circuit.new_witness_filler();
		for k in 0..4 {
			f[x[k]] = Word::from_u64(u64::from_le_bytes(xv[8 * k..][..8].try_into().unwrap()));
			f[y[k]] = Word::from_u64(u64::from_le_bytes(yv[8 * k..][..8].try_into().unwrap()));
		}
		f[verdict] = Word::from_u64(claim);
		circuit.populate_wire_witness(&mut f).is_ok()
	};
	let mut pairs: Vec<(H32, H32)> = vec![([0; 32], [0; 32]), ([0xff; 32], [0xff; 32]), ([0; 32], [0xff; 32])];
	let mut seed = [7u8; 32];
	for i in 0..32 {
		seed = yugen_proof_b2::native::framed(0x7f, &seed);
		// Equal up to byte i, x smaller at byte i, and every later byte against the verdict.
		let (mut lo, mut hi) = (seed, seed);
		lo[i] = seed[i] & 0x7f;
		hi[i] = lo[i] + 1;
		for k in i + 1..32 {
			lo[k] = 0xff;
			hi[k] = 0x00;
		}
		pairs.push((lo, hi));
		// One apart in the last place of a prefix, random tails.
		let (mut a, mut c) = (seed, yugen_proof_b2::native::framed(0x7e, &seed));
		c[..i].copy_from_slice(&a[..i]);
		a[i] = 0x10;
		c[i] = 0x11;
		pairs.push((a, c));
		pairs.push((seed, seed));
	}
	let mut n = 0;
	for (p, q) in pairs {
		for (xv, yv) in [(p, q), (q, p)] {
			let truth = nat1::lt_be(&xv, &yv) as u64;
			assert!(holds(&xv, &yv, truth), "true verdict refused");
			assert!(!holds(&xv, &yv, truth ^ 1), "false verdict accepted");
			n += 1;
		}
	}
	println!("comparisons checked both ways: {n}");
}

/// Every level of the registry path reads its own bit of `rpos`: instances at chosen positions
/// are accepted, and each with one bit of `rpos` flipped is refused through `RegRoot` alone.
#[test]
fn registry_path_reads_every_bit_of_rpos() {
	let st = statement1::build(None);
	let mut n = 0;
	for rpos in [0u64, (1 << 40) - 1, 0x55_5555_5555, 0xaa_aaaa_aaaa, 0x12_3456_789a] {
		let (case, w) = rebuilt(NOTE_DUMMY, |w| {
			w.spends[0].rpos = rpos;
			let mut x = [rpos as u8; 32];
			for l in 0..REG_DEPTH {
				x = yugen_proof_b2::native::framed(0x7d, &x);
				w.spends[0].rpath[l] = x;
			}
		});
		assert_eq!(w.check(&case.public), Ok(()));
		fill1(&st, &case.public, &case.raw).unwrap_or_else(|e| panic!("rpos {rpos:#x}: {e:?}"));
		for bit in 0..REG_DEPTH {
			let mut raw = case.raw.clone();
			raw.spends[0].rpos ^= 1 << bit;
			let err = fill1(&st, &case.public, &raw).expect_err("another position accepted");
			let msg = err.0.join("\n");
			assert!(msg.contains(".RegRoot:"), "{msg}");
			for other in all_groups().into_iter().map(name_of).filter(|o| o != "RegRoot") {
				assert!(!msg.contains(&format!(".{other}:")), "bit {bit}: {other} also fails: {msg}");
			}
			n += 1;
		}
	}
	println!("positions with one bit flipped, refused through RegRoot alone: {n}");
}
