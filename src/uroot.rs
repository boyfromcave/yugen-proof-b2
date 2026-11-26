//! The one merge shape's slot and the native final verifier of a root (section 17.2).
//!
//! Moved from `examples/recbench.rs` into the library (guest-equivalence review G-1,
//! `yugen-proofs/docs/b-guest-equivalence-review.md`): the merge slot's circuit (the kind flag
//! `f`, its range check, the choice of `K0` or `KM` for the child's statement identifier) and
//! the checks a final verifier makes of a root after the root's transcript. The example calls
//! these; `tests/uroot.rs` covers them.

use std::rc::Rc;

use binius_core::{constraint_system::ValueVec, word::Word};
use binius_frontend::{CircuitBuilder, Wire};
use binius_field::Field;
use binius_hash::StdHashSuite;
use binius_verifier::config::B128;

use crate::{
	batch::{Claim, Family},
	bvirt::{self, Accept},
	node::{UNIFORM_K0, UNIFORM_KI, UNIFORM_KI0, UNIFORM_KM, Uniform},
};

/// The circuit name in the statement identifier of every mode-0 node of the one merge shape:
/// the kinds differ in the verifying-key digest that follows it. [`node_name`] gives the name
/// of another mode.
pub const NODE_NAME: &str = "bundle/node/mode0";

/// The circuit name in the statement identifier of a node of mode byte `auth_mode` (0 to 3:
/// scheme 1 modes 0 and 1, scheme 2 modes 2 and 3, SPEC-150). Named by mode since the
/// statement-id decision of `yugen-proofs/docs/ab-statement-equivalence.md` (2026-11-20): the
/// modes were already separated by the key digest (the mode is a circuit constant), and are now
/// separated by the name too. Mode 0's name is unchanged.
pub fn node_name(auth_mode: u8) -> &'static str {
	match auth_mode {
		0 => NODE_NAME,
		1 => "bundle/node/mode1",
		2 => "bundle/node/mode2",
		3 => "bundle/node/mode3",
		_ => panic!("no node circuit for mode byte {auth_mode}"),
	}
}

/// The statement identifier of a mode-0 node of the one merge shape under the key digest `key`.
pub fn statement_id(key: [u8; 32], rate: usize) -> Vec<u8> {
	statement_id_mode(0, key, rate)
}

/// [`statement_id`] for a node of mode byte `auth_mode`.
pub fn statement_id_mode(auth_mode: u8, key: [u8; 32], rate: usize) -> Vec<u8> {
	crate::prove::StatementId::from_digest(node_name(auth_mode), key, rate).bytes()
}

/// The kind subcircuit of the merge slot: a public flag word `f`, refused unless it is 0 or 1,
/// and the four key-digest wires of the child's identifier asserted equal to the child's own
/// `KM` (`f = 1`) or `K0` (`f = 0`) public words. Returns `f`.
pub fn kind_choice(b: &CircuitBuilder, public: &[Wire], digest: &[Wire; 4]) -> Wire {
	kind_choice_for(b, public, digest, Accept::Published)
}

/// The kind subcircuit for a slot accepting `accept` (parameters 21.1, P3): `Published`
/// takes `K0` (`f = 0`) or `KM` (`f = 1`) of the child's public words, `Internal` takes `KI`
/// (`f = 2`). Returns `f`.
pub fn kind_choice_for(b: &CircuitBuilder, public: &[Wire], digest: &[Wire; 4], accept: Accept) -> Wire {
	let f = b.add_inout();
	let key = |at: usize| -> [Wire; 4] { std::array::from_fn(|i| public[at + i]) };
	bvirt::slot_kind(b, f, &key(UNIFORM_K0), &key(UNIFORM_KM), &key(UNIFORM_KI), &key(UNIFORM_KI0), digest, accept);
	f
}

/// The merge slot as recorded: the verifier of a node proof of either kind, with query groups.
pub struct USlot {
	pub recorded: binius_recursion::Recorded,
	pub grouped: crate::groups::GroupedSlot,
	pub slot: binius_recursion::PlainSlot,
	pub residue_cs: binius_core::constraint_system::ConstraintSystem,
	pub group_cs: binius_core::constraint_system::ConstraintSystem,
	/// The residue's public wires of the child's public words, the kind flag, and the four
	/// private wires of the identifier's key digest.
	pub public: Vec<Wire>,
	pub f: Wire,
	pub digest: [Wire; 4],
	pub unit: usize,
}

/// Records the merge slot against `verifier` (a system of the stated sizes and constants; the
/// wiring is deferred, so nothing else of the system is read), with query groups of `unit`.
/// The statement identifier's key digest is on wires: `KM` of the child's public words when
/// `f = 1`, `K0` when `f = 0`.
pub fn record(verifier: &binius_verifier::Verifier<StdHashSuite>, rate: usize, unit: usize) -> USlot {
	record_for(verifier, rate, unit, Accept::Published)
}

/// [`record`] for a slot accepting `accept`: a top node's slots take `Accept::Internal`.
pub fn record_for(verifier: &binius_verifier::Verifier<StdHashSuite>, rate: usize, unit: usize, accept: Accept) -> USlot {
	record_for_mode(verifier, rate, unit, accept, 0)
}

/// [`record_for`] for the node circuits of mode byte `auth_mode`: the child's statement
/// identifier carries [`node_name`] of that mode.
pub fn record_for_mode(verifier: &binius_verifier::Verifier<StdHashSuite>, rate: usize, unit: usize, accept: Accept, auth_mode: u8) -> USlot {
	use binius_recursion::StatementPart;
	let row = crate::params::Row::of_build(rate);
	let shared = Rc::new(binius_recursion::Shared::new());
	let digest: [Wire; 4] = std::array::from_fn(|_| shared.builder().add_witness());
	let template = statement_id_mode(auth_mode, [0u8; 32], rate);
	let at = template.len() - 1 - row.bytes().len() - 32;
	assert!(template[at..at + 32].iter().all(|&b| b == 0));
	let parts = [
		StatementPart::Const(&template[..at]),
		StatementPart::Le64(digest[0]),
		StatementPart::Le64(digest[1]),
		StatementPart::Le64(digest[2]),
		StatementPart::Le64(digest[3]),
		StatementPart::Const(&template[at + 32..]),
	];
	binius_iop::basefold::channel::opening_census::take();
	let mut recording = binius_recursion::PlainRecording::record_with_parts(Rc::clone(&shared), verifier, Some(&parts), Some(unit)).unwrap();
	let census = binius_iop::basefold::channel::opening_census::take();
	assert!(census.len() == 1 && census[0].0 == 1, "one opening a recorded node verification");
	let groups = recording.take_query_groups().expect("the query phase is recorded as groups");
	let statement = recording.statement_wires();
	let public = {
		let b = shared.builder().subcircuit("statement");
		statement
			.iter()
			.enumerate()
			.map(|(i, &word)| {
				let public = b.add_inout();
				b.assert_eq(format!("{i}"), word, public);
				public
			})
			.collect::<Vec<_>>()
	};
	drop(shared);
	let (slot, shared) = recording.finish();
	let f = kind_choice_for(&shared.builder().subcircuit("kind"), &public, &digest, accept);
	let recorded = binius_recursion::build_shared(shared);
	let residue_cs = recorded.circuit.constraint_system().clone();
	let group_cs = groups.recorded.circuit.constraint_system().clone();
	let grouped = crate::groups::GroupedSlot::new(&recorded.circuit, groups);
	USlot { recorded, grouped, slot, residue_cs, group_cs, public, f, digest, unit }
}

impl USlot {
	/// The slot's values on a child proof of kind `f` under the identifier `id`.
	pub fn fill(&self, verifier: &binius_verifier::Verifier<StdHashSuite>, id: &[u8], inout: &[Word], proof: Vec<u8>, f: u64) -> Result<ValueVec, binius_recursion::Error> {
		let mut filler = self.recorded.circuit.new_witness_filler();
		for (&wire, &word) in self.public.iter().zip(inout) {
			filler[wire] = word;
		}
		filler[self.f] = Word::from_u64(f);
		let from = match f {
			1 => UNIFORM_KM,
			2 => UNIFORM_KI,
			3 => UNIFORM_KI0,
			_ => UNIFORM_K0,
		};
		for i in 0..4 {
			filler[self.digest[i]] = inout[from + i];
		}
		let kept = self.slot.fill_groups(verifier, Some(id), &self.recorded.inputs, &mut filler, inout, proof, self.unit)?;
		self.recorded.circuit.populate_wire_witness(&mut filler).map_err(binius_recursion::Error::Unsatisfied)?;
		self.grouped.values(filler, &kept)
	}
}

/// What a final verifier reads besides the root's proof: the real keys as words, the leaf
/// circuit's wiring and the three wrapper families, and the four node kinds' wiring (`W_k`,
/// the stacked place's parts; a kind no root below can reach may be absent).
pub struct RootRule<'a> {
	pub key0: [Word; 4],
	pub key_m: [Word; 4],
	/// `KI`, the internal circuit's key (parameters 21.1).
	pub key_i: [Word; 4],
	/// `KI0`, the internal-0 circuit's key (parameters 23).
	pub key_i0: [Word; 4],
	pub leaf_wiring: &'a dyn Fn(&[B128]) -> B128,
	pub leaf_families: &'a [Family],
	pub level0_wiring: &'a dyn Fn(&[B128]) -> B128,
	pub merge_wiring: Option<&'a dyn Fn(&[B128]) -> B128>,
	pub internal_wiring: Option<&'a dyn Fn(&[B128]) -> B128>,
	pub internal0_wiring: Option<&'a dyn Fn(&[B128]) -> B128>,
	/// `W*` at a point (`r | s`) in one evaluator (`phased::Stacked`, parameters 26): when set,
	/// the folded claim is checked by it, the same value as the four kinds' evaluators under
	/// `fold::evaluate`, with tables the kinds share read once.
	pub folded_wiring: Option<&'a dyn Fn(&[B128]) -> B128>,
}

/// The checks of a root's public words after its transcript has verified (the root's own
/// wiring claim, the opening and the empty tape are the transcript's): the four key words equal
/// the real keys; the flag is 0 or 1 (review G-2: a flag word outside `{0, 1}` is refused, not
/// read as 0); the leaf wiring claim and the three wrapper claims hold; where `fW` is set, the
/// one folded wiring claim holds as `W*(r, s) = sum_k eq(s, k) W_k(r)` (parameters 24.1,
/// `fold::evaluate`), each kind's wiring once at one point. A kind whose evaluator the rule
/// lacks is refused unless its factor `eq(s, k)` is zero.
pub fn check_root(uniform: &Uniform, inout: &[Word], rule: &RootRule<'_>) -> Result<(), &'static str> {
	crate::fold::require_challenge256()?;
	let crate::node::Read { k0, km, ki, ki0, fw, claims } = uniform.read(inout)?;
	if k0 != rule.key0 || km != rule.key_m || ki != rule.key_i || ki0 != rule.key_i0 {
		return Err("a key word");
	}
	check_claim(&claims[0], rule.leaf_wiring).map_err(|_| "the leaf wiring claim")?;
	for (claim, family) in claims[1..4].iter().zip(&rule.leaf_families[1..]) {
		if !claim.holds(family) {
			return Err("a leaf claim");
		}
	}
	if fw {
		let missing = std::cell::Cell::new(false);
		let absent = |_: &[B128]| {
			missing.set(true);
			B128::ZERO
		};
		let absent: &dyn Fn(&[B128]) -> B128 = &absent;
		let kinds: [&dyn Fn(&[B128]) -> B128; crate::fold::KINDS] =
			[rule.level0_wiring, rule.merge_wiring.unwrap_or(absent), rule.internal_wiring.unwrap_or(absent), rule.internal0_wiring.unwrap_or(absent)];
		let claim = &claims[4];
		let holds = match rule.folded_wiring {
			Some(star) => claim.weights.len() == 1 && claim.point.len() == uniform.folded().n_vars && claim.weights[0] * star(&claim.point) == claim.value,
			None => crate::fold::holds(claim, &kinds),
		};
		if claim.point.len() != uniform.folded().n_vars || !holds || missing.get() {
			return Err("the folded wiring claim");
		}
	}
	Ok(())
}

fn check_claim(claim: &Claim<B128>, eval: &dyn Fn(&[B128]) -> B128) -> Result<(), ()> {
	if eval(&claim.point) == claim.value { Ok(()) } else { Err(()) }
}
