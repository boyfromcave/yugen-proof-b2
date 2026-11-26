//! The verifier of System B node proofs at specification 0.5.1, as library code (moved out of
//! `examples/recbench.rs`, arms `vstep`, `vfinal`; same checks, same proof bytes).
//!
//! A node proof is checked against its kind's verifying system, loaded from a *plan directory*
//! (the files `recbench vplan` writes: `vpad.bin`, `slot.meta`, `slot.*` and `vslot-{t0,t,i}.*`).
//! Nothing here holds prover state.
//!
//! - [`NodeVerifier::verify`]: one node proof of a kind, under its statement identifier
//!   (mode byte, kind key, rate), with its own wiring claim discharged by its kind's shape. The
//!   carried claims (leaf claims, the folded wiring claim) are not discharged: a non-root node's
//!   carried claims are discharged by its parent's slot, and finally at the root.
//! - [`RootVerifier::verify`]: the final verifier of a root (a top node, kind [`Kind::Top`] or
//!   [`Kind::Top0`]): the proof as above, then `uroot::check_root` (the four key words, the leaf
//!   wiring and wrapper claims, the folded wiring claim `W*`).
//!
//! Both also check, when given, the published digest (`D`, the first four public words).

use binius_core::{constraint_system::ConstraintSystem as Cs, word::Word};
use binius_hash::StdHashSuite;
use binius_transcript::VerifierTranscript;
use binius_verifier::config::{B128, StdChallenger};

use crate::{bundle, node, phased::Shape, stamp, wiring};

/// The four node kinds of the 0.5.1 tree, in the order of their wiring places.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
	/// Top-0: the published sub-bundle (proof file `v-t0`).
	Top0 = 0,
	/// Top: the published merge (proof file `v-t`, `v-t<l>`).
	Top = 1,
	/// Internal (`v-iL`, `v-iR`).
	Internal = 2,
	/// Internal-0 (`v-i0L`, `v-i0R`).
	Internal0 = 3,
}

impl Kind {
	pub const ALL: [Kind; 4] = [Kind::Top0, Kind::Top, Kind::Internal, Kind::Internal0];

	pub fn parse(s: &str) -> Option<Kind> {
		match s {
			"t0" | "top0" => Some(Kind::Top0),
			"t" | "top" => Some(Kind::Top),
			"i" | "internal" => Some(Kind::Internal),
			"i0" | "internal0" => Some(Kind::Internal0),
			_ => None,
		}
	}
}

fn read_words(path: &str) -> Result<Vec<Word>, String> {
	let bytes = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
	if bytes.len() % 8 != 0 {
		return Err(format!("{path}: not a whole number of words"));
	}
	Ok(bytes.chunks(8).map(|c| Word::from_u64(u64::from_le_bytes(c.try_into().unwrap()))).collect())
}

/// Public words from a file (little-endian u64 words, as `recbench` writes `.inout`).
pub fn read_inout(path: &str) -> Result<Vec<Word>, String> {
	read_words(path)
}

fn load_cs(path: &str) -> Result<(Cs, [u8; 32]), String> {
	use binius_utils::DeserializeBytes;
	use digest::Digest;
	let bytes = crate::memprof::MappedFile::open(path).map_err(|e| format!("{path}: {e:?}"))?;
	let digest: [u8; 32] = <<StdHashSuite as binius_hash::HashSuite>::LeafHash as Digest>::digest(&bytes[..]).into();
	let cs = Cs::deserialize(&mut &bytes[..]).map_err(|e| format!("{path}: {e:?}"))?;
	Ok((cs, digest))
}

fn stem(dir: &str, f: usize) -> String {
	if f == 3 { format!("{dir}/slot") } else { format!("{dir}/vslot-{}", ["t0", "t", "i"][f]) }
}

fn main_of(kind: Kind, auth_mode: u8, uniform: node::Uniform) -> node::NodeMain {
	use node::{NodeMain, SlotKind, Statement};
	match kind {
		Kind::Top0 => NodeMain::build(Statement::Top0, auth_mode, 2, SlotKind::Uniform(uniform)),
		Kind::Top => NodeMain::build(Statement::Top, auth_mode, 2, SlotKind::Uniform(uniform)),
		Kind::Internal => NodeMain::build(Statement::Internal, auth_mode, 2, SlotKind::Uniform(uniform)),
		Kind::Internal0 => NodeMain::build_internal0(auth_mode, uniform),
	}
}

/// What every node verifier of one plan shares: the uniform layout, the four kind keys, the
/// verifier of the stated sizes, the mode byte and the rate.
pub struct Plan {
	pub dir: String,
	pub rate: usize,
	pub auth_mode: u8,
	pub uniform: node::Uniform,
	pub pad: stamp::Pad,
	/// The four kinds' key digests (K0, KM, KI, KI0).
	pub keys: [[u8; 32]; 4],
	mains_cs: Vec<Cs>,
	links: Vec<Vec<stamp::Link>>,
	verifier: binius_verifier::Verifier<StdHashSuite>,
}

impl Plan {
	/// Loads the plan of `dir` for proofs at `rate` of mode byte `auth_mode`. The four slot
	/// systems are read once for their digests (the keys) and dropped, except internal-0's,
	/// which states the sizes.
	pub fn load(dir: &str, rate: usize, auth_mode: u8) -> Result<Plan, String> {
		crate::fold::require_challenge256().map_err(String::from)?;
		crate::params::Row::of_build(rate).check_build()?;
		let words = read_words(&format!("{dir}/vpad.bin"))?.iter().map(|w| w.as_u64()).collect::<Vec<_>>();
		let n_wiring = *words.first().ok_or("vpad.bin is empty")? as usize;
		let pad = stamp::Pad::from_words(&words[1..]);
		let meta = read_words(&format!("{dir}/slot.meta"))?.iter().map(|w| w.as_u64() as usize).collect::<Vec<_>>();
		if meta.len() < 5 {
			return Err("slot.meta: short".into());
		}
		let leaf = node::LeafLayout { n_inner_vars: meta[0], n_r_x: meta[1], n_point: [meta[2], meta[3], meta[4]] };
		let uniform = node::Uniform { leaf, n_wiring };
		let mains = Kind::ALL.map(|k| main_of(k, auth_mode, uniform));
		let mains_cs = mains.iter().map(|m| m.recorded.circuit.constraint_system().clone()).collect::<Vec<_>>();
		let links = mains.iter().map(|m| m.links()).collect::<Vec<_>>();
		drop(mains);
		// A plan is written for one mode byte (`recbench vplan` builds mode 0): its constant table
		// holds every constant of that mode's main circuits. Another mode's mains are refused here.
		let table = pad.constants.iter().map(|w| w.as_u64()).collect::<std::collections::HashSet<_>>();
		if mains_cs.iter().any(|cs| cs.constants.iter().any(|w| !table.contains(&w.as_u64()))) {
			return Err(format!("the plan in {dir} is not a plan of mode byte {auth_mode} (a main constant is not in its table)"));
		}
		let mut keys = [[0u8; 32]; 4];
		let mut sizes = None;
		for f in 0..4 {
			let (cs, digest) = load_cs(&format!("{}.cs", stem(dir, f)))?;
			keys[f] = stamp::key_digest_padded(&digest, &mains_cs[f], &links[f], 2, true, &pad);
			if f == 3 {
				let layout = stamp::Layout::with_pad(&mains_cs[3], &cs, 2, &links[3], &[], true, Some(&pad));
				sizes = Some(layout.system(&mains_cs[3], &cs, false));
			}
		}
		let verifier = crate::params::Row::of_build(rate).verifier_deferring_wiring(sizes.unwrap());
		Ok(Plan { dir: dir.to_string(), rate, auth_mode, uniform, pad, keys, mains_cs, links, verifier })
	}

	/// The statement identifier of a proof of `kind` under this plan.
	pub fn statement_id(&self, kind: Kind) -> Vec<u8> {
		crate::uroot::statement_id_mode(self.auth_mode, self.keys[kind as usize], self.rate)
	}

	/// The wiring shape of `kind` (reads that kind's slot system and its query-group parts).
	pub fn shape(&self, kind: Kind) -> Result<Shape, String> {
		let f = kind as usize;
		let s = stem(&self.dir, f);
		let (slot_cs, _) = load_cs(&format!("{s}.cs"))?;
		let lay = read_words(&format!("{s}.lay"))?.iter().map(|w| w.as_u64()).collect::<Vec<_>>();
		let parts = crate::groups::Parts::from_layout_words(load_cs(&format!("{s}.res.cs"))?.0, load_cs(&format!("{s}.grp.cs"))?.0, &lay);
		let layout = stamp::Layout::with_pad(&self.mains_cs[f], &slot_cs, 2, &self.links[f], &[], true, Some(&self.pad));
		Ok(layout.shape_of(&self.mains_cs[f], &slot_cs, layout.pieces(&self.mains_cs[f], parts.pieces())))
	}

	/// The proof's transcript under `kind`'s identifier, with its own wiring claim from `shape`.
	fn check_proof(&self, kind: Kind, shape: &Shape, inout: &[Word], proof: &[u8], digest: Option<&[u8; 32]>) -> Result<(), String> {
		if inout.len() != self.verifier.constraint_system().n_inout {
			return Err(format!("{} public words, the system states {}", inout.len(), self.verifier.constraint_system().n_inout));
		}
		if let Some(d) = digest {
			if &bundle::digest_of_words(&inout[..4]) != d {
				return Err("the public digest is not the stated one".into());
			}
		}
		let mut transcript = VerifierTranscript::new(StdChallenger::default(), proof.to_vec());
		transcript.bind_statement(&self.statement_id(kind)).map_err(|e| format!("{e:?}"))?;
		wiring::verify_with(&self.verifier, inout, &mut transcript, |vals| shape.evaluate(vals))?;
		transcript.finalize().map_err(|e| format!("{e:?}"))?;
		Ok(())
	}
}

/// The verifier of one node kind: the plan and that kind's shape.
pub struct NodeVerifier {
	pub plan: Plan,
	pub kind: Kind,
	shape: Shape,
}

impl NodeVerifier {
	pub fn new(plan: Plan, kind: Kind) -> Result<Self, String> {
		let shape = plan.shape(kind)?;
		Ok(NodeVerifier { plan, kind, shape })
	}

	/// Verifies a node proof of this kind: Ok, or the reason it is refused. `digest`, when
	/// given, must equal the proof's public digest. Carried claims are not discharged here.
	pub fn verify(&self, inout: &[Word], proof: &[u8], digest: Option<&[u8; 32]>) -> Result<(), String> {
		self.plan.check_proof(self.kind, &self.shape, inout, proof, digest)
	}
}

/// The final verifier of a root: the four kinds' shapes, the leaf wiring shape and families.
pub struct RootVerifier {
	pub plan: Plan,
	shapes: Vec<Shape>,
	leaf_shape: Shape,
	families: Vec<crate::batch::Family>,
}

/// The mode-0 wallet leaf's verifier at `leaf_rate` (the leaf of the 0.5.1 tree is the 0.4
/// mode-0 statement).
fn leaf_verifier(leaf_rate: usize) -> binius_verifier::zk_config::ZKVerifier<StdHashSuite> {
	let st = crate::statement04::build(None);
	crate::params::Row::of_build(leaf_rate).zk_verifier(st.circuit.constraint_system().clone(), true)
}

impl RootVerifier {
	/// `leaf_rate`: the rate of the wallet leaf proofs (3 in every recorded chain).
	pub fn new(plan: Plan, leaf_rate: usize) -> Result<Self, String> {
		use binius_spartan_frontend::constraint_system::WitnessSegment;
		use crate::batch::Family;
		let kinds: [Shape; 4] = {
			let v = Kind::ALL.iter().map(|&k| plan.shape(k)).collect::<Result<Vec<_>, _>>()?;
			v.try_into().ok().unwrap()
		};
		// Built and split back as `recbench vfinal` does, so the shapes are held once.
		let counts = kinds.each_ref().map(|s| s.parts.len());
		let shapes = Vec::from(crate::fold::unstack_shape(crate::fold::stacked_shape(kinds), counts));
		let leaf = leaf_verifier(leaf_rate);
		let leaf_shape = Shape::of_system(leaf.inner_iop_verifier().constraint_system());
		let cs = leaf.outer_iop_verifier().constraint_system();
		let mut families = vec![Family::of_wiring(leaf.inner_iop_verifier().wiring())];
		for (s, segment) in [WitnessSegment::Public, WitnessSegment::Precommit, WitnessSegment::Private].into_iter().enumerate() {
			families.push(Family::of_wrapper_segment(cs.mul_constraints(), segment, plan.uniform.leaf.n_point[s], plan.uniform.leaf.n_r_x));
		}
		Ok(RootVerifier { plan, shapes, leaf_shape, families })
	}

	/// A non-root node proof of any kind, with the shapes already held (as [`NodeVerifier::verify`]).
	pub fn verify_node(&self, kind: Kind, inout: &[Word], proof: &[u8], digest: Option<&[u8; 32]>) -> Result<(), String> {
		self.plan.check_proof(kind, &self.shapes[kind as usize], inout, proof, digest)
	}

	/// The final verification of a root proof of `kind` (Top or Top0).
	pub fn verify(&self, kind: Kind, inout: &[Word], proof: &[u8], digest: Option<&[u8; 32]>) -> Result<(), String> {
		if !matches!(kind, Kind::Top | Kind::Top0) {
			return Err("a root is a top node (t or t0)".into());
		}
		self.plan.check_proof(kind, &self.shapes[kind as usize], inout, proof, digest)?;
		let sh = &self.shapes;
		let ev = |f: usize| move |p: &[B128]| sh[f].evaluate(p);
		let (e0, e1, e2, e3) = (ev(0), ev(1), ev(2), ev(3));
		let leaf_wiring = |p: &[B128]| self.leaf_shape.evaluate(p);
		let stacked = crate::phased::Stacked::new([&sh[0], &sh[1], &sh[2], &sh[3]]);
		let star = |p: &[B128]| stacked.evaluate(p);
		let kw = self.plan.keys.map(|k| bundle::words_of_digest(&k));
		let rule = crate::uroot::RootRule {
			key0: kw[0], key_m: kw[1], key_i: kw[2], key_i0: kw[3],
			leaf_wiring: &leaf_wiring, leaf_families: &self.families,
			level0_wiring: &e0, merge_wiring: Some(&e1), internal_wiring: Some(&e2), internal0_wiring: Some(&e3),
			folded_wiring: Some(&star),
		};
		crate::uroot::check_root(&self.plan.uniform, inout, &rule).map_err(String::from)
	}
}
