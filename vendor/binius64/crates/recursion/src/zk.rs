// Yugen local addition (VENDOR.md change 6). Not part of Binius64 at the pin.

//! The circuit that verifies a **zero-knowledge** Binius64 proof.
//!
//! At the pin, [`RecursiveCircuit`](crate::RecursiveCircuit) records the transparent verifier
//! only. The zero-knowledge verifier (`binius_verifier::zk_config::ZKVerifier`) runs the inner
//! verifier through a wrapper channel whose values are native field elements, and that channel
//! cannot sit on [`Binius64BuilderChannel`], whose values are wires.
//!
//! This module supplies the missing pieces:
//!
//! * [`SymbolicInstanceGenerator`]: the wrapper circuit's instance generator with
//!   [`SymbolicElem`] values. It reconstructs the wrapper's public vector `[constants | inout |
//!   derived]` as wires, allocating derived wires in the same order as the native generator.
//! * [`ZKWrappedBuilderChannel`]: the wrapper channel over a Merkle channel whose elements are
//!   [`SymbolicElem`]s. It mirrors `ZKWrappedVerifierChannel` call for call.
//! * [`ZkRecursiveCircuit`]: build once per inner shape, fill a witness per proof. The witness
//!   replay runs the *native* wrapper channel over [`WitnessFillerChannel`], which reaches the
//!   same Merkle-channel operations in the same order.
//!
//! What the circuit checks: everything `ZKVerifier::verify_sig` checks. With
//! [`Discharge::Deferred`] three evaluations are exported to public wires instead of computed:
//! the inner proof's wiring claim, and the wrapper's wiring transparent at the opening point of
//! its precommit and of its private segment. Each depends only on a fixed constraint system and
//! on challenges, and [`ZkRecursiveCircuit::check_deferred`] settles all three natively.

use std::{cell::RefCell, iter, rc::Rc, sync::Arc};

use binius_core::{constraint_system::ValueVec, word::Word};
use binius_field::{
	ExtensionField, Field, arch::ChallengeField as B128, arithmetic_traits::InvertOrZero, field::FieldOps,
};
use binius_frontend::{Circuit, Wire, WitnessFiller};
use binius_hash::{HashSuite, StdHashSuite};
use binius_iop::{
	basefold::channel::{BaseFoldOracle, BaseFoldVerifierChannel},
	channel::{IOPVerifierChannel, OracleSpec, TransparentEvalFn},
	merkle_channel::MerkleIPVerifierChannel,
};
use binius_ip::channel::{IPVerifierChannel, WordIPVerifierChannel};
use binius_spartan_frontend::{
	circuit_builder::{CircuitBuilder, WireAllocator},
	constraint_system::{ConstraintWire, WireKind, WitnessLayout, WitnessSegment},
};
use binius_math::multilinear::eq::eq_ind_partial_eval_scalars;
use binius_spartan_verifier::{
	IOPVerifier as OuterIOPVerifier, wiring,
	wrapper::{ZKWrappedVerifierChannel, circuit_elem::CircuitElem},
};
use binius_transcript::VerifierTranscript;
use binius_verifier::{
	config::StdChallenger,
	protocols::shift::{DeferredWiringClaim, WiringEvalClaim},
	signature::observe_message,
	zk_config::ZKVerifier,
};
use digest::Digest;

use crate::{
	Binius64BuilderChannel, Discharge, Error, Recorded, SymbolicElem, SymbolicWord,
	WitnessFillerChannel,
};

/// Prints the resident size at a build stage when `ZKREC_TRACE` is set (measurement aid).
fn trace_stage(stage: &str, detail: &str) {
	trace_stage_with(stage, detail, None);
}

/// As [`trace_stage`], with the gates emitted so far by kind, read through any wire-carrying
/// element of the circuit under construction.
fn trace_stage_with(stage: &str, detail: &str, probe: Option<&SymbolicElem>) {
	if std::env::var_os("ZKREC_TRACE").is_none() {
		return;
	}
	if let Some(shared) = probe.and_then(SymbolicElem::shared) {
		eprintln!("ZKREC-GATES {stage}: {:?}", shared.builder().gate_census());
	}
	let rss = std::process::Command::new("ps")
		.args(["-o", "rss=", "-p", &std::process::id().to_string()])
		.output()
		.ok()
		.and_then(|out| String::from_utf8(out.stdout).ok())
		.and_then(|text| text.trim().parse::<u64>().ok())
		.map_or(0, |kb| kb / 1024);
	eprintln!("ZKREC-STAGE {stage}: {rss} MB resident; {detail}");
}

/// A wire of [`SymbolicInstanceGenerator`]: the index of its value, or `None` for a wire whose
/// value the verifier does not hold (a precommit key or anything computed from one).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SymbolicPublicWire(Option<u32>);

/// What a wire of [`SymbolicInstanceGenerator`] is, before its value is needed.
#[derive(Debug, Clone, Copy)]
enum Node {
	/// Its value is already there (a constant, an inout wire, an opening point's coordinate).
	Leaf,
	Add(u32, u32),
	Mul(u32, u32),
	Inv(u32),
	/// Coefficient `j` of the wire over the bit field.
	Bit(u32, u32),
	/// A coefficient bit moved to position `j`: the product `bit * 2^j`.
	Shift(u32, u32),
	/// The same value as another wire: the product `bit * bit`.
	Alias(u32),
	/// Output `j` of the bit transposition of a group of 128 wires.
	Transposed(u32, u32),
}

/// The wrapper circuit's instance generator over circuit wires.
///
/// Mirrors `binius_spartan_frontend::circuit_builder::InstanceGenerator`: it follows the inner
/// verifier's arithmetic on the values the verifier holds (constants, inout wires and whatever is
/// computed from those alone). Values are [`SymbolicElem`]s: a sum is free, a product is one field
/// multiplication of the recursion circuit.
///
/// **Lazy.** An operation is recorded as a node; gates are emitted only when a value is asked for
/// ([`Self::value`], [`Self::public`]). With committed derivation (VENDOR.md change 8) the
/// wrapper's public segment is `[constants | inout]`, and the only values ever asked for are
/// those the transparents of the opening and the wiring claim read. With public derivation (the
/// pin's layout) every derived wire with a public slot is forced by [`Self::public`].
pub struct SymbolicInstanceGenerator {
	derived_alloc: WireAllocator,
	nodes: Vec<Node>,
	/// The value of each node, once computed.
	values: Vec<Option<SymbolicElem>>,
	/// The node behind each public slot that is not a constant.
	public_nodes: Vec<Option<u32>>,
	layout: Arc<WitnessLayout<B128>>,
	/// Nodes known to hold 0 or 1: the coefficient bits.
	bits: std::collections::HashSet<u32>,
	/// Recorded: products, sums, inverses, coefficient bits, bit products that are rewirings.
	n_ops: [usize; 5],
	/// Emitted as gates: field products, inverses, coefficient bits.
	n_forced: [usize; 3],
	/// The groups of 128 wires transposed with the bit network: their input nodes and the node
	/// of output 0 (outputs are consecutive).
	transposed: Vec<(Vec<u32>, u32)>,
	n_transposed_emitted: usize,
}

impl SymbolicInstanceGenerator {
	pub fn new(layout: Arc<WitnessLayout<B128>>) -> Self {
		// `hint_base_coeff` reads coefficient `j` over the bit field as bit `j` of the wire pair.
		for j in [0usize, 1, 63, 64, 127, <B128 as binius_field::BinaryField>::N_BITS - 1] {
			assert_eq!(
				<B128 as ExtensionField<binius_field::BinaryField1b>>::basis(j),
				bit_elem(j as u32),
				"invariant: the bit-field basis of the challenge field is the bit basis"
			);
		}
		Self {
			derived_alloc: WireAllocator::new(WireKind::Derived),
			nodes: Vec::new(),
			values: Vec::new(),
			public_nodes: vec![None; layout.public_size()],
			layout,
			bits: std::collections::HashSet::new(),
			n_ops: [0; 5],
			n_forced: [0; 3],
			transposed: Vec::new(),
			n_transposed_emitted: 0,
		}
	}

	fn push(&mut self, node: Node, value: Option<SymbolicElem>) -> SymbolicPublicWire {
		let index = u32::try_from(self.nodes.len()).expect("fewer than 2^32 wires");
		self.nodes.push(node);
		self.values.push(value);
		SymbolicPublicWire(Some(index))
	}

	/// The value of one node whose operands all have values.
	fn compute(&mut self, index: u32) -> SymbolicElem {
		let value = |this: &Self, i: u32| {
			this.values[i as usize]
				.clone()
				.expect("operands are computed before the node")
		};
		match self.nodes[index as usize] {
			Node::Leaf => unreachable!("a leaf is pushed with its value"),
			Node::Add(lhs, rhs) => value(self, lhs) + value(self, rhs),
			Node::Mul(lhs, rhs) => {
				self.n_forced[0] += 1;
				value(self, lhs) * value(self, rhs)
			}
			Node::Inv(x) => {
				self.n_forced[1] += 1;
				value(self, x).invert_or_zero()
			}
			Node::Alias(x) => value(self, x),
			Node::Transposed(group, j) => {
				// One network serves the whole group: compute all 128 outputs now.
				let (inputs, first) = self.transposed[group as usize].clone();
				let mut elems = inputs
					.iter()
					.map(|&input| value(self, input))
					.collect::<Vec<_>>();
				<SymbolicElem as FieldOps>::square_transpose::<binius_field::BinaryField1b>(
					&mut elems,
				);
				self.n_transposed_emitted += 1;
				for (offset, elem) in elems.into_iter().enumerate() {
					self.values[first as usize + offset] = Some(elem);
				}
				value(self, first + j)
			}
			Node::Bit(x, j) => {
				self.n_forced[2] += 1;
				match value(self, x) {
					SymbolicElem::Constant(constant) => {
						SymbolicElem::from(if elem_bit(constant, j) { B128::ONE } else { B128::ZERO })
					}
					x @ SymbolicElem::Wires { .. } => {
						let shared = x.shared().expect("wires keep their builder alive");
						let builder = shared.builder();
						let word = x.to_wires(builder)[j as usize / 64];
						let one = builder.add_constant_64(1);
						let bit = builder.band(builder.shr(word, j % 64), one);
						{
							let zero = builder.add_constant_64(0);
							SymbolicElem::wires(
								&shared,
								std::array::from_fn(|i| if i == 0 { bit } else { zero }),
							)
						}
					}
				}
			}
			Node::Shift(bit, j) => match value(self, bit) {
				SymbolicElem::Constant(constant) => {
					{
						// A coefficient bit is 0 or 1; moved to position `j` it is 0 or bit `j`.
						debug_assert!(constant == B128::ZERO || constant == B128::ONE);
						SymbolicElem::from(if constant == B128::ONE { bit_elem(j) } else { B128::ZERO })
					}
				}
				bit @ SymbolicElem::Wires { .. } => {
					let shared = bit.shared().expect("wires keep their builder alive");
					let builder = shared.builder();
					// A coefficient bit is the pair (bit, 0).
					let lo = bit.to_wires(builder)[0];
					let zero = builder.add_constant_64(0);
					let moved = if j % 64 == 0 { lo } else { builder.shl(lo, j % 64) };
					SymbolicElem::wires(
						&shared,
						std::array::from_fn(|i| if i == j as usize / 64 { moved } else { zero }),
					)
				}
			},
		}
	}

	/// Computes a node and everything it reads, without recursion (sum chains are long).
	fn force(&mut self, index: u32) -> SymbolicElem {
		let mut stack = vec![index];
		while let Some(&top) = stack.last() {
			if self.values[top as usize].is_some() {
				stack.pop();
				continue;
			}
			let operands: Vec<u32> = match self.nodes[top as usize] {
				Node::Leaf => unreachable!("a leaf is pushed with its value"),
				Node::Add(lhs, rhs) | Node::Mul(lhs, rhs) => vec![lhs, rhs],
				Node::Inv(x) | Node::Bit(x, _) | Node::Shift(x, _) | Node::Alias(x) => vec![x],
				Node::Transposed(group, _) => self.transposed[group as usize].0.clone(),
			};
			let mut ready = true;
			for operand in operands {
				if self.values[operand as usize].is_none() {
					stack.push(operand);
					ready = false;
				}
			}
			if ready {
				let value = self.compute(top);
				self.values[top as usize] = Some(value);
				stack.pop();
			}
		}
		self.values[index as usize]
			.clone()
			.expect("computed above")
	}

	/// The value of a wire the verifier holds. Emits the gates that compute it, once.
	pub fn value(&mut self, wire: SymbolicPublicWire) -> Option<SymbolicElem> {
		wire.0.map(|index| self.force(index))
	}

	/// A value that is not a wire of the wrapper circuit (an opening point's coordinate).
	/// It allocates nothing in the wrapper's wire numbering.
	pub fn external(&mut self, value: SymbolicElem) -> SymbolicPublicWire {
		self.push(Node::Leaf, Some(value))
	}

	/// Writes an inout value into its public slot.
	pub fn write_inout(&mut self, wire: ConstraintWire, value: SymbolicElem) -> SymbolicPublicWire {
		let public_wire = self.push(Node::Leaf, Some(value));
		self.bind_slot(wire, public_wire);
		public_wire
	}

	fn bind_slot(&mut self, wire: ConstraintWire, public_wire: SymbolicPublicWire) {
		if let Some(index) = self.layout.get(&wire) {
			debug_assert_eq!(index.segment, WitnessSegment::Public);
			self.public_nodes[index.index as usize] = public_wire.0;
		}
	}

	/// The node of a constant value, when the wire is one.
	fn constant_of(&self, index: u32) -> Option<B128> {
		match (&self.nodes[index as usize], &self.values[index as usize]) {
			(Node::Leaf, Some(SymbolicElem::Constant(constant))) => Some(*constant),
			_ => None,
		}
	}

	/// The product of two wires when one is a coefficient bit and the product is a rewiring.
	fn bit_product(&self, lhs: u32, rhs: u32) -> Option<Node> {
		if lhs == rhs && self.bits.contains(&lhs) {
			return Some(Node::Alias(lhs));
		}
		let (bit, other) = if self.bits.contains(&lhs) {
			(lhs, rhs)
		} else if self.bits.contains(&rhs) {
			(rhs, lhs)
		} else {
			return None;
		};
		Some(Node::Shift(bit, single_bit(self.constant_of(other)?)?))
	}

	/// The result of an operation on public wires. With public derivation it takes the next
	/// derived id, as the native generator's does, and its public slot when it has one.
	fn derived(&mut self, node: Node) -> SymbolicPublicWire {
		let public_wire = self.push(node, None);
		let wire = self.derived_alloc.alloc();
		self.bind_slot(wire, public_wire);
		public_wire
	}

	/// Counts of operations recorded on public wires: products, sums, inverses, coefficient
	/// bits, bit products that are rewirings.
	pub const fn n_ops(&self) -> [usize; 5] {
		self.n_ops
	}

	/// Counts of operations emitted as gates: field products, inverses, coefficient bits.
	pub const fn n_forced(&self) -> [usize; 3] {
		self.n_forced
	}

	/// The public vector reconstructed so far: `[constants | inout]`, and the derived wires after
	/// them when the layout derives publicly. Emits the gates of every value in it.
	pub fn public(&mut self) -> Vec<SymbolicElem> {
		let mut public = vec![SymbolicElem::zero(); self.layout.public_size()];
		for (slot, &constant) in iter::zip(&mut public, self.layout.constants()) {
			*slot = SymbolicElem::from(constant);
		}
		for slot in 0..public.len() {
			if let Some(node) = self.public_nodes[slot] {
				public[slot] = self.force(node);
			}
		}
		public
	}
}

impl CircuitBuilder for SymbolicInstanceGenerator {
	type Wire = SymbolicPublicWire;
	type Field = B128;

	// As in the native generator: assertions are constraints of the wrapper circuit, which the
	// wrapper's own proof enforces. They allocate nothing here.
	fn assert_zero(&mut self, _wire: Self::Wire) {}

	fn assert_eq(&mut self, _lhs: Self::Wire, _rhs: Self::Wire) {}

	fn constant(&mut self, val: B128) -> Self::Wire {
		self.push(Node::Leaf, Some(SymbolicElem::from(val)))
	}

	fn add(&mut self, lhs: Self::Wire, rhs: Self::Wire) -> Self::Wire {
		match (lhs.0, rhs.0) {
			(Some(lhs), Some(rhs)) => {
				self.n_ops[1] += 1;
				self.derived(Node::Add(lhs, rhs))
			}
			_ => SymbolicPublicWire(None),
		}
	}

	fn mul(&mut self, lhs: Self::Wire, rhs: Self::Wire) -> Self::Wire {
		match (lhs.0, rhs.0) {
			(Some(lhs), Some(rhs)) => {
				// The subfield decomposition multiplies each coefficient bit by itself and by a
				// basis element. Both products of a bit are a rewiring: `b * b = b`, and
				// `b * 2^j` is `b` moved to bit `j`. Neither needs a field multiplication.
				if let Some(node) = self.bit_product(lhs, rhs) {
					self.n_ops[4] += 1;
					return self.derived(node);
				}
				self.n_ops[0] += 1;
				self.derived(Node::Mul(lhs, rhs))
			}
			_ => SymbolicPublicWire(None),
		}
	}

	fn hint<H: Fn([B128; IN]) -> [B128; OUT], const IN: usize, const OUT: usize>(
		&mut self,
		inputs: [Self::Wire; IN],
		_f: H,
	) -> [Self::Wire; OUT] {
		assert!(
			inputs.iter().any(|wire| wire.0.is_none()),
			"a closure hint on public wires has no in-circuit form; use a named hint"
		);
		[SymbolicPublicWire(None); OUT]
	}

	fn hint_varsize<H: FnOnce(&[B128]) -> Vec<B128>>(
		&mut self,
		inputs: &[Self::Wire],
		out_len: usize,
		_f: H,
	) -> Vec<Self::Wire> {
		assert!(
			inputs.iter().any(|wire| wire.0.is_none()),
			"a closure hint on public wires has no in-circuit form; use a named hint"
		);
		vec![SymbolicPublicWire(None); out_len]
	}

	// With committed derivation nothing the generator computes has a slot in the wrapper's
	// public segment, so the transposition of values the verifier holds can be computed with the
	// recursion crate's bit network (768 AND rows) in place of the hinted decomposition (one AND
	// row per coefficient bit: 16,384). With public derivation the gadget's derived wires have
	// public slots and must be reproduced one by one, so the gadget runs as written.
	fn square_transpose_direct<FSub: Field>(
		&mut self,
		inputs: &[Self::Wire],
	) -> Option<Vec<Self::Wire>>
	where
		B128: ExtensionField<FSub>,
	{
		assert_eq!(
			<B128 as ExtensionField<FSub>>::DEGREE,
			<B128 as binius_field::BinaryField>::N_BITS,
			"only the bit-field transposition has an in-circuit form here"
		);
		let inputs = inputs.iter().map(|wire| wire.0).collect::<Option<Vec<u32>>>()?;
		let group = u32::try_from(self.transposed.len()).expect("fewer than 2^32 groups");
		let first = u32::try_from(self.nodes.len()).expect("fewer than 2^32 wires");
		// With public derivation the native builders give the outputs the next `degree` derived
		// ids (VENDOR.md change 24, task W-1); the same ids are taken here, in the same order.
		let derive_public = self.layout.derive_public();
		let outputs = (0..inputs.len() as u32)
			.map(|j| {
				if derive_public {
					self.derived(Node::Transposed(group, j))
				} else {
					self.push(Node::Transposed(group, j), None)
				}
			})
			.collect();
		self.transposed.push((inputs, first));
		Some(outputs)
	}

	fn hint_invert(&mut self, x: Self::Wire) -> Self::Wire {
		match x.0 {
			// The in-circuit inverse is constrained where it is computed.
			Some(x) => {
				self.n_ops[2] += 1;
				self.derived(Node::Inv(x))
			}
			None => SymbolicPublicWire(None),
		}
	}

	fn hint_base_coeff<FSub: Field>(&mut self, x: Self::Wire, j: usize) -> Self::Wire
	where
		B128: ExtensionField<FSub>,
	{
		assert_eq!(
			<B128 as ExtensionField<FSub>>::DEGREE,
			<B128 as binius_field::BinaryField>::N_BITS,
			"only the bit-field decomposition has an in-circuit form here"
		);
		let Some(x) = x.0 else {
			return SymbolicPublicWire(None);
		};
		self.n_ops[3] += 1;
		let wire = self.derived(Node::Bit(x, j as u32));
		self.bits.insert(wire.0.expect("a derived wire has a value"));
		wire
	}
}

type Elem = CircuitElem<B128, SymbolicInstanceGenerator>;

/// The element whose only coordinate over the bit field is `j` (bit `j` of its words).
fn bit_elem(j: u32) -> B128 {
	let mut words = [0u64; crate::symbolic::ELEM_WIRES];
	words[j as usize / 64] = 1 << (j % 64);
	binius_field::arch::challenge_from_words(&words)
}

/// Coordinate `j` of an element over the bit field.
fn elem_bit(value: B128, j: u32) -> bool {
	(crate::symbolic::elem_words(value)[j as usize / 64] >> (j % 64)) & 1 == 1
}

/// The coordinate of an element that has exactly one.
fn single_bit(value: B128) -> Option<u32> {
	let words = crate::symbolic::elem_words(value);
	if words.iter().map(|word| word.count_ones()).sum::<u32>() != 1 {
		return None;
	}
	let i = words.iter().position(|&word| word != 0)?;
	Some(64 * i as u32 + words[i].trailing_zeros())
}

/// The zero-knowledge wrapper channel over a Merkle channel that carries wires.
///
/// The counterpart of `ZKWrappedVerifierChannel` for
/// `Channel::Elem = SymbolicElem`. Every method makes the calls on the channel below that the
/// native one makes, in the same order.
pub struct ZKWrappedBuilderChannel<'a, Channel>
where
	Channel: MerkleIPVerifierChannel<B128, Elem = SymbolicElem, Word = SymbolicWord>,
{
	inner_channel: BaseFoldVerifierChannel<'a, B128, Channel>,
	precommit_oracle: BaseFoldOracle,
	instance_gen: Rc<RefCell<SymbolicInstanceGenerator>>,
	inout_alloc: WireAllocator,
	precommit_alloc: WireAllocator,
	n_outer_suffix_oracles: usize,
}

impl<'a, Channel> ZKWrappedBuilderChannel<'a, Channel>
where
	Channel: MerkleIPVerifierChannel<B128, Elem = SymbolicElem, Word = SymbolicWord>,
{
	pub fn new(
		mut inner_channel: BaseFoldVerifierChannel<'a, B128, Channel>,
		outer_verifier: &'a OuterIOPVerifier<B128>,
		outer_layout: Arc<WitnessLayout<B128>>,
	) -> Result<Self, binius_iop::channel::Error> {
		let outer_schedule = outer_verifier.oracle_schedule();
		let outer_oracle_specs = outer_schedule.specs();
		let channel_oracle_specs = inner_channel.remaining_oracle_specs();
		let n_outer = outer_oracle_specs.len();
		let n_total = channel_oracle_specs.len();
		assert!(n_outer >= 1 && n_outer <= n_total);
		assert_eq!(channel_oracle_specs[0], outer_oracle_specs[0]);
		let suffix_len = n_outer - 1;
		assert_eq!(&channel_oracle_specs[n_total - suffix_len..], &outer_oracle_specs[1..]);

		let precommit_oracle = inner_channel.recv_oracle(outer_oracle_specs[0].len, true)?;

		Ok(Self {
			inner_channel,
			precommit_oracle,
			instance_gen: Rc::new(RefCell::new(SymbolicInstanceGenerator::new(outer_layout))),
			inout_alloc: WireAllocator::new(WireKind::InOut),
			precommit_alloc: WireAllocator::new(WireKind::Precommit),
			n_outer_suffix_oracles: suffix_len,
		})
	}

	fn alloc_inout_elem(&mut self, value: SymbolicElem) -> Elem {
		let wire = self.inout_alloc.alloc();
		let public_wire = self.instance_gen.borrow_mut().write_inout(wire, value);
		CircuitElem::wire(&self.instance_gen, public_wire)
	}

	fn alloc_precommit_elem(&mut self) -> (Elem, usize) {
		let wire = self.precommit_alloc.alloc();
		(CircuitElem::wire(&self.instance_gen, SymbolicPublicWire(None)), wire.id() as usize)
	}

	/// The value of an element, when the verifier holds it.
	pub fn public_value(&self, elem: &Elem) -> Option<SymbolicElem> {
		match elem {
			CircuitElem::Constant(val) => Some(SymbolicElem::from(*val)),
			CircuitElem::Wire { wire, .. } => self.instance_gen.borrow_mut().value(*wire),
		}
	}

	/// Consumes the channel without running the wrapper's own verifier: the BaseFold channel,
	/// the precommit oracle and the reconstructed public vector.
	pub fn into_parts(
		self,
	) -> (
		BaseFoldVerifierChannel<'a, B128, Channel>,
		BaseFoldOracle,
		Vec<SymbolicElem>,
		Rc<RefCell<SymbolicInstanceGenerator>>,
	) {
		let public = self.instance_gen.borrow_mut().public();
		trace_stage(
			"inner verifier recorded",
			&format!(
				"public-wire operations recorded [field products, sums, inverses, coefficient bits, bit products without a multiplication] {:?}; emitted so far [field products, inverses, coefficient bits] {:?}; public vector {}",
				self.instance_gen.borrow().n_ops(),
				self.instance_gen.borrow().n_forced(),
				public.len()
			),
		);
		trace_stage_with("inner verifier recorded", "", public.iter().find(|elem| elem.shared().is_some()));
		(self.inner_channel, self.precommit_oracle, public, self.instance_gen)
	}
}

impl<Channel> IPVerifierChannel<B128> for ZKWrappedBuilderChannel<'_, Channel>
where
	Channel: MerkleIPVerifierChannel<B128, Elem = SymbolicElem, Word = SymbolicWord>,
{
	type Elem = Elem;

	fn recv_one(&mut self) -> Result<Self::Elem, binius_ip::channel::Error> {
		let val = self.inner_channel.recv_one()?;
		let inout = self.alloc_inout_elem(val);
		let (key, _) = self.alloc_precommit_elem();
		Ok(inout - key)
	}

	fn recv_public_claim(&mut self) -> Result<Self::Elem, binius_ip::channel::Error> {
		let val = self.inner_channel.recv_one()?;
		Ok(self.alloc_inout_elem(val))
	}

	fn sample(&mut self) -> Self::Elem {
		let val = self.inner_channel.sample();
		self.alloc_inout_elem(val)
	}

	fn observe_one(&mut self, val: B128) -> Self::Elem {
		let elem = self.inner_channel.observe_one(val);
		self.alloc_inout_elem(elem)
	}

	fn assert_zero(&mut self, val: Self::Elem) -> Result<(), binius_ip::channel::Error> {
		match val {
			CircuitElem::Constant(c) => {
				if c == B128::ZERO {
					Ok(())
				} else {
					Err(binius_ip::channel::Error::InvalidAssert)
				}
			}
			// A constraint of the wrapper circuit, enforced by the wrapper's proof.
			CircuitElem::Wire { .. } => Ok(()),
		}
	}
}

impl<Channel> WordIPVerifierChannel<B128> for ZKWrappedBuilderChannel<'_, Channel>
where
	Channel: MerkleIPVerifierChannel<B128, Elem = SymbolicElem, Word = SymbolicWord>,
{
	type Word = SymbolicWord;

	fn observe_words(&mut self, words: &[Word]) -> Vec<SymbolicWord> {
		self.inner_channel.observe_words(words)
	}

	// The wrapper circuit is built with every word zero (`IronSpartanBuilderChannel`), so the
	// inner verifier cannot reach these two with a word that matters.
	fn subset_sum(&mut self, _elems: &[Self::Elem], _word: &SymbolicWord) -> Self::Elem {
		unimplemented!("the wrapped inner verifier selects nothing by a word")
	}

	fn select(&mut self, _elems: &[Self::Elem], _word: &SymbolicWord) -> Self::Elem {
		unimplemented!("the wrapped inner verifier selects nothing by a word")
	}

	fn sample_bits(&mut self, bits: usize) -> SymbolicWord {
		self.inner_channel.sample_bits(bits)
	}

	fn pack_words(&mut self, words: &[SymbolicWord]) -> Vec<Self::Elem> {
		self.inner_channel
			.pack_words(words)
			.into_iter()
			.map(|value| self.alloc_inout_elem(value))
			.collect()
	}
}

/// The multilinear extension of the one-hot vector at `index`, at `point`.
fn eval_one_hot(index: usize, point: &[SymbolicElem]) -> SymbolicElem {
	point
		.iter()
		.enumerate()
		.map(|(i, coordinate)| {
			if (index >> i) & 1 == 1 {
				coordinate.clone()
			} else {
				SymbolicElem::one() - coordinate
			}
		})
		.product()
}

impl<Channel> IOPVerifierChannel<B128> for ZKWrappedBuilderChannel<'_, Channel>
where
	Channel: MerkleIPVerifierChannel<B128, Elem = SymbolicElem, Word = SymbolicWord>,
{
	type Oracle = BaseFoldOracle;

	fn remaining_oracle_specs(&self) -> &[OracleSpec] {
		let all = self.inner_channel.remaining_oracle_specs();
		&all[..all.len() - self.n_outer_suffix_oracles]
	}

	fn recv_oracle(
		&mut self,
		len: usize,
		is_witness_dependent: bool,
	) -> Result<Self::Oracle, binius_iop::channel::Error> {
		assert!(!self.remaining_oracle_specs().is_empty());
		self.inner_channel.recv_oracle(len, is_witness_dependent)
	}

	fn verify_multi_oracle_relation(
		&mut self,
		operands: impl IntoIterator<Item = (Self::Oracle, TransparentEvalFn<Self::Elem>)>,
		claim: Self::Elem,
	) -> Result<(), binius_iop::channel::Error> {
		let ciphertext = self.inner_channel.recv_one()?;
		let ciphertext_elem = self.alloc_inout_elem(ciphertext.clone());
		let (key, key_index) = self.alloc_precommit_elem();
		self.assert_zero(claim - (ciphertext_elem - key))?;
		let key_indicator = Box::new(move |point: &[SymbolicElem]| eval_one_hot(key_index, point))
			as TransparentEvalFn<SymbolicElem>;

		// The opening point's coordinates are wires here, so they enter the generator as values
		// outside the wrapper's wire numbering. What the transparent computes from them and from
		// the challenges it captured lands on derived ids past the layout's count, as natively.
		let operands = operands
			.into_iter()
			.map(|(oracle, transparent)| {
				let generator = Rc::clone(&self.instance_gen);
				let eval_fn = move |point: &[SymbolicElem]| {
					let wrapped = point
						.iter()
						.map(|coordinate| match coordinate {
							SymbolicElem::Constant(value) => CircuitElem::Constant(*value),
							SymbolicElem::Wires { .. } => {
								let wire = generator.borrow_mut().external(coordinate.clone());
								CircuitElem::wire(&generator, wire)
							}
						})
						.collect::<Vec<_>>();
					match transparent(&wrapped) {
						CircuitElem::Constant(value) => SymbolicElem::from(value),
						CircuitElem::Wire { wire, .. } => generator
							.borrow_mut()
							.value(wire)
							.expect("precondition: a transparent reads public values only"),
					}
				};
				(oracle, Box::new(eval_fn) as TransparentEvalFn<SymbolicElem>)
			})
			.collect::<Vec<_>>();
		self.inner_channel.verify_multi_oracle_relation(
			operands
				.into_iter()
				.chain(iter::once((self.precommit_oracle, key_indicator))),
			ciphertext,
		)
	}
}

/// A Binius64 circuit that verifies zero-knowledge Binius64 proofs of one inner shape.
///
/// Public inputs, in order: the inner statement words, then, when the wiring claim is deferred,
/// the claim (two words per element: the inputs in the order the wiring multilinear reads them,
/// the claimed evaluation last).
pub struct ZkRecursiveCircuit {
	verifier: ZKVerifier<StdHashSuite>,
	/// The message bound before anything else (`verify_sig`), when there is one.
	message: Option<Vec<u8>>,
	recorded: Recorded,
	statement: Vec<Wire>,
	slot: ZkSlot,
}

/// The claims a circuit exported instead of checking, and where they sit.
struct Deferred {
	/// Public wires of the inner wiring claim: two per element, inputs then the evaluation.
	inner: Vec<Wire>,
	/// Public wires of the wrapper's three wiring evaluations: `r_x`, `λ`, then per segment
	/// (public, precommit, private) the point and the claimed evaluation.
	outer: Vec<Wire>,
	/// The witness wires that carry the three claimed evaluations inside the circuit.
	outer_values: [crate::symbolic::ElemWires; 3],
	/// The witness wires of the public segment's contribution (the sumcheck's claim).
	public_value: crate::symbolic::ElemWires,
	n_r_x: usize,
	n_point: [usize; 3],
}

/// One evaluation of the wrapper's wiring transparent that a run exported.
struct OuterClaim<E> {
	segment: WitnessSegment,
	r_x: Vec<E>,
	lambda: E,
	point: Vec<E>,
	value: E,
	value_wires: Option<crate::symbolic::ElemWires>,
}

const SEGMENTS: [WitnessSegment; 3] =
	[WitnessSegment::Public, WitnessSegment::Precommit, WitnessSegment::Private];

fn segment_order(segment: WitnessSegment) -> usize {
	match segment {
		WitnessSegment::Public => 0,
		WitnessSegment::Precommit => 1,
		WitnessSegment::Private => 2,
	}
}

/// The three exported evaluations in the order public, precommit, private.
fn ordered<E>(claims: Rc<RefCell<Vec<OuterClaim<E>>>>) -> [OuterClaim<E>; 3] {
	let mut claims = claims.take();
	assert_eq!(claims.len(), 3, "one wiring evaluation per segment");
	claims.sort_by_key(|claim| segment_order(claim.segment));
	let private = claims.pop().expect("length checked");
	let precommit = claims.pop().expect("length checked");
	let public = claims.pop().expect("length checked");
	assert_eq!(segment_order(public.segment), 0);
	assert_eq!(segment_order(precommit.segment), 1);
	assert_eq!(segment_order(private.segment), 2);
	[public, precommit, private]
}

/// The public segment's contribution to the wrapper's operand evaluations, as a run met it:
/// the challenges it depends on and its value. In a circuit the value is an advice wire, which
/// [`public_sumcheck`] reduces to one evaluation of the wiring polynomial.
struct PublicContribution<E> {
	r_x: Vec<E>,
	lambda: E,
	value: E,
	value_wires: Option<crate::symbolic::ElemWires>,
}

/// The verifier of the sumcheck that reduces the public segment's contribution
///
/// ```text
/// V = sum over p in {0,1}^n of public[p] * W(p),     W(p) = wiring(r_x, lambda; public slot p)
/// ```
///
/// to `V = public~(point) * W~(point)`: `n` rounds, each a quadratic sent as its constant and
/// leading coefficients. It runs on the transcript **after** the verified proof has been read to
/// its end: `value` is observed first, then each round's two coefficients, and each challenge is
/// drawn after its round. The proof being verified carries none of this; `message` supplies the
/// coefficients (the circuit's builder ignores them, the witness replay computes them). Returns
/// the reduced claim and the point.
///
/// Why this is sound: `V` is fixed by values the transcript already binds (`public`, `r_x`,
/// `lambda`), it is observed before the first challenge, and every later challenge is drawn from
/// the same Fiat-Shamir state after the message it answers.
fn public_sumcheck<C: IPVerifierChannel<B128>>(
	channel: &mut C,
	value_native: B128,
	n_vars: usize,
	mut message: impl FnMut(Option<&C::Elem>) -> [B128; 2],
) -> (C::Elem, C::Elem, Vec<C::Elem>) {
	let bound = channel.observe_one(value_native);
	let mut claim = bound.clone();
	let mut point = Vec::<C::Elem>::with_capacity(n_vars);
	for _ in 0..n_vars {
		let [c0, c2] = message(point.last());
		let c0 = channel.observe_one(c0);
		let c2 = channel.observe_one(c2);
		let r = channel.sample();
		// g(0) + g(1) = claim, so the linear coefficient is claim + c2 (characteristic 2).
		let c1 = claim + c2.clone();
		claim = c0 + r.clone() * (c1 + c2 * r.clone());
		point.push(r);
	}
	(bound, claim, point)
}

/// The multilinear extension of `values` at `point`, coordinate `i` of the point addressing
/// bit `i` of the index. One product per pair that is not a pair of equal constants.
fn fold_symbolic(mut values: Vec<SymbolicElem>, point: &[SymbolicElem]) -> SymbolicElem {
	assert_eq!(values.len(), 1 << point.len());
	for r in point {
		values = values
			.chunks_exact(2)
			.map(|pair| {
				let delta = pair[1].clone() + pair[0].clone();
				match &delta {
					SymbolicElem::Constant(constant) if *constant == B128::ZERO => pair[0].clone(),
					_ => pair[0].clone() + r.clone() * delta,
				}
			})
			.collect();
	}
	values.pop().expect("one value is left")
}

/// The prover of [`public_sumcheck`]: the two vectors, folded as the challenges arrive.
struct PublicSumcheckProver {
	public: Vec<B128>,
	wiring: Vec<B128>,
}

impl PublicSumcheckProver {
	/// `wiring[p]` is the wiring polynomial at `(r_x, lambda)` and public slot `p`.
	fn new(
		mul_constraints: &[binius_spartan_frontend::constraint_system::MulConstraint<
			binius_spartan_frontend::constraint_system::WitnessIndex,
		>],
		public: Vec<B128>,
		r_x: &[B128],
		lambda: B128,
	) -> Self {
		let r_x_tensor = eq_ind_partial_eval_scalars(r_x);
		let mut wiring = vec![B128::ZERO; public.len()];
		let powers = [B128::ONE, lambda, lambda * lambda];
		for (&row, constraint) in iter::zip(&r_x_tensor, mul_constraints) {
			for (power, operand) in
				iter::zip(powers, [&constraint.a, &constraint.b, &constraint.c])
			{
				for index in operand.wires() {
					if index.segment == WitnessSegment::Public {
						wiring[index.index as usize] += row * power;
					}
				}
			}
		}
		Self { public, wiring }
	}

	fn message(&mut self, challenge: Option<&B128>) -> [B128; 2] {
		if let Some(&r) = challenge {
			for vector in [&mut self.public, &mut self.wiring] {
				*vector = vector
					.chunks_exact(2)
					.map(|pair| pair[0] + r * (pair[1] + pair[0]))
					.collect();
			}
		}
		let mut c0 = B128::ZERO;
		let mut c2 = B128::ZERO;
		for (p, w) in iter::zip(self.public.chunks_exact(2), self.wiring.chunks_exact(2)) {
			c0 += p[0] * w[0];
			c2 += (p[0] + p[1]) * (w[0] + w[1]);
		}
		[c0, c2]
	}

	/// The wiring polynomial at the point, after the last challenge.
	fn finish(mut self, last: &B128) -> B128 {
		let _ = self.message(Some(last));
		assert_eq!(self.wiring.len(), 1);
		self.wiring[0]
	}
}

/// The public elements of the three exported evaluations, in the order of [`Deferred::outer`].
fn outer_claim_elems<E: Clone>(claims: &[OuterClaim<E>; 3]) -> Vec<E> {
	let mut elems = claims[0].r_x.clone();
	elems.push(claims[0].lambda.clone());
	for claim in claims {
		elems.extend(claim.point.iter().cloned());
		elems.push(claim.value.clone());
	}
	elems
}

/// One zero-knowledge verification recorded into a circuit under construction, before its
/// statement and claims are connected to anything.
///
/// A circuit that verifies several proofs (a sub-bundle of leaves) records one of these per
/// proof over one shared builder, each with its own in-circuit transcript.
pub struct ZkRecording {
	/// The channel the verification ran on; it still holds the builder.
	channel: Binius64BuilderChannel,
	/// The inner statement as the verifier observed it, in inout order.
	statement: Vec<SymbolicWord>,
	claims: Option<(Vec<SymbolicElem>, [OuterClaim<SymbolicElem>; 3], crate::symbolic::ElemWires)>,
	/// The recorded input wires of this verification, as a range of the builder's inventory.
	inputs: std::ops::Range<usize>,
}

/// What a witness replay needs to fill one recorded verification, and where its deferred
/// claims sit among the public wires.
pub struct ZkSlot {
	inputs: std::ops::Range<usize>,
	deferred: Option<Deferred>,
}

impl ZkRecording {
	/// Records `ZKVerifier::verify_sig` over wires of `shared`'s builder.
	///
	/// `message` is what `verify_sig` binds (for Yugen: the statement identifier's bytes). Its
	/// digest is a constant of the circuit, so a proof made under another message derives other
	/// challenges in circuit and does not satisfy it.
	pub fn record(
		shared: Rc<crate::Shared>,
		verifier: &ZKVerifier<StdHashSuite>,
		message: Option<&[u8]>,
		discharge: Discharge,
	) -> Result<Self, Error> {
		Self::record_with(shared, verifier, message, discharge, None)
	}

	/// [`Self::record`]; with `groups` (queries a group) the FRI query phase of the one
	/// batched opening is recorded as query groups (Yugen local change, VENDOR.md changes 41
	/// and 43): [`Self::take_query_groups`] returns the group circuit, and the replay is
	/// [`ZkSlot::fill_groups`].
	pub fn record_with(
		shared: Rc<crate::Shared>,
		verifier: &ZKVerifier<StdHashSuite>,
		message: Option<&[u8]>,
		discharge: Discharge,
		groups: Option<usize>,
	) -> Result<Self, Error> {
		let first_input = shared.inputs().len();
		let (builder_channel, statement, claims) = {
			let mut merkle_channel = match message {
			Some(message) => Binius64BuilderChannel::over_statement(shared, message),
			None => Binius64BuilderChannel::over(shared),
		};
			if let Some(unit) = groups {
				merkle_channel.record_query_groups_of(unit);
			}
			let channel = verifier.basefold_compiler().create_channel(merkle_channel);
			let mut wrapped = ZKWrappedBuilderChannel::new(
				channel,
				verifier.outer_iop_verifier(),
				verifier.outer_layout_arc(),
			)?;

			let n_inout = verifier.constraint_system().n_inout;
			let statement = wrapped.observe_words(&vec![Word::ZERO; n_inout]);
			let claim = verifier
				.inner_iop_verifier()
				.verify(&statement, &mut wrapped)?;

			// The claim and its inputs are public wires of the wrapper, so their values are wires
			// of this circuit.
			let public = |elem: &Elem| {
				wrapped
					.public_value(elem)
					.expect("a public claim and its inputs are public wires")
			};
			let claim = WiringEvalClaim {
				inputs: claim.inputs.iter().map(public).collect::<Vec<_>>(),
				claimed: public(&claim.claimed),
				eval_fn: claim.eval_fn,
			};
			let probe = claim.claimed.clone();

			// The wrapper's own verifier. Its two wiring transparents read every term of the
			// wrapper's constraint system; deferred, each becomes a claimed value on a witness
			// wire, exported with the point it is claimed at.
			let (mut channel, precommit_oracle, public, generator) = wrapped.into_parts();
			let outer_claims = Rc::new(RefCell::new(Vec::<OuterClaim<SymbolicElem>>::new()));
			let contribution = RefCell::new(None::<PublicContribution<SymbolicElem>>);
			let outer = verifier.outer_iop_verifier();
			let mul_constraints: Rc<[_]> = outer.constraint_system().mul_constraints().into();
			let tensor = std::cell::OnceCell::<Rc<[SymbolicElem]>>::new();
			let r_x_tensor = |r_x: &[SymbolicElem]| {
				Rc::clone(tensor.get_or_init(|| eq_ind_partial_eval_scalars(r_x).into()))
			};
			outer
				.verify_with_wiring(
					precommit_oracle,
					&mut channel,
					|r_x, lambda| match discharge {
						Discharge::InCircuit => wiring::evaluate_wiring_mle_public(
							&mul_constraints,
							&public,
							lambda,
							&r_x_tensor(r_x),
						),
						Discharge::Deferred => {
							let shared = lambda.shared().expect("a sampled challenge is wires");
							let builder = shared.builder();
							let wires: crate::symbolic::ElemWires = std::array::from_fn(|_| builder.add_witness());
							let value = SymbolicElem::wires(&shared, wires);
							*contribution.borrow_mut() = Some(PublicContribution {
								r_x: r_x.to_vec(),
								lambda: lambda.clone(),
								value: value.clone(),
								value_wires: Some(wires),
							});
							value
						}
					},
					|segment, r_x, lambda| match discharge {
						Discharge::InCircuit => wiring::eval_transparent(
							mul_constraints.clone(),
							segment,
							r_x_tensor(r_x),
							lambda.clone(),
						),
						Discharge::Deferred => {
							let claims = Rc::clone(&outer_claims);
							let r_x = r_x.to_vec();
							let lambda = lambda.clone();
							Box::new(move |point: &[SymbolicElem]| {
								let shared = lambda.shared().expect("a sampled challenge is wires");
								let builder = shared.builder();
								let wires: crate::symbolic::ElemWires = std::array::from_fn(|_| builder.add_witness());
							let value = SymbolicElem::wires(&shared, wires);
								claims.borrow_mut().push(OuterClaim {
									segment,
									r_x: r_x.clone(),
									lambda: lambda.clone(),
									point: point.to_vec(),
									value: value.clone(),
									value_wires: Some(wires),
								});
								value
							})
						}
					},
					public.len(),
				)
				.map_err(|error| Error::Outer(error.to_string()))?;

			trace_stage_with("wrapper verifier recorded", "", Some(&probe));
			let exported = match discharge {
				Discharge::InCircuit => {
					claim
						.check_symbolic(&mut channel)
						.map_err(binius_verifier::Error::from)?;
					None
				}
				Discharge::Deferred => Some(claim.defer()),
			};

			let mut builder_channel = channel.finish()?;
			trace_stage(
				"opening recorded",
				&format!(
					"public-wire operations emitted [field products, inverses, coefficient bits] {:?}, bit transpositions {}",
					generator.borrow().n_forced(),
					generator.borrow().n_transposed_emitted
				),
			);
			drop(generator);
			trace_stage_with("opening recorded", "", Some(&probe));

			// The public segment's contribution, reduced to one evaluation of the wiring
			// polynomial on the transcript past the end of the proof.
			let public_value = contribution.into_inner().map(|contribution| {
				let n_vars = public.len().ilog2() as usize;
				let (bound, reduced, point) =
					public_sumcheck(&mut builder_channel, B128::ZERO, n_vars, |_| [B128::ZERO; 2]);
				builder_channel
					.assert_zero(bound - contribution.value.clone())
					.expect("a difference of wires is recorded as a constraint");
				let shared = contribution.lambda.shared().expect("a sampled challenge is wires");
				let builder = shared.builder();
				let wires: crate::symbolic::ElemWires = std::array::from_fn(|_| builder.add_witness());
							let value = SymbolicElem::wires(&shared, wires);
				let public_at_point = fold_symbolic(public.clone(), &point);
				builder_channel
					.assert_zero(reduced - public_at_point * value.clone())
					.expect("a difference of wires is recorded as a constraint");
				outer_claims.borrow_mut().push(OuterClaim {
					segment: WitnessSegment::Public,
					r_x: contribution.r_x,
					lambda: contribution.lambda,
					point,
					value,
					value_wires: Some(wires),
				});
				contribution.value_wires.expect("a built contribution has wires")
			});
			trace_stage_with("public contribution reduced", "", Some(&probe));
			let claims = exported.map(|claim| {
				let DeferredWiringClaim { inputs, claimed } = claim;
				let elems = inputs
					.into_iter()
					.chain(iter::once(claimed))
					.collect::<Vec<_>>();
				(
					elems,
					ordered(outer_claims),
					public_value.expect("deferred: the contribution was reduced"),
				)
			});
			(builder_channel, statement, claims)
		};
		let inputs = first_input..builder_channel.shared().inputs().len();
		Ok(Self {
			channel: builder_channel,
			statement,
			claims,
			inputs,
		})
	}

	/// The query groups of a recording made with `groups` (VENDOR.md changes 41 and 43).
	pub fn take_query_groups(&mut self) -> Option<crate::QueryGroups> {
		self.channel.take_query_groups()
	}

	/// The inner statement as wires of the circuit, in inout order: the words the in-circuit
	/// transcript absorbed. The replay fills them with the statement the proof is replayed for.
	pub fn statement_wires(&self) -> Vec<Wire> {
		let shared = self.channel.shared();
		self.statement
			.iter()
			.map(|word| word.clone().to_wire(shared.builder()))
			.collect()
	}

	/// Ends the recording. The deferred claims are bound to fresh public wires, in the order
	/// `[inner claim | r_x | lambda | per segment: point, value]`. With `bind_statement` the
	/// statement is bound to public wires first (returned; the caller fills them); without it
	/// the statement stays on the wires of [`Self::statement_wires`].
	pub fn finish(self, bind_statement: bool) -> (ZkSlot, Vec<Wire>, Rc<crate::Shared>) {
		let Self {
			mut channel,
			statement,
			claims,
			inputs,
		} = self;
		let statement = if bind_statement {
			channel.bind_public(statement)
		} else {
			drop(statement);
			Vec::new()
		};
		let deferred = claims.map(|(elems, claims, public_value)| {
			let inner = channel.bind_public_elems(&elems);
			let outer = channel.bind_public_elems(&outer_claim_elems(&claims));
			Deferred {
				inner,
				outer,
				outer_values: [0, 1, 2]
					.map(|i| claims[i].value_wires.expect("a built claim has wires")),
				public_value,
				n_r_x: claims[0].r_x.len(),
				n_point: [0, 1, 2].map(|i| claims[i].point.len()),
			}
		});
		(ZkSlot { inputs, deferred }, statement, channel.into_shared())
	}
}

impl ZkRecursiveCircuit {
	/// Records the zero-knowledge verifier's run as a circuit of its own.
	pub fn build(
		verifier: ZKVerifier<StdHashSuite>,
		message: Option<&[u8]>,
		discharge: Discharge,
	) -> Result<Self, Error> {
		let shared = Rc::new(crate::Shared::new());
		let recording = ZkRecording::record(shared, &verifier, message, discharge)?;
		let (slot, statement, shared) = recording.finish(true);
		let recorded = crate::channel::build_shared(shared);
		Ok(Self {
			verifier,
			message: message.map(<[u8]>::to_vec),
			recorded,
			statement,
			slot,
		})
	}

	/// The compiled circuit.
	pub const fn circuit(&self) -> &Circuit {
		&self.recorded.circuit
	}

	/// The inner shape this circuit verifies.
	pub const fn inner(&self) -> &ZKVerifier<StdHashSuite> {
		&self.verifier
	}

	/// The compiled circuit and the inventory of wires a witness supplies.
	pub const fn recorded(&self) -> &Recorded {
		&self.recorded
	}

	/// The public wires carrying the inner statement, in inout order.
	pub fn statement(&self) -> &[Wire] {
		&self.statement
	}

	/// Number of public words after the statement: the deferred claims.
	pub fn n_deferred_words(&self) -> usize {
		self.slot.n_deferred_words()
	}

	/// The slot of the one verification this circuit holds.
	pub const fn slot(&self) -> &ZkSlot {
		&self.slot
	}

	/// Checks the deferred claims read off the outer statement `[inner statement | claims]`.
	pub fn check_deferred(&self, outer_inout: &[Word]) -> Result<(), Error> {
		let expected = self.statement.len() + self.slot.n_deferred_words();
		if outer_inout.len() != expected {
			return Err(Error::StatementLength {
				expected,
				actual: outer_inout.len(),
			});
		}
		self.slot
			.check_deferred(&self.verifier, &outer_inout[self.statement.len()..])
	}

	/// Fills the witness that satisfies this circuit for one inner zero-knowledge proof.
	///
	/// Returns [`Error::Unsatisfied`] when the replayed values leave the circuit unsatisfied.
	pub fn witness(&self, inout: &[Word], proof: Vec<u8>) -> Result<ValueVec, Error> {
		let mut filler = self.fill(inout, proof)?;
		self.recorded
			.circuit
			.populate_wire_witness(&mut filler)
			.map_err(Error::Unsatisfied)?;
		Ok(filler.into_value_vec())
	}

	/// Replays the proof into a filler without checking the circuit.
	pub fn fill(&self, inout: &[Word], proof: Vec<u8>) -> Result<WitnessFiller<'_>, Error> {
		if inout.len() != self.statement.len() {
			return Err(Error::StatementLength {
				expected: self.statement.len(),
				actual: inout.len(),
			});
		}
		let mut filler = self.recorded.circuit.new_witness_filler();
		for (&wire, &word) in iter::zip(&self.statement, inout) {
			filler[wire] = word;
		}
		self.slot.fill(
			&self.verifier,
			self.message.as_deref(),
			&self.recorded.inputs,
			&mut filler,
			inout,
			proof,
		)?;
		Ok(filler)
	}
}

impl ZkSlot {
	/// Number of public words this verification's deferred claims occupy.
	pub fn n_deferred_words(&self) -> usize {
		self.deferred
			.as_ref()
			.map_or(0, |deferred| deferred.inner.len() + deferred.outer.len())
	}

	/// Where the claims sit among the deferred public elements (Yugen local change, VENDOR.md
	/// change 15): the number of inputs of the inner wiring claim, the length of the wrapper's
	/// `r_x`, and the length of each segment's point (public, precommit, private). The elements
	/// are `inner inputs | inner value | r_x | lambda | per segment: point, value`.
	pub fn claim_layout(&self) -> Option<(usize, usize, [usize; 3])> {
		self.deferred
			.as_ref()
			.map(|deferred| (deferred.inner.len() / crate::symbolic::ELEM_WIRES - 1, deferred.n_r_x, deferred.n_point))
	}

	/// The public wires of the deferred claims, in order.
	pub fn deferred_wires(&self) -> Vec<Wire> {
		self.deferred.as_ref().map_or_else(Vec::new, |deferred| {
			deferred.inner.iter().chain(&deferred.outer).copied().collect()
		})
	}

	/// Checks this verification's deferred claims, given as the words of its public wires:
	/// one native evaluation of the inner wiring multilinear and three passes over the
	/// wrapper's constraints.
	pub fn check_deferred(
		&self,
		verifier: &ZKVerifier<StdHashSuite>,
		claim_words: &[Word],
	) -> Result<(), Error> {
		let Some(deferred) = &self.deferred else {
			return Err(Error::NothingDeferred);
		};
		let expected = deferred.inner.len() + deferred.outer.len();
		if claim_words.len() != expected {
			return Err(Error::StatementLength {
				expected,
				actual: claim_words.len(),
			});
		}
		let elems = |words: &[Word]| {
			let (pairs, _) = words.as_chunks::<{ crate::symbolic::ELEM_WIRES }>();
			pairs
				.iter()
				.map(|pair| crate::symbolic::elem_of_words(pair))
				.collect::<Vec<_>>()
		};
		let (inner_words, outer_words) = claim_words.split_at(deferred.inner.len());

		// The inner proof's wiring claim: one evaluation of the inner wiring multilinear.
		let inner = elems(inner_words);
		let (claimed, inputs) = inner.split_last().expect("a claim holds its evaluation");
		DeferredWiringClaim {
			inputs: inputs.to_vec(),
			claimed: *claimed,
		}
		.check(verifier.inner_iop_verifier().wiring())
		.map_err(binius_verifier::Error::from)?;

		// The wrapper's three wiring evaluations: one pass over the wrapper's constraints each.
		let outer = elems(outer_words);
		let (r_x, rest) = outer.split_at(deferred.n_r_x);
		let (lambda, mut rest) = rest.split_first().expect("layout fixed at build");
		let r_x_tensor = eq_ind_partial_eval_scalars(r_x);
		let cs = verifier.outer_iop_verifier().constraint_system();
		for (segment, n_point) in iter::zip(SEGMENTS, deferred.n_point) {
			let (point, tail) = rest.split_at(n_point);
			let (value, tail) = tail.split_first().expect("layout fixed at build");
			rest = tail;
			let evaluated = wiring::evaluate_segment_wiring_mle(
				cs.mul_constraints(),
				segment,
				lambda,
				&r_x_tensor,
				point,
			);
			if evaluated != *value {
				return Err(Error::Outer(format!(
					"the deferred wiring evaluation of the wrapper's {segment:?} segment does not hold"
				)));
			}
		}
		Ok(())
	}

	/// Replays one proof into `filler`: every recorded input wire of this verification, the
	/// statement words the transcript absorbed, and the claims on their public wires.
	/// `inventory` is the builder's whole inventory of recorded inputs ([`Recorded::inputs`]).
	pub fn fill(
		&self,
		verifier: &ZKVerifier<StdHashSuite>,
		message: Option<&[u8]>,
		inventory: &[crate::shared::Input],
		filler: &mut WitnessFiller<'_>,
		inout: &[Word],
		proof: Vec<u8>,
	) -> Result<(), Error> {
		self.fill_with(verifier, message, inventory, filler, inout, proof, None).map(|_| ())
	}

	/// [`Self::fill`] for a recording with query groups (VENDOR.md changes 41 and 43): fills
	/// the residue and returns the openings the groups' witnesses are made of
	/// (`QueryGroups::witness`, after the residue's wire witness is populated).
	#[allow(clippy::too_many_arguments)]
	pub fn fill_groups(
		&self,
		verifier: &ZKVerifier<StdHashSuite>,
		message: Option<&[u8]>,
		inventory: &[crate::shared::Input],
		filler: &mut WitnessFiller<'_>,
		inout: &[Word],
		proof: Vec<u8>,
		unit: usize,
	) -> Result<crate::GroupFill, Error> {
		Ok(self
			.fill_with(verifier, message, inventory, filler, inout, proof, Some(unit))?
			.expect("the replay kept the groups' openings"))
	}

	#[allow(clippy::too_many_arguments)]
	fn fill_with(
		&self,
		verifier: &ZKVerifier<StdHashSuite>,
		message: Option<&[u8]>,
		inventory: &[crate::shared::Input],
		filler: &mut WitnessFiller<'_>,
		inout: &[Word],
		proof: Vec<u8>,
		groups: Option<usize>,
	) -> Result<Option<crate::GroupFill>, Error> {
		let mut transcript = VerifierTranscript::new(StdChallenger::default(), proof);
		// Yugen (VENDOR.md change 31): the proof opens with its salt.
		let salt = match message {
			Some(message) => Some(transcript.bind_statement(message).map_err(|e| Error::Verifier(binius_verifier::Error::Transcript(e)))?),
			None => None,
		};
		let claim = {
			let mut filler_channel = WitnessFillerChannel::<_, StdChallenger, StdHashSuite>::new(
				&mut transcript,
				&mut *filler,
				inventory[self.inputs.clone()].to_vec(),
			);
			if let Some(salt) = &salt {
				filler_channel.fill_proof_salt(salt);
			}
			if let Some(unit) = groups {
				filler_channel.fill_query_groups(unit);
			}
			let channel = verifier.basefold_compiler().create_channel(filler_channel);
			let mut wrapped = ZKWrappedVerifierChannel::new(
				channel,
				verifier.outer_iop_verifier(),
				verifier.outer_layout_arc(),
			)
			.map_err(|error| Error::Outer(error.to_string()))?;

			let statement = wrapped.observe_words(inout);
			let claim = verifier
				.inner_iop_verifier()
				.verify(&statement, &mut wrapped)?;
			let public = |elem| {
				wrapped
					.public_value(elem)
					.expect("a public claim and its inputs are public wires")
			};
			let values = claim
				.inputs
				.iter()
				.map(public)
				.chain(iter::once(public(&claim.claimed)))
				.collect::<Vec<B128>>();

			// The wrapper's verifier and the opening run natively here; the circuit checks them.
			// The two wiring evaluations are computed natively and recorded for the wires that
			// carry them.
			let (mut channel, precommit_oracle, public, _generator) = wrapped.into_parts();
			let outer_claims = Rc::new(RefCell::new(Vec::<OuterClaim<B128>>::new()));
			let contribution = RefCell::new(None::<PublicContribution<B128>>);
			let outer = verifier.outer_iop_verifier();
			let mul_constraints: Rc<[_]> = outer.constraint_system().mul_constraints().into();
			let tensor = std::cell::OnceCell::<Rc<[B128]>>::new();
			let r_x_tensor =
				|r_x: &[B128]| Rc::clone(tensor.get_or_init(|| eq_ind_partial_eval_scalars(r_x).into()));
			outer
				.verify_with_wiring(
					precommit_oracle,
					&mut channel,
					|r_x, lambda| {
						let value = wiring::evaluate_wiring_mle_public(
							&mul_constraints,
							&public,
							lambda,
							&r_x_tensor(r_x),
						);
						*contribution.borrow_mut() = Some(PublicContribution {
							r_x: r_x.to_vec(),
							lambda: *lambda,
							value,
							value_wires: None,
						});
						value
					},
					|segment, r_x, lambda| {
						let evaluate = wiring::eval_transparent(
							mul_constraints.clone(),
							segment,
							r_x_tensor(r_x),
							*lambda,
						);
						let claims = Rc::clone(&outer_claims);
						let (r_x, lambda) = (r_x.to_vec(), *lambda);
						Box::new(move |point: &[B128]| {
							let value = evaluate(point);
							claims.borrow_mut().push(OuterClaim {
								segment,
								r_x: r_x.clone(),
								lambda,
								point: point.to_vec(),
								value,
								value_wires: None,
							});
							value
						})
					},
					public.len(),
				)
				.map_err(|error| Error::Outer(error.to_string()))?;
			let mut filler_channel = channel.finish()?;
			let contribution = contribution.into_inner().expect("the outer verifier ran");
			if self.deferred.is_some() {
				// The sumcheck for the public segment's contribution, on the transcript past the
				// end of the proof; this replay is its prover.
				let n_vars = public.len().ilog2() as usize;
				let prover = RefCell::new(PublicSumcheckProver::new(
					&mul_constraints,
					public,
					&contribution.r_x,
					contribution.lambda,
				));
				let (_, _, point) =
					public_sumcheck(&mut filler_channel, contribution.value, n_vars, |challenge| {
						prover.borrow_mut().message(challenge)
					});
				let value = prover
					.into_inner()
					.finish(point.last().expect("the public segment is not a single slot"));
				outer_claims.borrow_mut().push(OuterClaim {
					segment: WitnessSegment::Public,
					r_x: contribution.r_x.clone(),
					lambda: contribution.lambda,
					point,
					value,
					value_wires: None,
				});
			}
			let group_fill = filler_channel.take_group_fill();
			filler_channel.finish();
			(values, outer_claims, contribution.value, group_fill)
		};
		let (inner_claim, outer_claims, public_value, group_fill) = claim;

		if let Some(deferred) = &self.deferred {
			let outer_claims = ordered(outer_claims);
			let words = |elems: &[B128]| {
				elems
					.iter()
					.flat_map(|elem| crate::symbolic::elem_words(*elem))
					.map(Word)
					.collect::<Vec<_>>()
			};
			for (&wire, word) in iter::zip(&deferred.inner, words(&inner_claim)) {
				filler[wire] = word;
			}
			for (&wire, word) in iter::zip(&deferred.outer, words(&outer_claim_elems(&outer_claims)))
			{
				filler[wire] = word;
			}
			for (wires, claim) in iter::zip(deferred.outer_values, &outer_claims) {
				for (wire, word) in iter::zip(wires, words(&[claim.value])) {
					filler[wire] = word;
				}
			}
			for (wire, word) in iter::zip(deferred.public_value, words(&[public_value])) {
				filler[wire] = word;
			}
		}
		Ok(group_fill)
	}
}
