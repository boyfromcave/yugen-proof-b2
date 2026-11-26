// Copyright 2025 Irreducible Inc.
// Copyright 2026 The Binius Developers
//! Circuit representation in the evaluation form.
//!
//! The main purpose of the evaluation form is to evaluate and assign the intermediate witness
//! values. Those are also referred as internal wires.

mod assertion;
mod batch;
mod builder;
mod const_eval;
mod exec;
mod opcode;
mod scalar;
#[cfg(test)]
mod tests;

pub use assertion::MAX_ASSERTION_FAILURES;
use batch::BatchExecutionContext;
pub use batch::BatchPopulateError;
use binius_core::{ValueIndex, ValueVec, ValueVecLayout, Word};
use binius_utils::strided_array::StridedArray2DViewMut;
pub use builder::BytecodeBuilder;
pub use const_eval::evaluate_gate_constants;
use cranelift_entity::{EntitySet, SecondaryMap};
use exec::Executor;
use scalar::ExecutionContext;

use crate::{
	artifact::witness::PopulateError,
	ir::{Gate, GateGraph, Wire, hints::HintRegistry, path::PathSpecTree},
};

/// Compiled evaluation form for circuit witness computation
pub struct EvalForm {
	/// Compiled bytecode instructions
	bytecode: Vec<u8>,
	/// Number of evaluation instructions
	n_eval_insn: usize,
	/// Registered hint handlers
	hint_registry: HintRegistry,
}

impl EvalForm {
	/// Build the evaluation form from the gate graph.
	///
	/// `surviving` names the gates the compiler passes kept, a subset of the graph's gates. A
	/// gate left out of it emits no bytecode, so its output wires are never written; the passes
	/// guarantee no surviving gate reads them and none of them is committed.
	///
	/// The registry already holds every hint the circuit called.
	/// Emission only reads it to resolve each gate's arity.
	pub(crate) fn build(
		gate_graph: &GateGraph,
		surviving: &EntitySet<Gate>,
		wire_mapping: &SecondaryMap<Wire, ValueIndex>,
		layout: &ValueVecLayout,
		hint_registry: HintRegistry,
	) -> Self {
		let mut builder = BytecodeBuilder::new();

		// Combined wire to register mapping
		// The mapping is dense over wires, so index it rather than probing for an entry.
		//
		// The interpreter addresses the value vector as a flat register file, scratch tail and
		// all, so a wire's segment and index are resolved to one position here rather than on
		// every load and store.
		//
		// Invariant: every wire the graph holds was given a value index before this runs.
		//
		// Invariant: a register index is four bytes on the wire.
		let wire_to_reg = |wire: Wire| -> u32 {
			let word_offset = layout.word_offset(wire_mapping[wire]);
			debug_assert!(word_offset <= u32::MAX as usize, "a register index fits in four bytes");
			word_offset as u32
		};

		// Build bytecode for each surviving gate
		for gate_id in surviving.iter() {
			gate_id.emit_bytecode(gate_graph, &mut builder, wire_to_reg, &hint_registry);
		}

		let (bytecode, n_eval_insn) = builder.finalize();
		EvalForm {
			bytecode,
			n_eval_insn,
			hint_registry,
		}
	}

	/// Execute the evaluation form to populate witness values
	pub fn evaluate(
		&self,
		value_vec: &mut ValueVec,
		path_spec_tree: Option<&PathSpecTree>,
	) -> Result<(), PopulateError> {
		let mut ctx = ExecutionContext::new(value_vec);
		self.executor().run(&mut ctx);
		ctx.check_assertions(path_spec_tree)
	}

	/// Execute the evaluation form over a batch of instances at once.
	///
	/// `values` is the transposed value array: rows are value-vector indices and columns are
	/// instances. The constant and input rows must already be populated for every instance. This
	/// is the structure-of-arrays counterpart to [`Self::evaluate`].
	pub fn evaluate_batched(
		&self,
		values: &mut StridedArray2DViewMut<'_, Word>,
		path_spec_tree: Option<&PathSpecTree>,
	) -> Result<(), BatchPopulateError> {
		let mut ctx = BatchExecutionContext::new(values);
		self.executor().run(&mut ctx);
		ctx.check_assertions(path_spec_tree)
	}

	/// The form as stored data (Yugen local change, VENDOR.md change 23).
	pub(crate) fn to_stored(&self, layout: ValueVecLayout, constants: Vec<Word>) -> StoredEval {
		StoredEval {
			layout,
			constants,
			bytecode: self.bytecode.clone(),
			n_eval_insn: self.n_eval_insn,
			hint_names: self.hint_registry.names(),
		}
	}

	/// A fresh executor over this form's bytecode, with its cursor at the first instruction.
	fn executor(&self) -> Executor<'_> {
		Executor::new(&self.bytecode, &self.hint_registry)
	}

	/// Get the number of evaluation instructions
	pub const fn n_eval_insn(&self) -> usize {
		self.n_eval_insn
	}
}

/// A circuit's evaluation form as plain data (Yugen local change, VENDOR.md change 23): what a
/// process needs to fill a witness without the circuit builder, its gate graph or a
/// [`Circuit`](crate::Circuit). Obtained from [`Circuit::stored_eval`](crate::Circuit::stored_eval).
///
/// The bytecode addresses the value vector by flat position and is not checked here: a stored
/// form must be authenticated before it is evaluated.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StoredEval {
	/// The value vector's layout, scratch tail included.
	pub layout: ValueVecLayout,
	/// The circuit's constants, in order.
	pub constants: Vec<Word>,
	/// The compiled instructions.
	pub bytecode: Vec<u8>,
	/// The number of evaluation instructions.
	pub n_eval_insn: usize,
	/// The names of the hints the instructions call; the evaluating process must register each.
	pub hint_names: Vec<String>,
}

impl StoredEval {
	/// An empty value vector of this circuit, with its scratch tail. The caller sets the input
	/// words by flat position ([`ValueVec::word_mut`]; positions from
	/// [`Circuit::witness_row`](crate::Circuit::witness_row)), then calls [`Self::evaluate`].
	pub fn new_value_vec(&self) -> ValueVec {
		ValueVec::new(&self.layout)
	}

	/// Fills the constants and every gate-derived word, as
	/// [`Circuit::populate_wire_witness`](crate::Circuit::populate_wire_witness) does.
	///
	/// # Panics
	///
	/// Panics if `hints` lacks a hint the instructions call.
	pub fn evaluate(&self, values: &mut ValueVec, hints: &HintRegistry) -> Result<(), PopulateError> {
		for name in &self.hint_names {
			assert!(hints.contains(name), "hint {name} is not registered");
		}
		for (index, constant) in self.constants.iter().enumerate() {
			values[ValueIndex::constant(index as u32)] = *constant;
		}
		let mut ctx = ExecutionContext::new(values);
		Executor::new(&self.bytecode, hints).run(&mut ctx);
		ctx.check_assertions(None)
	}
}
