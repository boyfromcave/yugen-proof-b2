//! One compiled slot circuit used `K` times in a larger constraint system (parameters task
//! B-7), and the wiring evaluation of such a system at the cost of one slot (task D-4).
//!
//! A node circuit is a small *main* circuit (the bundle statement) and `K` copies of one *slot*
//! circuit (the verifier of a leaf proof, or of a child node proof). Building the `K` copies in
//! one `CircuitBuilder` holds the gate graph of all of them (about 8 GB per leaf slot while the
//! compiler runs). Here the slot is built and compiled **once**, and its constraint system is
//! copied `K` times with shifted indices:
//!
//! ```text
//! private words:  [ block 0 | block 1 | ... | block K-1 ][ main ]     block = [slot inout | slot private], 2^log_block words apart
//! rows, per operation:  [ slot 0 | slot 1 | ... | slot K-1 ][ main ]  2^log_rows[op] rows apart
//! constants:      main's, then the slot's that main does not hold
//! inout:          main's
//! ```
//!
//! The slot's inout words become private words of the whole; the main circuit reads them
//! through *links*: a private word of main that is declared to be word `j` of slot `k`'s inout.
//! The result is an ordinary Binius64 constraint system: the pinned prover and verifier run on it
//! unchanged, and it is satisfied exactly when main and every slot are satisfied on the linked
//! words.
//!
//! Because every copy sits at the same offsets inside its block, the wiring multilinear of the
//! whole is
//!
//! ```text
//! W = W_main + sum over operations t of  F_t * H_slot,t(low, r_y[..log_block], r_x[..log_rows_t])        (private words)
//!            + sum over operations t of  G_t * P_slot,t(low, r_y[..log_public], r_x[..log_rows_t])       (constants)
//! F_t = sum over k < K of eq(r_x[log_rows_t..], k) * eq(r_y[log_block..], k),    G_t = sum over k < K of eq(r_x[log_rows_t..], k)
//! ```
//!
//! so a verifier evaluates one slot and main, whatever `K` is ([`StampedWiring`]).

use binius_core::{
	constraint_system::{
		AndConstraint, BmulConstraint, ConstraintSystem, ImulConstraint, InoutSegment, Operand,
		ShiftedValueIndex, ValueIndex, ValueSegment, ValueVec, ZeroConstraint,
	},
	word::Word,
};
use binius_field::Field;
use binius_math::{line::extrapolate_line, multilinear::eq::eq_ind_zero};
use binius_verifier::{config::B128, reduction::log_constraint_point};

use crate::wiring::{Term, TermTable, for_each_operand, low_address, segment_terms, split_point};

/// Private word `main_private` of the main circuit is inout word `slot_inout` of slot `slot`.
#[derive(Clone, Copy, Debug)]
pub struct Link {
	pub main_private: u32,
	pub slot: usize,
	pub slot_inout: u32,
}

/// Where the parts of a stamped system sit.
#[derive(Clone, Debug)]
pub struct Layout {
	pub k: usize,
	/// A slot's block of private words is `2^log_block` words.
	pub log_block: usize,
	/// A slot's rows of each operation (`[zero, bitand, intmul, binmul]`) are `2^log_rows` apart.
	pub log_rows: [usize; 4],
	/// First row of main's constraints, per operation.
	pub main_rows: [usize; 4],
	/// Main's private word `p` sits at private index `main_private + p`, unless it is linked.
	pub main_private: usize,
	pub n_private: usize,
	slot_n_inout: usize,
	/// The slot's first `n_own` inout words are words of its block; the others are *shared*.
	n_own: usize,
	slot_n_private: usize,
	/// A block is `[slot private | own inout]` (in place of `[own inout | slot private]`): a
	/// slot that is itself a stamped system keeps its own blocks aligned inside the block.
	private_first: bool,
	/// Shared inout word `n_own + i` of every copy is main's private word `shared[i]`
	/// (parameters section 14: the words every query group reads).
	shared: Vec<u32>,
	/// Slot constant `i` is constant `slot_constants[i]` of the whole.
	slot_constants: Vec<u32>,
	/// Linked private words of main, by index: `(slot, slot inout index)`.
	links: std::collections::HashMap<u32, (usize, u32)>,
	/// Main constant `i` is constant `main_constants[i]` of the whole (empty: the same index).
	main_constants: Vec<u32>,
	/// The stated sizes and constant table of a padded system ([`Pad`]).
	pad: Option<Pad>,
}

/// Stated sizes and a stated constant table for a stamped system (parameters section 17.2, the
/// one merge shape). A verifier reads of the system it verifies, besides the wiring vector:
/// the number of row variables of each operation, the number of private words, the number of
/// public words and the constants in order. Two systems padded with the same `Pad` and with
/// the same number of inout words are therefore verified by one and the same verifier circuit
/// with the wiring claim deferred, whatever their constraints are.
///
/// * `rows[t]`: the whole has exactly this many rows of operation `t`; the rows after main's
///   are empty (a row without operand terms holds on every witness).
/// * `n_private`: the whole has exactly this many private words; the words after main's are
///   named by no constraint.
/// * `constants`: the whole's constants, in this order. Every constant of main and of the
///   slot must occur in it; a word may occur more than once (zeros fill the table to a stated
///   length) and the first occurrence is the one constraints name.
///
/// Provenance: Original (the Ycash developers, 2026); it relates to the padded operation
/// matrices of the pinned verifier (`reduction::padding_scales`), which already reads a
/// system's row counts through their logarithms only.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pad {
	pub rows: [usize; 4],
	pub n_private: usize,
	pub constants: Vec<Word>,
}

impl Pad {
	/// Fixed-length words of the pad, for a file and for the key digest.
	pub fn words(&self) -> Vec<u64> {
		let mut out = self.rows.iter().map(|&n| n as u64).collect::<Vec<_>>();
		out.push(self.n_private as u64);
		out.push(self.constants.len() as u64);
		out.extend(self.constants.iter().map(|word| word.as_u64()));
		out
	}

	pub fn from_words(words: &[u64]) -> Self {
		let rows = std::array::from_fn(|t| words[t] as usize);
		let n = words[5] as usize;
		assert_eq!(words.len(), 6 + n);
		Self { rows, n_private: words[4] as usize, constants: words[6..].iter().map(|&w| Word::from_u64(w)).collect() }
	}
}

fn log2_ceil(n: usize) -> usize {
	n.max(1).next_power_of_two().trailing_zeros() as usize
}

fn counts(cs: &ConstraintSystem) -> [usize; 4] {
	[cs.zero_constraints.len(), cs.and_constraints.len(), cs.imul_constraints.len(), cs.bmul_constraints.len()]
}

/// Where a word a slot's constraint names sits in the whole.
enum Place {
	Constant(u32),
	/// Offset in the copy's block.
	Block(u32),
	/// A private word of the whole, the same for every copy.
	Whole(u32),
}

impl Layout {
	pub fn new(main: &ConstraintSystem, slot: &ConstraintSystem, k: usize, links: &[Link]) -> Self {
		Self::with_shared(main, slot, k, links, &[], false)
	}

	/// [`Self::new`] with *shared* words: the slot's last `shared.len()` inout words are, for
	/// every copy, the private words `shared[i]` of main (they take no place in a block), and
	/// with the choice of the block's order (`private_first`).
	pub fn with_shared(main: &ConstraintSystem, slot: &ConstraintSystem, k: usize, links: &[Link], shared: &[u32], private_first: bool) -> Self {
		Self::with_pad(main, slot, k, links, shared, private_first, None)
	}

	/// [`Self::with_shared`] with stated sizes and a stated constant table ([`Pad`]).
	pub fn with_pad(main: &ConstraintSystem, slot: &ConstraintSystem, k: usize, links: &[Link], shared: &[u32], private_first: bool, pad: Option<&Pad>) -> Self {
		assert!(k >= 1);
		assert!(shared.len() <= slot.n_inout && shared.iter().all(|&p| (p as usize) < main.n_private));
		let n_own = slot.n_inout - shared.len();
		let slot_words = n_own + slot.n_private;
		let log_block = log2_ceil(slot_words);
		let slot_counts = counts(slot);
		let log_rows = slot_counts.map(log2_ceil);
		// An operation the slot has no rows of gives the slots no rows of it, at any `k`: main's
		// rows of it start at 0 (before this, at `k - 1`, which a stated row count of 0 refused,
		// so no capacity above 1 could be planned in the uniform layout; k = 1 is unchanged).
		let main_rows = std::array::from_fn(|t| if slot_counts[t] == 0 { 0 } else { ((k - 1) << log_rows[t]) + slot_counts[t] });
		let main_private = ((k - 1) << log_block) + slot_words;
		let (main_constants, slot_constants) = match pad {
			Some(pad) => {
				let mut position = std::collections::HashMap::<u64, u32>::new();
				for (i, word) in pad.constants.iter().enumerate() {
					position.entry(word.as_u64()).or_insert(i as u32);
				}
				let find = |word: &Word| *position.get(&word.as_u64()).unwrap_or_else(|| panic!("the constant table lacks the word {:#x}", word.as_u64()));
				(main.constants.iter().map(find).collect::<Vec<u32>>(), slot.constants.iter().map(find).collect::<Vec<u32>>())
			}
			None => {
				let mut constants = main.constants.clone();
				let mut position = constants
					.iter()
					.enumerate()
					.map(|(i, word)| (word.as_u64(), i as u32))
					.collect::<std::collections::HashMap<_, _>>();
				let slot_constants = slot
					.constants
					.iter()
					.map(|word| {
						*position.entry(word.as_u64()).or_insert_with(|| {
							constants.push(*word);
							(constants.len() - 1) as u32
						})
					})
					.collect();
				(Vec::new(), slot_constants)
			}
		};
		let n_private = main_private + main.n_private;
		if let Some(pad) = pad {
			assert!(n_private <= pad.n_private, "the system has {n_private} private words, over the stated {}", pad.n_private);
			let main_counts = counts(main);
			for t in 0..4 {
				assert!(main_rows[t] + main_counts[t] <= pad.rows[t], "operation {t} has {} rows ({main_rows:?} + {main_counts:?}, slot {slot_counts:?}, k {k}), over the stated {:?}", main_rows[t] + main_counts[t], pad.rows);
			}
		}
		let links = links
			.iter()
			.map(|link| {
				assert!(link.slot < k && (link.slot_inout as usize) < n_own);
				assert!((link.main_private as usize) < main.n_private);
				(link.main_private, (link.slot, link.slot_inout))
			})
			.collect();
		Self {
			k,
			log_block,
			log_rows,
			main_rows,
			main_private,
			n_private: pad.map_or(n_private, |pad| pad.n_private),
			slot_n_inout: slot.n_inout,
			n_own,
			slot_n_private: slot.n_private,
			private_first,
			shared: shared.to_vec(),
			slot_constants,
			links,
			main_constants,
			pad: pad.cloned(),
		}
	}

	/// The constants of the whole: main's, then the slot's that main does not hold.
	fn constants(&self, main: &ConstraintSystem, slot: &ConstraintSystem) -> Vec<Word> {
		if let Some(pad) = &self.pad {
			return pad.constants.clone();
		}
		let mut constants = main.constants.clone();
		for (i, &at) in self.slot_constants.iter().enumerate() {
			if at as usize >= constants.len() {
				assert_eq!(at as usize, constants.len());
				constants.push(slot.constants[i]);
			}
		}
		constants
	}

	fn main_index(&self, index: ValueIndex) -> ValueIndex {
		match index.segment() {
			ValueSegment::Private => match self.links.get(&index.index()) {
				Some(&(slot, inout)) => ValueIndex::private(((slot << self.log_block) as u32) + self.own_offset(inout)),
				None => ValueIndex::private(self.main_private as u32 + index.index()),
			},
			ValueSegment::Constant if !self.main_constants.is_empty() => ValueIndex::constant(self.main_constants[index.index() as usize]),
			_ => index,
		}
	}

	/// Offset in a block of the slot's own inout word `i`.
	fn own_offset(&self, i: u32) -> u32 {
		if self.private_first { self.slot_n_private as u32 + i } else { i }
	}

	/// Offset in a block of the slot's private word `p`.
	fn private_offset(&self, p: u32) -> u32 {
		if self.private_first { p } else { self.n_own as u32 + p }
	}

	fn place(&self, index: ValueIndex) -> Place {
		let i = index.index();
		match index.segment() {
			ValueSegment::Constant => Place::Constant(self.slot_constants[i as usize]),
			ValueSegment::InOut if (i as usize) < self.n_own => Place::Block(self.own_offset(i)),
			ValueSegment::InOut => Place::Whole(self.main_index(ValueIndex::private(self.shared[i as usize - self.n_own])).index()),
			ValueSegment::Private => Place::Block(self.private_offset(i)),
			ValueSegment::Scratch => panic!("a constraint names no scratch word"),
		}
	}

	/// The index in the whole of a slot-local index, without the block offset (a layout
	/// without shared words).
	fn slot_index(&self, index: ValueIndex) -> ValueIndex {
		match self.place(index) {
			Place::Constant(c) => ValueIndex::constant(c),
			Place::Block(offset) => ValueIndex::private(offset),
			Place::Whole(_) => panic!("this reader does not take shared words: use the pieces"),
		}
	}

	fn map_operand(operand: &Operand, map: impl Fn(ValueIndex) -> ValueIndex) -> Operand {
		operand
			.iter()
			.map(|term| ShiftedValueIndex::new(map(term.value_index), term.shift_seq))
			.collect()
	}

	fn in_block(&self, k: usize) -> impl Fn(ValueIndex) -> ValueIndex + '_ {
		move |index| match self.place(index) {
			Place::Constant(c) => ValueIndex::constant(c),
			Place::Block(offset) => ValueIndex::private(((k << self.log_block) as u32) + offset),
			Place::Whole(at) => ValueIndex::private(at),
		}
	}

	/// The whole constraint system. With `with_slots = false` the slots' rows are left empty:
	/// main's constraints alone, at their places in the whole.
	pub fn system(&self, main: &ConstraintSystem, slot: &ConstraintSystem, with_slots: bool) -> ConstraintSystem {
		fn place<C: RowLike<A>, const A: usize>(
			layout: &Layout,
			t: usize,
			main: &[C],
			slot: &[C],
			with_slots: bool,
		) -> Vec<C> {
			let stated = layout.pad.as_ref().map_or(0, |pad| pad.rows[t]);
			if main.is_empty() && slot.is_empty() && stated == 0 {
				return Vec::new();
			}
			// A padded system has its stated number of rows: the rows after main's are empty.
			let n = (layout.main_rows[t] + main.len()).max(stated);
			let mut out = Vec::with_capacity(n);
			out.resize_with(n, || C::make(std::array::from_fn(|_| Vec::new())));
			if with_slots {
				for k in 0..layout.k {
					let map = layout.in_block(k);
					for (row, constraint) in slot.iter().enumerate() {
						out[(k << layout.log_rows[t]) + row] =
							C::make(std::array::from_fn(|i| Layout::map_operand(&constraint.ops()[i], &map)));
					}
				}
			}
			for (row, constraint) in main.iter().enumerate() {
				out[layout.main_rows[t] + row] = C::make(std::array::from_fn(|i| {
					Layout::map_operand(&constraint.ops()[i], |index| layout.main_index(index))
				}));
			}
			out
		}
		ConstraintSystem {
			constants: self.constants(main, slot),
			n_inout: main.n_inout,
			n_private: self.n_private,
			zero_constraints: place(self, 0, &main.zero_constraints, &slot.zero_constraints, with_slots),
			and_constraints: place(self, 1, &main.and_constraints, &slot.and_constraints, with_slots),
			imul_constraints: place(self, 2, &main.imul_constraints, &slot.imul_constraints, with_slots),
			bmul_constraints: place(self, 3, &main.bmul_constraints, &slot.bmul_constraints, with_slots),
		}
	}

	/// The value vector of the whole from main's (its linked words already hold the slots'
	/// inout values) and each slot's `(inout, private)` words.
	pub fn values(&self, whole: &ConstraintSystem, main: &ValueVec, slots: &[(&[Word], &[Word])]) -> ValueVec {
		assert_eq!(slots.len(), self.k);
		let mut private = vec![Word::ZERO; self.n_private];
		for (k, (inout, rest)) in slots.iter().enumerate() {
			let at = k << self.log_block;
			assert_eq!(inout.len(), self.slot_n_inout);
			let own = &inout[..self.n_own];
			assert!(own.len() + rest.len() <= 1 << self.log_block);
			let (own_at, rest_at) = (at + self.own_offset(0) as usize, at + self.private_offset(0) as usize);
			private[own_at..own_at + own.len()].copy_from_slice(own);
			private[rest_at..rest_at + rest.len()].copy_from_slice(rest);
		}
		let rest = main.non_public();
		private[self.main_private..self.main_private + rest.len()].copy_from_slice(rest);
		whole.value_vec_from_data(main.inout(), &private)
	}
}

/// A constraint of any operation as its operands (the constraint types have no common
/// constructor).
trait RowLike<const A: usize>: Sized {
	fn ops(&self) -> &[Operand; A];
	fn make(operands: [Operand; A]) -> Self;
}

macro_rules! row_like {
	($ty:ident, $arity:literal) => {
		impl RowLike<$arity> for $ty {
			fn ops(&self) -> &[Operand; $arity] {
				&self.0
			}
			fn make(operands: [Operand; $arity]) -> Self {
				Self(operands)
			}
		}
	};
}
row_like!(ZeroConstraint, 1);
row_like!(AndConstraint, 3);
row_like!(ImulConstraint, 4);
row_like!(BmulConstraint, 6);

/// The wiring multilinear of a stamped system, evaluated from one slot and main.
pub struct StampedWiring {
	k: usize,
	log_block: usize,
	log_rows: [usize; 4],
	log_public_words: usize,
	log_segment_words: usize,
	main: [TermTable; 2],
	/// Per operation: the slot's terms on constants and on its block's words.
	slot: [[TermTable; 2]; 4],
}

impl StampedWiring {
	pub fn new(layout: &Layout, main: &ConstraintSystem, slot: &ConstraintSystem) -> Self {
		// Main's terms at their places in the whole: the whole system without the slots' rows.
		// Its counts are the whole's, so the segment widths are the whole's.
		let main_only = layout.system(main, slot, false);
		let log_public_words = main_only.log_public_words(InoutSegment::Public);
		let log_segment_words = main_only.log_segment_words(InoutSegment::Public);
		let log_rows = log_constraint_point(&main_only);
		let [public, hidden] = segment_terms(&main_only);
		let main_tables = [
			TermTable::new(public, log_public_words, log_rows),
			TermTable::new(hidden, log_segment_words, log_rows),
		];
		let mut terms: [[Vec<Term>; 2]; 4] = Default::default();
		for_each_operand(slot, |t, row, column, operand| {
			for term in operand {
				let local = layout.slot_index(term.value_index);
				let segment = usize::from(local.segment() == ValueSegment::Private);
				terms[t][segment].push(Term { row: row as u32, word: local.index(), low: low_address(column, term) });
			}
		});
		let mut t = 0;
		let slot_tables = terms.map(|[public, hidden]| {
			let tables = [
				TermTable::new(public, log_public_words, layout.log_rows[t]),
				TermTable::new(hidden, layout.log_block, layout.log_rows[t]),
			];
			t += 1;
			tables
		});
		Self {
			k: layout.k,
			log_block: layout.log_block,
			log_rows: layout.log_rows,
			log_public_words,
			log_segment_words,
			main: main_tables,
			slot: slot_tables,
		}
	}

	/// Terms read per evaluation: main's and one slot's.
	pub fn n_terms(&self) -> usize {
		self.main.iter().chain(self.slot.iter().flatten()).map(TermTable::n_terms).sum()
	}

	/// `vals` is `r_segment` followed by `low | r_y | r_x`, as `WiringInfo` reads it.
	pub fn call(&self, vals: &[B128]) -> B128 {
		let ((low, r_y, r_x), r_segment) = split_point(vals, self.log_segment_words);
		let mut public = self.main[0].eval(low, &r_y[..self.log_public_words], r_x);
		let mut hidden = self.main[1].eval(low, r_y, r_x);
		let eq_at = |point: &[B128], k: usize| {
			assert!(k >> point.len() == 0, "slot {k} outside the point");
			point
				.iter()
				.enumerate()
				.map(|(i, &p)| if k >> i & 1 == 1 { p } else { B128::ONE - p })
				.product::<B128>()
		};
		for t in 0..4 {
			let [slot_public, slot_hidden] = &self.slot[t];
			if slot_public.n_terms() + slot_hidden.n_terms() == 0 {
				continue;
			}
			let (x_low, x_high) = r_x.split_at(self.log_rows[t]);
			let (y_low, y_high) = r_y.split_at(self.log_block);
			let (mut f, mut g) = (B128::ZERO, B128::ZERO);
			for k in 0..self.k {
				let x = eq_at(x_high, k);
				g += x;
				f += x * eq_at(y_high, k);
			}
			public += g * slot_public.eval(low, &r_y[..self.log_public_words], x_low);
			hidden += f * slot_hidden.eval(low, y_low, x_low);
		}
		extrapolate_line(eq_ind_zero(&r_y[self.log_public_words..]) * public, hidden, r_segment)
	}
}

impl Layout {
	/// The wiring bit vector of the whole system as a batching family (`batch::Family::of_wiring`
	/// of the whole, with the same indices) that holds one slot's terms once: main's terms as
	/// they are, the slot's as terms repeated `k` times (parameters task C-4).
	pub fn family(&self, main: &ConstraintSystem, slot: &ConstraintSystem) -> crate::batch::Family {
		use crate::{batch::Stamped, wiring::LOG_TERM_BITS};
		let main_only = self.system(main, slot, false);
		let log_segment_words = main_only.log_segment_words(InoutSegment::Public);
		let log_rows = log_constraint_point(&main_only);
		let index = |segment: u128, term: &Term| {
			(u128::from(term.low) | u128::from(term.word) << LOG_TERM_BITS | u128::from(term.row) << (LOG_TERM_BITS + log_segment_words)) << 1
				| segment
		};
		let [public, hidden] = segment_terms(&main_only);
		let set = public.iter().map(|term| index(0, term)).chain(hidden.iter().map(|term| index(1, term))).collect::<Vec<_>>();
		let mut groups: [[Vec<u128>; 2]; 4] = Default::default();
		for_each_operand(slot, |t, row, column, operand| {
			for term in operand {
				let local = self.slot_index(term.value_index);
				let segment = usize::from(local.segment() == ValueSegment::Private);
				groups[t][segment].push(index(segment as u128, &Term { row: row as u32, word: local.index(), low: low_address(column, term) }));
			}
		});
		let word_field = 1 + LOG_TERM_BITS + self.log_block;
		let mut stamped = Vec::new();
		for (t, [public, hidden]) in groups.into_iter().enumerate() {
			let row_field = 1 + LOG_TERM_BITS + log_segment_words + self.log_rows[t];
			if !public.is_empty() {
				stamped.push(Stamped { set: 0, indices: public, k: self.k, fields: vec![row_field] });
			}
			if !hidden.is_empty() {
				stamped.push(Stamped { set: 0, indices: hidden, k: self.k, fields: vec![word_field, row_field] });
			}
		}
		crate::batch::Family { n_vars: 1 + LOG_TERM_BITS + log_segment_words + log_rows, sets: vec![set], stamped, phased: None }
	}
}

/// The segment of the words a [`Piece`]'s terms are on.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Seg {
	Constant,
	Inout,
	Private,
}

/// Terms of a constraint system in its own coordinates, with copies: one operation, one
/// segment. A term of the piece occurs once per copy `(yh, xh)`, on word
/// `term.word | yh << y_bits` (private words; a constant or inout word is `term.word`, and
/// `yh` is 0) and in row `term.row | xh << x_bits` of the operation. A plain system is
/// pieces of one copy ([`plain_pieces`]); a stamped system is the pieces [`Layout::pieces`]
/// returns, and may itself be the slot of another layout (parameters section 14).
pub struct Piece {
	pub t: usize,
	pub seg: Seg,
	pub y_bits: usize,
	pub x_bits: usize,
	pub terms: Vec<Term>,
	pub copies: Vec<(u32, u32)>,
}

/// The terms of a constraint system that is not stamped, as pieces.
pub fn plain_pieces(cs: &ConstraintSystem) -> Vec<Piece> {
	let log_rows = counts(cs).map(log2_ceil);
	let y_bits = log2_ceil(cs.n_private);
	let mut terms: [[Vec<Term>; 3]; 4] = Default::default();
	for_each_operand(cs, |t, row, column, operand| {
		for term in operand {
			let seg = match term.value_index.segment() {
				ValueSegment::Constant => 0,
				ValueSegment::InOut => 1,
				ValueSegment::Private => 2,
				ValueSegment::Scratch => panic!("a constraint names no scratch word"),
			};
			terms[t][seg].push(Term { row: row as u32, word: term.value_index.index(), low: low_address(column, term) });
		}
	});
	let mut pieces = Vec::new();
	for (t, by_seg) in terms.into_iter().enumerate() {
		for (seg, terms) in [Seg::Constant, Seg::Inout, Seg::Private].into_iter().zip(by_seg) {
			if !terms.is_empty() {
				pieces.push(Piece { t, seg, y_bits: if seg == Seg::Private { y_bits } else { 0 }, x_bits: log_rows[t], terms, copies: vec![(0, 0)] });
			}
		}
	}
	pieces
}

impl Layout {
	/// The terms of the whole system as pieces, from main's constraints and the slot's pieces
	/// (`plain_pieces(slot)`, or the pieces of the layout the slot was made by; such a slot
	/// needs `private_first`). The slot's terms are kept once: a slot piece of `c` copies
	/// becomes pieces of `k c` copies.
	pub fn pieces(&self, main: &ConstraintSystem, slot_pieces: Vec<Piece>) -> Vec<Piece> {
		let mut out = Vec::new();
		let block_mask = (1u32 << self.log_block) - 1;
		for piece in slot_pieces {
			let (t, xb) = (piece.t, piece.x_bits);
			assert!(xb <= self.log_rows[t]);
			let x_copies = |k: usize, xh: u32| ((k << (self.log_rows[t] - xb)) as u32) | xh;
			match piece.seg {
				Seg::Constant => {
					let terms = piece.terms.into_iter().map(|term| Term { word: self.slot_constants[term.word as usize], ..term }).collect();
					let copies = (0..self.k).flat_map(|k| piece.copies.iter().map(move |&(_, xh)| (0, x_copies(k, xh)))).collect();
					out.push(Piece { t, seg: Seg::Constant, y_bits: 0, x_bits: xb, terms, copies });
				}
				Seg::Private => {
					// In block coordinates: as it is when the block opens with the slot's
					// private words; shifted by the own inout words otherwise (one copy only).
					let (terms, y_bits, copies) = if self.private_first {
						assert!(piece.y_bits <= self.log_block);
						(piece.terms, piece.y_bits, piece.copies)
					} else {
						assert!(piece.copies == [(0, 0)], "a slot with copies of its own needs a private-first layout");
						(piece.terms.into_iter().map(|term| Term { word: self.private_offset(term.word), ..term }).collect(), self.log_block, piece.copies)
					};
					let copies = (0..self.k)
						.flat_map(|k| copies.iter().map(move |&(yh, xh)| (((k << (self.log_block - y_bits)) as u32) | yh, x_copies(k, xh))))
						.collect();
					out.push(Piece { t, seg: Seg::Private, y_bits, x_bits: xb, terms, copies });
				}
				Seg::Inout => {
					// The slot's public words: its own (words of the block) and the shared
					// ones (words of main, by the block of the whole they fall in).
					let mut own = Vec::new();
					let mut shared = std::collections::BTreeMap::<u32, Vec<Term>>::new();
					for term in piece.terms {
						match self.place(ValueIndex::inout(term.word)) {
							Place::Block(offset) => own.push(Term { word: offset, ..term }),
							Place::Whole(at) => shared.entry(at >> self.log_block).or_default().push(Term { word: at & block_mask, ..term }),
							Place::Constant(_) => unreachable!(),
						}
					}
					if !own.is_empty() {
						let copies = (0..self.k).flat_map(|k| piece.copies.iter().map(move |&(_, xh)| (k as u32, x_copies(k, xh)))).collect();
						out.push(Piece { t, seg: Seg::Private, y_bits: self.log_block, x_bits: xb, terms: own, copies });
					}
					for (yh, terms) in shared {
						let copies = (0..self.k).flat_map(|k| piece.copies.iter().map(move |&(_, xh)| (yh, x_copies(k, xh)))).collect();
						out.push(Piece { t, seg: Seg::Private, y_bits: self.log_block, x_bits: xb, terms, copies });
					}
				}
			}
		}
		// Main: its terms at their places in the whole, by operation, segment, word block and
		// row block, so that every table is over a block's local bits.
		let mut groups = std::collections::BTreeMap::<(usize, Seg, u32, u32), Vec<Term>>::new();
		for_each_operand(main, |t, row, column, operand| {
			let row = self.main_rows[t] + row;
			let (xh, row) = ((row >> self.log_rows[t]) as u32, (row & ((1 << self.log_rows[t]) - 1)) as u32);
			for term in operand {
				let index = self.main_index(term.value_index);
				let (seg, yh, word) = match index.segment() {
					ValueSegment::Constant => (Seg::Constant, 0, index.index()),
					ValueSegment::InOut => (Seg::Inout, 0, index.index()),
					ValueSegment::Private => (Seg::Private, index.index() >> self.log_block, index.index() & block_mask),
					ValueSegment::Scratch => panic!("a constraint names no scratch word"),
				};
				groups.entry((t, seg, yh, xh)).or_default().push(Term { row, word, low: low_address(column, term) });
			}
		});
		for ((t, seg, yh, xh), terms) in groups {
			out.push(Piece { t, seg, y_bits: if seg == Seg::Private { self.log_block } else { 0 }, x_bits: self.log_rows[t], terms, copies: vec![(yh, xh)] });
		}
		out
	}

	/// The wiring bit vector of the whole system from its pieces ([`Self::pieces`]), as the
	/// phased batching prover and the final verifier read it (`phased::Shape`).
	pub fn shape_of(&self, main: &ConstraintSystem, slot: &ConstraintSystem, pieces: Vec<Piece>) -> crate::phased::Shape {
		use crate::phased::{Part, Shape};
		let main_only = self.system(main, slot, false);
		let log_public = main_only.log_public_words(InoutSegment::Public);
		let log_words = main_only.log_segment_words(InoutSegment::Public);
		let log_rows = log_constraint_point(&main_only);
		let mut parts = Vec::new();
		for piece in pieces {
			let x_bits = piece.x_bits.min(log_rows);
			assert!(piece.copies.iter().all(|&(_, xh)| (xh as usize) >> (log_rows - x_bits) == 0));
			let part = match piece.seg {
				Seg::Private => {
					let y_bits = piece.y_bits.min(log_words);
					assert!(piece.copies.iter().all(|&(yh, _)| (yh as usize) >> (log_words - y_bits) == 0));
					Part::new(TermTable::new(piece.terms, y_bits, x_bits), true, piece.copies)
				}
				seg => {
					let terms = piece
						.terms
						.into_iter()
						.map(|term| {
							let index = if seg == Seg::Constant { ValueIndex::constant(term.word) } else { ValueIndex::inout(term.word) };
							Term { word: main_only.word_offset(index) as u32, ..term }
						})
						.collect();
					Part::new(TermTable::new(terms, log_public, x_bits), false, piece.copies)
				}
			};
			parts.push(part);
		}
		Shape { log_words, log_rows, parts }
	}

	/// The wiring bit vector of the whole system of a plain slot as the phased batching prover
	/// reads it (`phased::Shape`; parameters section 13): the slot's terms once with `k`
	/// copies, main's terms as parts of one copy. The same polynomial as [`Self::family`].
	pub fn shape(&self, main: &ConstraintSystem, slot: &ConstraintSystem) -> crate::phased::Shape {
		self.shape_of(main, slot, self.pieces(main, plain_pieces(slot)))
	}
}

impl Layout {
	/// The slot's constraints alone, placed as the first copy of the whole: the whole system's
	/// constants and public words, the slot's words as the first block of private words, the
	/// slot's rows at row 0 of each operation. The shift keys of this system are the slot's keys
	/// of a stamped collection (VENDOR.md change 40): build them once per slot shape.
	pub fn slot_only(&self, main: &ConstraintSystem, slot: &ConstraintSystem) -> ConstraintSystem {
		assert!(self.shared.is_empty(), "the keys of a slot with shared words are not built apart");
		fn place<C: RowLike<A>, const A: usize>(layout: &Layout, slot: &[C]) -> Vec<C> {
			let map = layout.in_block(0);
			slot.iter().map(|constraint| C::make(std::array::from_fn(|i| Layout::map_operand(&constraint.ops()[i], &map)))).collect()
		}
		ConstraintSystem {
			constants: self.constants(main, slot),
			n_inout: main.n_inout,
			n_private: self.n_own + slot.n_private,
			zero_constraints: place(self, &slot.zero_constraints),
			and_constraints: place(self, &slot.and_constraints),
			imul_constraints: place(self, &slot.imul_constraints),
			bmul_constraints: place(self, &slot.bmul_constraints),
		}
	}

	/// The shift keys of the whole system from the keys of [`Self::slot_only`] (built once, or
	/// read from a file) and main's, built here from the whole with the slots' rows left empty.
	/// The prover reads them as it reads `KeyCollection::build` of the whole: the same proof.
	pub fn stamped_keys(&self, slot_keys: binius_prover::KeyCollection, main: &ConstraintSystem, slot: &ConstraintSystem) -> binius_prover::KeyCollection {
		use crate::wiring::FIRST_COLUMN;
		let main_keys = binius_prover::KeyCollection::build_consuming(self.system(main, slot, false), InoutSegment::Public);
		let log_rows = std::array::from_fn(|column| {
			let t = (0..4).rev().find(|&t| FIRST_COLUMN[t] <= column).expect("column 0 is an operation's first");
			self.log_rows[t]
		});
		binius_prover::KeyCollection::stamped(slot_keys, main_keys, self.k, self.log_block, log_rows)
	}
}

/// The verifying-key digest of a stamped system: SHA-256 over a label, the digest of the
/// slot's serialized constraint system, the digest of main's, and `K`. The whole system is a
/// function of exactly these (`Layout::new` takes the links from main's builder, and they are
/// fixed with main).
pub fn key_digest(slot_cs_digest: &[u8; 32], main: &ConstraintSystem, links: &[Link], k: usize) -> [u8; 32] {
	key_digest_of(slot_cs_digest, main, links, k, false)
}

/// [`key_digest`] with the block's order: a layout made with `private_first` is another system.
/// The verifying-key digest of a padded stamped system: [`key_digest_of`] and the [`Pad`]
/// (stated rows, private words and the constant table in order).
pub fn key_digest_padded(slot_cs_digest: &[u8; 32], main: &ConstraintSystem, links: &[Link], k: usize, private_first: bool, pad: &Pad) -> [u8; 32] {
	use digest::Digest;
	let mut hasher = sha2_256();
	hasher.update(&b"YugenProofB2/stamped/v1/padded"[..]);
	hasher.update(key_digest_of(slot_cs_digest, main, links, k, private_first));
	for word in pad.words() {
		hasher.update(word.to_le_bytes());
	}
	hasher.finalize().into()
}

pub fn key_digest_of(slot_cs_digest: &[u8; 32], main: &ConstraintSystem, links: &[Link], k: usize, private_first: bool) -> [u8; 32] {
	use binius_utils::SerializeBytes;
	use digest::Digest;
	let mut main_bytes = Vec::new();
	main.serialize(&mut main_bytes).expect("serialize constraint system");
	let mut hasher = sha2_256();
	hasher.update(if private_first { &b"YugenProofB2/stamped/v1/private-first"[..] } else { &b"YugenProofB2/stamped/v1"[..] });
	hasher.update(slot_cs_digest);
	hasher.update(<binius_hash_leaf!() as Digest>::digest(&main_bytes));
	hasher.update((k as u64).to_le_bytes());
	hasher.update((links.len() as u64).to_le_bytes());
	for link in links {
		hasher.update(link.main_private.to_le_bytes());
		hasher.update((link.slot as u32).to_le_bytes());
		hasher.update(link.slot_inout.to_le_bytes());
	}
	hasher.finalize().into()
}

macro_rules! binius_hash_leaf {
	() => {
		binius_hash::StdDigest
	};
}
use binius_hash_leaf;

fn sha2_256() -> binius_hash_leaf!() {
	<binius_hash_leaf!() as digest::Digest>::new()
}
