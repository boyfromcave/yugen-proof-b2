//! The wiring evaluation a verifier owes for a proof (or for a deferred claim), on four
//! threads.
//!
//! `binius_verifier::protocols::shift::WiringInfo` evaluates the multilinear extension of the
//! wiring bit vector term by term on one thread: five table lookups and four field products
//! per operand term (`docs/parameters.md` section 5.2). [`FastWiring`] evaluates the same
//! polynomial, to the same value, from a table grouped by constraint row:
//!
//! ```text
//! W(low, r_y, r_x) = sum over rows c of eq(r_x, c) * sum over terms t of c of eq(low, t.low) * eq(r_y, t.word)
//! ```
//!
//! with `eq(low, .)` computed once per distinct `(operand column, inner shift, outer shift)`
//! (a few hundred values in any circuit here), one field product and one unreduced product per
//! term, one reduction per row, and the rows split over the threads of the current pool.
//!
//! This changes nothing in the proof system: the claim is the one the pinned verifier returns
//! (`IOPVerifier::verify`), and `tests/wiring_fast.rs` checks the two evaluators against each
//! other on random points and on real proofs.

use binius_core::constraint_system::{
	AndConstraint, BmulConstraint, ConstraintSystem, ImulConstraint, InoutSegment, Operand,
	ZeroConstraint,
};
use binius_field::{Field, arithmetic_traits::WideMul};
use binius_math::{
	line::extrapolate_line,
	multilinear::eq::{eq_ind_partial_eval_scalars, eq_ind_zero},
};
use binius_utils::rayon::prelude::*;
use binius_verifier::{
	config::B128,
	protocols::shift::LOG_SHIFT_COUNT,
	reduction::{LOG_OPERANDS, log_constraint_point},
};

/// The address bits below the word index: the operand column, then the inner and outer shift.
pub const LOG_TERM_BITS: usize = LOG_OPERANDS + 2 * LOG_SHIFT_COUNT;

/// First operand column of each operation, in `[zero, bitand, intmul, binmul]` order.
pub const FIRST_COLUMN: [usize; 4] = [
	0,
	ZeroConstraint::ARITY,
	ZeroConstraint::ARITY + AndConstraint::ARITY,
	ZeroConstraint::ARITY + AndConstraint::ARITY + ImulConstraint::ARITY,
];

/// One operand term: its row, its word within its segment and its low address.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Term {
	pub row: u32,
	pub word: u32,
	pub low: u32,
}

/// The low address of a term of operand column `column`.
pub fn low_address(column: usize, term: &binius_core::constraint_system::ShiftedValueIndex) -> u32 {
	(column | term.inner().index() << LOG_OPERANDS | term.outer().index() << (LOG_OPERANDS + LOG_SHIFT_COUNT))
		as u32
}

/// Calls `visit(operation, row, column, operand)` for every operand of `cs`.
pub fn for_each_operand(cs: &ConstraintSystem, mut visit: impl FnMut(usize, usize, usize, &Operand)) {
	fn walk<C: AsRef<[Operand; ARITY]>, const ARITY: usize>(
		operation: usize,
		constraints: &[C],
		visit: &mut impl FnMut(usize, usize, usize, &Operand),
	) {
		for (row, constraint) in constraints.iter().enumerate() {
			for (i, operand) in constraint.as_ref().iter().enumerate() {
				visit(operation, row, FIRST_COLUMN[operation] + i, operand);
			}
		}
	}
	walk(0, &cs.zero_constraints, &mut visit);
	walk(1, &cs.and_constraints, &mut visit);
	walk(2, &cs.imul_constraints, &mut visit);
	walk::<BmulConstraint, _>(3, &cs.bmul_constraints, &mut visit);
}

/// The eq tensors of the two halves of a point and the bits of the low half.
pub type Tensors = (Vec<B128>, Vec<B128>, usize);

/// [`Tensors`] of a point.
pub fn split_tensors(point: &[B128]) -> Tensors {
	split(point)
}

/// The eq tensor of a point as two half tensors: `eq(point, i) = t0[i & mask] * t1[i >> half]`.
fn split(point: &[B128]) -> (Vec<B128>, Vec<B128>, usize) {
	let half = point.len() / 2;
	(eq_ind_partial_eval_scalars(&point[..half]), eq_ind_partial_eval_scalars(&point[half..]), half)
}

/// The terms of a [`TermTable`] grouped by word: `starts[w]..starts[w + 1]` are the terms of
/// word `w` (their rows and low-address indices).
pub struct ByWord {
	log_rows: usize,
	starts: Vec<u32>,
	row: Vec<u32>,
	low: Vec<u16>,
}

impl ByWord {
	/// Per word in [`Self::first_word`]`..`[`Self::n_words`]: `sum over the word's terms of
	/// low_vals[t.low] * eq(r_x, t.row)` (words below the first that holds a term are zero and
	/// left out: a part of a few terms in a 2^23-word segment is a short table; parameters 27).
	pub fn pass(&self, low_vals: &[B128], r_x: &[B128]) -> Vec<B128> {
		assert_eq!(r_x.len(), self.log_rows);
		let (x0, x1, xh) = split(r_x);
		let xm = (1usize << xh) - 1;
		(self.first_word()..self.n_words())
			.into_par_iter()
			.with_min_len(1024)
			.map(|w| {
				// A word's terms are in row order: one row's low values are added first and
				// multiplied by eq(r_x, row) once (exact; parameters 27).
				let mut acc = <B128 as WideMul>::Output::default();
				let (mut t, end) = (self.starts[w] as usize, self.starts[w + 1] as usize);
				while t < end {
					let row = self.row[t];
					let mut lows = low_vals[self.low[t] as usize];
					t += 1;
					while t < end && self.row[t] == row {
						lows += low_vals[self.low[t] as usize];
						t += 1;
					}
					let row = row as usize;
					acc += B128::wide_mul(lows, x0[row & xm] * x1[row >> xh]);
				}
				B128::reduce(acc)
			})
			.collect()
	}

	/// The smallest word that holds a term ([`Self::n_words`] if none does).
	pub fn first_word(&self) -> usize {
		self.starts.partition_point(|&start| start == 0).saturating_sub(1).min(self.n_words())
	}

	/// One more than the largest word that holds a term.
	pub fn n_words(&self) -> usize {
		self.starts.len() - 1
	}
}

/// A set of operand terms grouped by row.
pub struct TermTable {
	log_words: usize,
	log_rows: usize,
	/// Distinct low addresses.
	low_keys: Vec<u32>,
	/// Rows that hold a term, ascending.
	rows: Vec<u32>,
	/// `starts[i]..starts[i + 1]` are the terms of `rows[i]`.
	starts: Vec<u32>,
	low: Vec<u16>,
	word: Vec<u32>,
}

impl TermTable {
	/// Terms listed twice cancel, as in `SparseBitVector::new`.
	pub fn new(mut terms: Vec<Term>, log_words: usize, log_rows: usize) -> Self {
		terms.par_sort_unstable();
		let mut kept = Vec::<Term>::with_capacity(terms.len());
		for term in terms {
			if kept.last() == Some(&term) {
				kept.pop();
			} else {
				kept.push(term);
			}
		}
		let mut low_keys = kept.iter().map(|t| t.low).collect::<Vec<_>>();
		low_keys.sort_unstable();
		low_keys.dedup();
		assert!(low_keys.len() <= usize::from(u16::MAX), "more than 65535 distinct low addresses");
		let (mut rows, mut starts) = (Vec::new(), Vec::new());
		let mut low = Vec::with_capacity(kept.len());
		let mut word = Vec::with_capacity(kept.len());
		for (i, term) in kept.iter().enumerate() {
			assert!((term.word as usize) >> log_words == 0 && (term.row as usize) >> log_rows == 0);
			if rows.last() != Some(&term.row) {
				rows.push(term.row);
				starts.push(i as u32);
			}
			low.push(low_keys.binary_search(&term.low).expect("collected above") as u16);
			word.push(term.word);
		}
		starts.push(kept.len() as u32);
		Self { log_words, log_rows, low_keys, rows, starts, low, word }
	}

	pub fn n_terms(&self) -> usize {
		self.word.len()
	}

	/// A hash of the table's content (equal tables, equal hashes; a measurement and sharing aid).
	pub fn fingerprint(&self) -> u64 {
		use std::hash::{Hash, Hasher};
		let mut h = std::collections::hash_map::DefaultHasher::new();
		(self.log_words, self.log_rows, &self.low_keys, &self.rows, &self.starts, &self.low, &self.word).hash(&mut h);
		h.finish()
	}

	pub const fn log_words(&self) -> usize {
		self.log_words
	}

	pub const fn log_rows(&self) -> usize {
		self.log_rows
	}

	/// The distinct low addresses; a term's low address is an index into this list.
	pub fn low_keys(&self) -> &[u32] {
		&self.low_keys
	}

	/// The rows that hold a term, ascending.
	pub fn rows(&self) -> &[u32] {
		&self.rows
	}

	/// `eq(low, key)` for every distinct low address.
	pub fn low_values(&self, low: &[B128]) -> Vec<B128> {
		assert_eq!(low.len(), LOG_TERM_BITS);
		let (l0, l1, lh) = split(low);
		self.low_keys.iter().map(|&key| l0[key as usize & ((1 << lh) - 1)] * l1[key as usize >> lh]).collect()
	}

	/// Per row of [`Self::rows`]: `sum over the row's terms of low_vals[t.low] * eq(r_y, t.word)`
	/// (the inner sum of [`Self::eval`]; the phased batching prover's table over the rows).
	pub fn pass_rows(&self, low_vals: &[B128], r_y: &[B128]) -> Vec<B128> {
		assert_eq!(low_vals.len(), self.low_keys.len());
		assert_eq!(r_y.len(), self.log_words);
		let (y0, y1, yh) = split(r_y);
		let ym = (1usize << yh) - 1;
		(0..self.rows.len())
			.into_par_iter()
			.with_min_len(1024)
			.map(|i| {
				B128::reduce(self.row_sum(i, low_vals, |w| y0[w & ym] * y1[w >> yh]))
			})
			.collect()
	}

	/// Per distinct low address: `sum over its terms of eq(r_y, t.word) * eq(r_x, t.row)`.
	pub fn pass_keys(&self, r_y: &[B128], r_x: &[B128]) -> Vec<B128> {
		assert_eq!(r_y.len(), self.log_words);
		assert_eq!(r_x.len(), self.log_rows);
		let (y0, y1, yh) = split(r_y);
		let (x0, x1, xh) = split(r_x);
		let (ym, xm) = ((1usize << yh) - 1, (1usize << xh) - 1);
		let n = self.low_keys.len();
		const ROWS_PER_TASK: usize = 2048;
		let wide = (0..self.rows.len())
			.into_par_iter()
			.step_by(ROWS_PER_TASK)
			.fold(
				|| vec![<B128 as WideMul>::Output::default(); n],
				|mut acc, first| {
					let last = (first + ROWS_PER_TASK).min(self.rows.len());
					for i in first..last {
						let row = self.rows[i] as usize;
						let e = x0[row & xm] * x1[row >> xh];
						// One product a (row, word) pair, added to each of its terms' low addresses.
						let (mut t, end) = (self.starts[i] as usize, self.starts[i + 1] as usize);
						while t < end {
							let w = self.word[t];
							let wu = w as usize;
							let ey = B128::wide_mul(e, y0[wu & ym] * y1[wu >> yh]);
							while t < end && self.word[t] == w {
								acc[self.low[t] as usize] += ey;
								t += 1;
							}
						}
					}
					acc
				},
			)
			.reduce(
				|| vec![<B128 as WideMul>::Output::default(); n],
				|mut a, b| {
					for (x, y) in a.iter_mut().zip(b) {
						*x += y;
					}
					a
				},
			);
		wide.into_iter().map(B128::reduce).collect()
	}

	/// The same terms grouped by word (the phased batching prover's pass over the words).
	pub fn by_word(&self) -> ByWord {
		let n_words = self.word.iter().map(|&w| w as usize + 1).max().unwrap_or(0);
		let mut starts = vec![0u32; n_words + 1];
		for &w in &self.word {
			starts[w as usize + 1] += 1;
		}
		for w in 0..n_words {
			starts[w + 1] += starts[w];
		}
		let mut next = starts.clone();
		let mut row = vec![0u32; self.word.len()];
		let mut low = vec![0u16; self.word.len()];
		for i in 0..self.rows.len() {
			for t in self.starts[i] as usize..self.starts[i + 1] as usize {
				let at = &mut next[self.word[t] as usize];
				row[*at as usize] = self.rows[i];
				low[*at as usize] = self.low[t];
				*at += 1;
			}
		}
		ByWord { log_rows: self.log_rows, starts, row, low }
	}

	/// `sum over terms of eq(low, t.low) * eq(r_y, t.word) * eq(r_x, t.row)`.
	pub fn eval(&self, low: &[B128], r_y: &[B128], r_x: &[B128]) -> B128 {
		assert_eq!(low.len(), LOG_TERM_BITS);
		assert_eq!(r_y.len(), self.log_words);
		assert_eq!(r_x.len(), self.log_rows);
		if self.word.is_empty() {
			return B128::ZERO;
		}
		self.eval_split(&split(low), &split(r_y), &split(r_x))
	}

	/// [`Self::eval`] on eq tensors made once ([`split_tensors`]) of `low`, of `r_y` (this
	/// table's `log_words` coordinates) and of `r_x` (its `log_rows`): a reader of many tables
	/// over the same coordinates (`phased::Shape::evaluate`) makes each tensor once.
	/// Whether two tables hold the same terms (the check behind a [`Self::fingerprint`] match).
	pub fn same(&self, other: &Self) -> bool {
		(self.log_words, self.log_rows, &self.low_keys, &self.rows, &self.starts, &self.low, &self.word)
			== (other.log_words, other.log_rows, &other.low_keys, &other.rows, &other.starts, &other.low, &other.word)
	}

	/// `sum over row i's terms of low_vals[t.low] * y(t.word)`, unreduced. A row's terms are
	/// sorted by word, and the field's addition is exact: the low values of one word's terms are
	/// added first and multiplied by `y(word)` once (one product a distinct (row, word) pair in
	/// place of one a term; parameters 27).
	#[inline]
	fn row_sum(&self, i: usize, low_vals: &[B128], y: impl Fn(usize) -> B128) -> <B128 as WideMul>::Output {
		let mut row_acc = <B128 as WideMul>::Output::default();
		let (mut t, end) = (self.starts[i] as usize, self.starts[i + 1] as usize);
		while t < end {
			let w = self.word[t];
			let mut lows = low_vals[self.low[t] as usize];
			t += 1;
			while t < end && self.word[t] == w {
				lows += low_vals[self.low[t] as usize];
				t += 1;
			}
			row_acc += B128::wide_mul(lows, y(w as usize));
		}
		row_acc
	}

	/// [`Self::eval_split`] with the word coordinates' whole eq tensor `y_full` (`2^log_words`
	/// entries): one lookup a term in place of a product. The same value.
	pub fn eval_dense_y(&self, low: &Tensors, y_full: &[B128], x: &Tensors) -> B128 {
		if self.word.is_empty() {
			return B128::ZERO;
		}
		assert_eq!(y_full.len(), 1 << self.log_words);
		let (l0, l1, lh) = (&low.0, &low.1, low.2);
		let low_vals = self.low_keys.iter().map(|&key| l0[key as usize & ((1 << lh) - 1)] * l1[key as usize >> lh]).collect::<Vec<_>>();
		let (x0, x1, xh) = (&x.0, &x.1, x.2);
		assert!(x0.len() << x1.len().trailing_zeros() == 1 << self.log_rows);
		let xm = (1usize << xh) - 1;
		const ROWS_PER_TASK: usize = 2048;
		(0..self.rows.len())
			.into_par_iter()
			.step_by(ROWS_PER_TASK)
			.map(|first| {
				let last = (first + ROWS_PER_TASK).min(self.rows.len());
				let mut acc = <B128 as WideMul>::Output::default();
				for i in first..last {
					let row_acc = self.row_sum(i, &low_vals, |w| y_full[w]);
					let row = self.rows[i] as usize;
					acc += B128::wide_mul(B128::reduce(row_acc), x0[row & xm] * x1[row >> xh]);
				}
				B128::reduce(acc)
			})
			.sum::<B128>()
	}

	pub fn eval_split(&self, low: &Tensors, y: &Tensors, x: &Tensors) -> B128 {
		if self.word.is_empty() {
			return B128::ZERO;
		}
		let (l0, l1, lh) = (&low.0, &low.1, low.2);
		let low_vals = self.low_keys.iter().map(|&key| l0[key as usize & ((1 << lh) - 1)] * l1[key as usize >> lh]).collect::<Vec<_>>();
		let (y0, y1, yh) = (&y.0, &y.1, y.2);
		let (x0, x1, xh) = (&x.0, &x.1, x.2);
		assert!(y0.len() << y1.len().trailing_zeros() == 1 << self.log_words && x0.len() << x1.len().trailing_zeros() == 1 << self.log_rows);
		let (ym, xm) = ((1usize << yh) - 1, (1usize << xh) - 1);
		const ROWS_PER_TASK: usize = 2048;
		let total = (0..self.rows.len())
			.into_par_iter()
			.step_by(ROWS_PER_TASK)
			.map(|first| {
				let last = (first + ROWS_PER_TASK).min(self.rows.len());
				let mut acc = <B128 as WideMul>::Output::default();
				for i in first..last {
					let row_acc = self.row_sum(i, &low_vals, |w| y0[w & ym] * y1[w >> yh]);
					let row = self.rows[i] as usize;
					acc += B128::wide_mul(B128::reduce(row_acc), x0[row & xm] * x1[row >> xh]);
				}
				B128::reduce(acc)
			})
			.sum::<B128>();
		total
	}
}

/// The wiring multilinear of a constraint system (inout public), evaluated as [`TermTable`]s.
/// Same input and value as `WiringInfo` as a `FieldFn`.
pub struct FastWiring {
	public: TermTable,
	hidden: TermTable,
	log_public_words: usize,
	log_segment_words: usize,
}

/// The terms of `cs` by segment, `[public, hidden]`, with rows and words as `cs` numbers them.
pub fn segment_terms(cs: &ConstraintSystem) -> [Vec<Term>; 2] {
	let n_public = cs.n_public_words(InoutSegment::Public);
	let mut out = [Vec::new(), Vec::new()];
	for_each_operand(cs, |_, row, column, operand| {
		for term in operand {
			let word = cs.word_offset(term.value_index);
			let (segment, word) = if word < n_public { (0, word) } else { (1, word - n_public) };
			out[segment].push(Term { row: row as u32, word: word as u32, low: low_address(column, term) });
		}
	});
	out
}

impl FastWiring {
	pub fn new(cs: &ConstraintSystem) -> Self {
		let log_public_words = cs.log_public_words(InoutSegment::Public);
		let log_segment_words = cs.log_segment_words(InoutSegment::Public);
		let log_rows = log_constraint_point(cs);
		let [public, hidden] = segment_terms(cs);
		Self {
			public: TermTable::new(public, log_public_words, log_rows),
			hidden: TermTable::new(hidden, log_segment_words, log_rows),
			log_public_words,
			log_segment_words,
		}
	}

	pub fn n_terms(&self) -> usize {
		self.public.n_terms() + self.hidden.n_terms()
	}

	/// `vals` is `r_segment` followed by `low | r_y | r_x`, as `WiringInfo` reads it.
	pub fn call(&self, vals: &[B128]) -> B128 {
		let (parts, r_segment) = split_point(vals, self.log_segment_words);
		let (low, r_y, r_x) = parts;
		let public = eq_ind_zero(&r_y[self.log_public_words..])
			* self.public.eval(low, &r_y[..self.log_public_words], r_x);
		let hidden = self.hidden.eval(low, r_y, r_x);
		extrapolate_line(public, hidden, r_segment)
	}
}

/// Splits `r_segment | low | r_y | r_x`.
pub fn split_point(vals: &[B128], log_segment_words: usize) -> ((&[B128], &[B128], &[B128]), B128) {
	let (r_segment, point) = vals.split_first().expect("the input leads with r_segment");
	let (low, rest) = point.split_at(LOG_TERM_BITS);
	let (r_y, r_x) = rest.split_at(log_segment_words);
	((low, r_y, r_x), *r_segment)
}

/// `Verifier::verify` with the wiring claim settled by `evaluate` in place of
/// `WiringInfo::call_native`: the same transcript, the same checks, the same claim.
/// Returns the seconds spent before the wiring evaluation, in it, and after it (the opening).
pub fn verify_with(
	verifier: &binius_verifier::Verifier<binius_hash::StdHashSuite>,
	inout: &[binius_core::word::Word],
	transcript: &mut binius_transcript::VerifierTranscript<binius_verifier::config::StdChallenger>,
	evaluate: impl FnOnce(&[B128]) -> B128,
) -> Result<[f64; 3], String> {
	use binius_ip::channel::WordIPVerifierChannel;
	let t0 = std::time::Instant::now();
	let mut channel = verifier
		.iop_compiler()
		.create_channel_from_transcript::<binius_hash::StdHashSuite, _, _>(transcript);
	let inout = channel.observe_words(inout);
	let claim = verifier.iop_verifier().verify(&inout, &mut channel).map_err(|e| e.to_string())?;
	let t1 = std::time::Instant::now();
	if evaluate(&claim.inputs) != claim.claimed {
		return Err("the wiring claim does not hold".to_string());
	}
	let t2 = std::time::Instant::now();
	channel.finish().map_err(|e| e.to_string())?;
	Ok([(t1 - t0).as_secs_f64(), (t2 - t1).as_secs_f64(), t2.elapsed().as_secs_f64()])
}
