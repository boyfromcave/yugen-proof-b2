//! The batching prover for wiring claims, in three phases (parameters task C-4, section 13).
//!
//! The protocol is [`crate::batch::reduce`], unchanged: `K` claims `S~(z_i) = v_i` on the wiring
//! bit vector `S` of one constraint system are reduced to one by a sumcheck over
//! `sum over x of S(x) * sum over i of alpha^i eq(z_i, x)`, the variables bound in index order
//! `segment | low | word (y) | row (x)`. This module is another prover of the same messages. The
//! prover of `batch.rs` reads every term once per 12-bit chunk of the point (six passes at 68
//! variables) and once more for the final value, each time with the full index of the term.
//! Here the passes follow the structure of the index:
//!
//! ```text
//! phase A, segment and low address (per claim): a sparse table over the distinct low addresses,
//!          M_i[key] = sum over terms of the key of eq(z_i.y, word) * eq(z_i.x, row)      one pass a claim
//! phase B, words (per claim):  B_i[word] = sum over the word's terms of eq(r.low, key) * eq(z_i.x, row)
//!                                                                                         one pass a claim
//! phase C, rows (once):        R[row] = sum over the row's terms of eq(r.low, key) * eq(r.y, word)
//!                                                                                         one pass in all
//! ```
//!
//! and inside a phase the rounds fold a dense table (one product an entry a round) against the
//! eq tensor of each claim's coordinates. The value `S~(r)` the verifier is given at the end is
//! what phase C's table folds to: no further pass.
//!
//! A [`Shape`] is the per-shape precomputation: the terms of one constraint system, or of a
//! stamped system (`src/stamp.rs`) as *parts*. A part is a [`TermTable`] over local rows and
//! local words with a list of *copies* `(word block, row block)`: the part's terms occur once
//! per copy, at `word | word block << y_bits` and `row | row block << x_bits`. A slot's terms
//! are one part per operation and segment with `K` copies; main's terms are parts with one
//! copy. In a phase a part is a dense table over its local bits times a short list over the
//! block bits, so a phase costs one slot's terms whatever `K` is.
//!
//! Provenance. The split of a sparse sumcheck into phases, each a dense table built by one pass
//! over the sparse terms, is the technique of the linear-time GKR prover: Tiancheng Xie, Jiaheng
//! Zhang, Yupeng Zhang, Charalampos Papamanthou, Dawn Song, "Libra: Succinct Zero-Knowledge
//! Proofs with Optimal Prover Computation", ePrint 2019/317, section 3.3 "Linear-time sumcheck
//! for GKR functions" (3.3.1 phase one with Algorithm 4, 3.3.2 phase two with Algorithm 5,
//! Algorithm 6 and Theorem 2: a "bookkeeping table" per phase, initialised by one pass over the
//! non-zero indices of the sparse wiring predicate, then the dense product sumcheck of its
//! Algorithm 3). **Adapted** (the Ycash developers, 2026): three phases over
//! the address fields of a Binius64 wiring vector in place of two over a gate's two inputs;
//! several claims at different points (one table a claim in phases A and B, one shared table in
//! phase C); parts with copies for stamped systems; tables kept over the rows and words that
//! hold a term only. No message of the protocol changes: the soundness accounting is that of
//! `batch.rs` (the same rounds, the same error terms).

use binius_field::{Field, arithmetic_traits::WideMul};
use binius_math::multilinear::eq::eq_ind_partial_eval_scalars;
use binius_utils::rayon::prelude::*;
use binius_verifier::config::B128;

use crate::{
	batch::{Claim, profile},
	wiring::{ByWord, LOG_TERM_BITS, TermTable},
};

/// Terms that occur once per copy; see the module text.
pub struct Part {
	pub table: TermTable,
	by_word: ByWord,
	/// The segment bit of the part's terms: hidden (1) or public (0).
	pub hidden: bool,
	/// `(word block, row block)` of each copy.
	pub copies: Vec<(u32, u32)>,
}

impl Part {
	pub fn new(table: TermTable, hidden: bool, copies: Vec<(u32, u32)>) -> Self {
		let by_word = table.by_word();
		Self { table, by_word, hidden, copies }
	}

	fn x_bits(&self) -> usize {
		self.table.log_rows()
	}

	fn y_bits(&self) -> usize {
		self.table.log_words()
	}
}

/// The wiring bit vector of one constraint system, as parts. Variables, low to high:
/// `segment | low address | word (log_words) | row (log_rows)`, as `batch::Family::of_wiring`.
pub struct Shape {
	pub log_words: usize,
	pub log_rows: usize,
	pub parts: Vec<Part>,
}

/// `eq(point, value)`: the product over the bits of `value`.
fn eq_bits(point: &[B128], value: usize) -> B128 {
	assert!(value >> point.len() == 0, "block {value} outside {} bits", point.len());
	point.iter().enumerate().map(|(b, &p)| if value >> b & 1 == 1 { p } else { B128::ONE + p }).product()
}

impl Shape {
	/// A constraint system that is not stamped: its public and its hidden terms.
	pub fn of_system(cs: &binius_core::constraint_system::ConstraintSystem) -> Self {
		use binius_core::constraint_system::InoutSegment;
		let log_public = cs.log_public_words(InoutSegment::Public);
		let log_words = cs.log_segment_words(InoutSegment::Public);
		let log_rows = binius_verifier::reduction::log_constraint_point(cs);
		let [public, hidden] = crate::wiring::segment_terms(cs);
		let parts = vec![
			Part::new(TermTable::new(public, log_public, log_rows), false, vec![(0, 0)]),
			Part::new(TermTable::new(hidden, log_words, log_rows), true, vec![(0, 0)]),
		];
		Self { log_words, log_rows, parts: parts.into_iter().filter(|part| part.table.n_terms() > 0).collect() }
	}

	pub const fn n_vars(&self) -> usize {
		1 + LOG_TERM_BITS + self.log_words + self.log_rows
	}

	/// Terms read in one pass: a part's terms count once, whatever its copies.
	pub fn n_terms(&self) -> usize {
		self.parts.iter().map(|part| part.table.n_terms()).sum()
	}

	const Y0: usize = 1 + LOG_TERM_BITS;

	const fn x0(&self) -> usize {
		Self::Y0 + self.log_words
	}

	/// `S~(point)`, from each part's terms once. The eq tensors of the word and row
	/// coordinates are made once for each width the parts have, and the parts are read in
	/// parallel: a nested shape (`stamp::Layout::pieces` of a slot with query groups) has
	/// hundreds of small parts (main's terms by word block and row block), and a tensor a part
	/// with one part at a time on the pool cost more than the terms (parameters section 16.4).
	pub fn evaluate(&self, point: &[B128]) -> B128 {
		use binius_utils::rayon::prelude::*;
		assert_eq!(point.len(), self.n_vars());
		let at = At::new(point, self.log_words, self.parts.iter());
		self.parts
			.par_iter()
			.map(|part| at.segment(part) * at.copies(part) * at.table(&part.table))
			.reduce(|| B128::ZERO, |a, b| a + b)
	}

	/// The number of parts and of distinct table widths (a measurement aid).
	pub fn census(&self) -> (usize, usize, usize) {
		let widths = self.parts.iter().map(|part| (part.y_bits(), part.x_bits())).collect::<std::collections::BTreeSet<_>>();
		(self.parts.len(), widths.len(), self.parts.iter().map(|part| part.copies.len()).sum())
	}
}

/// Word tensors up to this many bits are made whole (`2^bits` entries, at most 8 MiB): a term
/// then costs a lookup in place of a product (parameters 26).
const DENSE_Y_BITS: usize = 18;

/// The eq tensors of one point's coordinates, per table width (shared by every part and kind
/// evaluated at the point).
struct At<'p> {
	point: &'p [B128],
	y: &'p [B128],
	x: &'p [B128],
	low: crate::wiring::Tensors,
	ys: std::collections::BTreeMap<usize, (Option<Vec<B128>>, crate::wiring::Tensors)>,
	xs: std::collections::BTreeMap<usize, crate::wiring::Tensors>,
}

impl<'p> At<'p> {
	fn new<'a>(point: &'p [B128], log_words: usize, parts: impl Iterator<Item = &'a Part> + Clone) -> Self {
		let x0 = Shape::Y0 + log_words;
		let (low, y, x) = (&point[1..Shape::Y0], &point[Shape::Y0..x0], &point[x0..]);
		let low = crate::wiring::split_tensors(low);
		let y_widths = parts.clone().map(Part::y_bits).collect::<std::collections::BTreeSet<_>>();
		let x_widths = parts.map(Part::x_bits).collect::<std::collections::BTreeSet<_>>();
		let ys = y_widths
			.into_par_iter()
			.map(|w| (w, ((w <= DENSE_Y_BITS).then(|| eq_ind_partial_eval_scalars(&y[..w])), crate::wiring::split_tensors(&y[..w]))))
			.collect();
		let xs = x_widths.into_par_iter().map(|w| (w, crate::wiring::split_tensors(&x[..w]))).collect();
		Self { point, y, x, low, ys, xs }
	}

	fn segment(&self, part: &Part) -> B128 {
		if part.hidden { self.point[0] } else { B128::ONE + self.point[0] }
	}

	fn copies(&self, part: &Part) -> B128 {
		let (yb, xb) = (part.y_bits(), part.x_bits());
		part.copies.iter().map(|&(yh, xh)| eq_bits(&self.y[yb..], yh as usize) * eq_bits(&self.x[xb..], xh as usize)).sum::<B128>()
	}

	fn table(&self, table: &TermTable) -> B128 {
		let (dense, split) = &self.ys[&table.log_words()];
		let xs = &self.xs[&table.log_rows()];
		match dense {
			Some(full) => table.eval_dense_y(&self.low, full, xs),
			None => table.eval_split(&self.low, split, xs),
		}
	}
}

/// `W*` of the four kinds' shapes for a final verifier (parameters 26): `W*(r, s) =
/// sum_k eq(s, k) W_k(r)` with each distinct term table read once. Kinds share tables (the
/// stamped slot's operations of the published and merge kinds are the same circuit pieces),
/// and a table found in several kinds is evaluated once, under the sum of its occurrences'
/// factors. Built once a key set (the tables' equality is checked in full, not by hash only).
pub struct Stacked<'a> {
	log_words: usize,
	log_rows: usize,
	/// A distinct table and its occurrences `(kind, part)`.
	entries: Vec<(&'a TermTable, Vec<(usize, &'a Part)>)>,
}

impl<'a> Stacked<'a> {
	pub fn new(kinds: [&'a Shape; crate::fold::KINDS]) -> Self {
		let (log_words, log_rows) = (kinds[0].log_words, kinds[0].log_rows);
		let mut by_hash = std::collections::HashMap::<u64, Vec<usize>>::new();
		let mut entries = Vec::<(&TermTable, Vec<(usize, &Part)>)>::new();
		for (k, shape) in kinds.into_iter().enumerate() {
			assert!(shape.log_words == log_words && shape.log_rows == log_rows, "the four kinds have one shape");
			for part in &shape.parts {
				let same = by_hash.entry(part.table.fingerprint()).or_default();
				match same.iter().find(|&&e| entries[e].0.same(&part.table)) {
					Some(&e) => entries[e].1.push((k, part)),
					None => {
						same.push(entries.len());
						entries.push((&part.table, vec![(k, part)]));
					}
				}
			}
		}
		Self { log_words, log_rows, entries }
	}

	pub const fn n_vars(&self) -> usize {
		1 + LOG_TERM_BITS + self.log_words + self.log_rows + crate::fold::SEL
	}

	/// Terms read in one evaluation, and in the four shapes.
	pub fn n_terms(&self) -> (usize, usize) {
		let once = self.entries.iter().map(|e| e.0.n_terms()).sum();
		let all = self.entries.iter().map(|e| e.0.n_terms() * e.1.len()).sum();
		(once, all)
	}

	/// `W*(point)`, `point = r | s`: the same value as `fold::evaluate` over the kinds' shapes.
	pub fn evaluate(&self, point: &[B128]) -> B128 {
		assert_eq!(point.len(), self.n_vars());
		let (r, s) = point.split_at(point.len() - crate::fold::SEL);
		let kind = |k: usize| (0..crate::fold::SEL).map(|b| if k >> b & 1 == 1 { s[b] } else { B128::ONE + s[b] }).product::<B128>();
		let eqk: [B128; crate::fold::KINDS] = std::array::from_fn(kind);
		let at = At::new(r, self.log_words, self.entries.iter().flat_map(|e| e.1.iter().map(|o| o.1)));
		self.entries
			.par_iter()
			.map(|(table, occurrences)| {
				let factor = occurrences.iter().filter(|o| eqk[o.0] != B128::ZERO).map(|&(k, part)| eqk[k] * at.segment(part) * at.copies(part)).sum::<B128>();
				if factor == B128::ZERO { B128::ZERO } else { factor * at.table(table) }
			})
			.reduce(|| B128::ZERO, |a, b| a + b)
	}
}

/// A table over `{0,1}^width` that is zero outside `lo..lo + vals.len()`. While `width > 0`,
/// `lo` and the length are even.
struct Ranged {
	width: usize,
	lo: usize,
	vals: Vec<B128>,
}

impl Ranged {
	fn new(width: usize, lo: usize, vals: Vec<B128>) -> Self {
		let mut table = Self { width, lo, vals };
		table.align();
		table
	}

	fn one() -> Self {
		Self { width: 0, lo: 0, vals: vec![B128::ONE] }
	}

	fn align(&mut self) {
		assert!(self.lo + self.vals.len() <= 1 << self.width);
		if self.width == 0 {
			return;
		}
		if self.lo % 2 == 1 {
			self.vals.insert(0, B128::ZERO);
			self.lo -= 1;
		}
		if self.vals.len() % 2 == 1 {
			self.vals.push(B128::ZERO);
		}
	}

	/// The value of a table of width 0.
	fn scalar(&self) -> B128 {
		assert_eq!(self.width, 0);
		self.vals.first().copied().unwrap_or(B128::ZERO)
	}

	/// `(h(0), h(1))`, `h(b) = sum over u of table[b | u << 1] * tensor[u]`.
	fn dots(&self, tensor: &[B128]) -> (B128, B128) {
		assert_eq!(tensor.len(), 1 << (self.width - 1));
		let base = self.lo / 2;
		let dot = |pairs: &[B128], tensor: &[B128]| {
			let (mut h0, mut h1) = (<B128 as WideMul>::Output::default(), <B128 as WideMul>::Output::default());
			for (pair, &e) in pairs.chunks_exact(2).zip(tensor) {
				h0 += B128::wide_mul(pair[0], e);
				h1 += B128::wide_mul(pair[1], e);
			}
			(B128::reduce(h0), B128::reduce(h1))
		};
		const TASK: usize = 1 << 12;
		self.vals
			.par_chunks(2 * TASK)
			.zip(tensor[base..base + self.vals.len() / 2].par_chunks(TASK))
			.map(|(pairs, tensor)| dot(pairs, tensor))
			.reduce(|| (B128::ZERO, B128::ZERO), |a, b| (a.0 + b.0, a.1 + b.1))
	}

	fn fold(&mut self, r: B128) {
		assert!(self.width > 0);
		let vals = self.vals.par_chunks_exact(2).with_min_len(1 << 12).map(|pair| pair[0] + r * (pair[0] + pair[1])).collect::<Vec<_>>();
		*self = Self::new(self.width - 1, self.lo / 2, vals);
	}

	/// `self += scale * other`, tables of one width.
	fn add_scaled(&mut self, other: &Self, scale: B128) {
		assert_eq!(self.width, other.width);
		let lo = self.lo.min(other.lo);
		let hi = (self.lo + self.vals.len()).max(other.lo + other.vals.len());
		if lo < self.lo || hi > self.lo + self.vals.len() {
			let mut vals = vec![B128::ZERO; hi - lo];
			vals[self.lo - lo..self.lo - lo + self.vals.len()].copy_from_slice(&self.vals);
			(self.lo, self.vals) = (lo, vals);
		}
		let at = other.lo - self.lo;
		let dst = self.vals[at..at + other.vals.len()].par_iter_mut().with_min_len(1 << 12).zip(&other.vals);
		if scale == B128::ONE {
			dst.for_each(|(dst, &src)| *dst += src);
		} else {
			dst.for_each(|(dst, &src)| *dst += scale * src);
		}
	}

	fn scale(&mut self, scale: B128) {
		self.vals.par_iter_mut().with_min_len(1 << 12).for_each(|v| *v *= scale);
	}
}

/// One summand of a phase: a function of the phase's variables that is a dense table over the
/// first `dense.width` of those not yet bound times a sparse list over the others.
struct Piece {
	/// The claim whose eq factor multiplies it; `None`: every claim's (phase C).
	claim: Option<usize>,
	dense: Ranged,
	/// `(index, value)` over the phase's variables above the dense ones, not yet bound.
	sparse: Vec<(usize, B128)>,
}

struct Phase {
	/// The first variable of the phase and their number.
	start: usize,
	n: usize,
	/// Rounds done.
	j: usize,
	pieces: Vec<Piece>,
}

/// Merges entries of one index.
fn merged(mut entries: Vec<(usize, B128)>) -> Vec<(usize, B128)> {
	entries.sort_unstable_by_key(|entry| entry.0);
	let mut out = Vec::<(usize, B128)>::with_capacity(entries.len());
	for (index, value) in entries {
		match out.last_mut() {
			Some(last) if last.0 == index => last.1 += value,
			_ => out.push((index, value)),
		}
	}
	out
}

impl Phase {
	fn new(start: usize, n: usize) -> Self {
		Self { start, n, j: 0, pieces: Vec::new() }
	}

	/// Adds a summand. Pieces of one claim and width whose sparse list is one entry at one index
	/// are one table: the piece is added into the table already held and freed.
	fn push(&mut self, mut piece: Piece) {
		if piece.dense.vals.is_empty() || piece.sparse.is_empty() {
			return;
		}
		let single = piece.sparse.len() == 1 && piece.dense.width > 0;
		let found = single
			.then(|| {
				self.pieces.iter_mut().find(|other| {
					other.claim == piece.claim
						&& other.dense.width == piece.dense.width
						&& other.sparse.len() == 1
						&& other.sparse[0].0 == piece.sparse[0].0
				})
			})
			.flatten();
		let found = match found {
			Some(other) => Some(other),
			None if piece.sparse.len() > 1 => {
				let sorted = merged(piece.sparse.clone());
				if let Some(other) = self.pieces.iter_mut().find(|other| other.claim == piece.claim && other.dense.width == piece.dense.width && other.sparse == sorted) {
					other.dense.add_scaled(&piece.dense, B128::ONE);
					return;
				}
				None
			}
			None => None,
		};
		match found {
			Some(other) => {
				if other.sparse[0].1 != B128::ONE {
					other.dense.scale(other.sparse[0].1);
					other.sparse[0].1 = B128::ONE;
				}
				other.dense.add_scaled(&piece.dense, piece.sparse[0].1);
			}
			None => {
				piece.sparse = merged(piece.sparse);
				self.pieces.push(piece);
			}
		}
	}

	/// The two coefficients of the next round: `g(0)` and the coefficient of `X^2`.
	/// `prefix[i]` is claim `i`'s coefficient times its eq factor over every bound variable.
	fn message(&self, points: &[Vec<B128>], prefix: &[B128]) -> [B128; 2] {
		let j = self.j;
		let (mut c0, mut c2) = (B128::ZERO, B128::ZERO);
		for (i, (point, &prefix)) in points.iter().zip(prefix).enumerate() {
			let zeta = &point[self.start..self.start + self.n];
			let mut tensors = Vec::<(usize, Vec<B128>)>::new();
			let (mut h0, mut h1) = (B128::ZERO, B128::ZERO);
			for piece in self.pieces.iter().filter(|piece| piece.claim.is_none_or(|claim| claim == i)) {
				let width = piece.dense.width;
				if width > 0 {
					// The dense variables are `j..j + width`.
					let top = j + width;
					if !tensors.iter().any(|(w, _)| *w == width) {
						tensors.push((width, eq_ind_partial_eval_scalars(&zeta[j + 1..top])));
					}
					let tensor = &tensors.iter().find(|(w, _)| *w == width).expect("pushed above").1;
					let (d0, d1) = piece.dense.dots(tensor);
					let sigma = piece.sparse.iter().map(|&(index, value)| value * eq_bits(&zeta[top..], index)).sum::<B128>();
					h0 += sigma * d0;
					h1 += sigma * d1;
				} else {
					let scalar = piece.dense.scalar();
					let (mut s0, mut s1) = (B128::ZERO, B128::ZERO);
					for &(index, value) in &piece.sparse {
						let term = value * eq_bits(&zeta[j + 1..], index >> 1);
						if index & 1 == 0 { s0 += term } else { s1 += term }
					}
					h0 += scalar * s0;
					h1 += scalar * s1;
				}
			}
			c0 += prefix * (B128::ONE + zeta[j]) * h0;
			c2 += prefix * (h0 + h1);
		}
		[c0, c2]
	}

	fn bind(&mut self, r: B128) {
		for piece in &mut self.pieces {
			if piece.dense.width > 0 {
				piece.dense.fold(r);
			} else {
				let folded = piece.sparse.iter().map(|&(index, value)| (index >> 1, if index & 1 == 1 { value * r } else { value * (B128::ONE + r) })).collect();
				piece.sparse = merged(folded);
			}
		}
		self.j += 1;
	}

	/// What the phase's function is once every variable is bound.
	fn value(&self) -> B128 {
		assert_eq!(self.j, self.n);
		self.pieces.iter().map(|piece| piece.dense.scalar() * piece.sparse.iter().map(|entry| entry.1).sum::<B128>()).sum()
	}
}

/// The prover of [`crate::batch::reduce`] for claims on a [`Shape`]: the same messages as
/// `batch::Prover` on the same family.
pub struct Prover<'a> {
	shape: &'a Shape,
	points: Vec<Vec<B128>>,
	/// `alpha^i u_i eq(z_i[..j], r[..j])`.
	prefix: Vec<B128>,
	challenges: Vec<B128>,
	phase: Option<Phase>,
}

impl<'a> Prover<'a> {
	/// `alpha` is the challenge `reduce` draws first.
	pub fn new(shape: &'a Shape, claims: &[Claim<B128>], alpha: B128) -> Self {
		let mut prefix = Vec::with_capacity(claims.len());
		let mut power = B128::ONE;
		for claim in claims {
			assert_eq!(claim.point.len(), shape.n_vars());
			assert_eq!(claim.weights.len(), 1, "a wiring claim has one set");
			prefix.push(power * claim.weights[0]);
			power *= alpha;
		}
		Self { shape, points: claims.iter().map(|claim| claim.point.clone()).collect(), prefix, challenges: Vec::new(), phase: None }
	}

	fn segment_factor(part: &Part, r_segment: B128) -> B128 {
		if part.hidden { r_segment } else { B128::ONE + r_segment }
	}

	/// A part of one copy: the copy's factor goes into the low-address values (a few hundred
	/// products), so that its table needs no scaling when it is added to another's.
	fn scaled(low_vals: &[B128], sparse: &mut [(usize, B128)]) -> Vec<B128> {
		match sparse {
			[(_, value)] => {
				let scale = std::mem::replace(value, B128::ONE);
				low_vals.iter().map(|&v| v * scale).collect()
			}
			_ => {
				// Normalised so the first entry is one (parameters 25): pieces whose lists are
				// proportional (one part's copies under the four kinds' selectors in `W*`) are
				// then equal lists, and `Phase::push` adds them into one table.
				sparse.sort_unstable_by_key(|entry| entry.0);
				let first = sparse[0].1;
				match (first != B128::ZERO && first != B128::ONE).then(|| binius_field::arithmetic_traits::InvertOrZero::invert_or_zero(first)) {
					Some(inv) => {
						for entry in sparse.iter_mut() {
							entry.1 *= inv;
						}
						low_vals.iter().map(|&v| v * first).collect()
					}
					_ => low_vals.to_vec(),
				}
			}
		}
	}

	/// Phase A: per claim a sparse list over `segment | low`.
	fn phase_a(&self) -> Phase {
		let (y0, x0) = (Shape::Y0, self.shape.x0());
		let mut phase = Phase::new(0, y0);
		for (i, point) in self.points.iter().enumerate() {
			let (y, x) = (&point[y0..x0], &point[x0..]);
			let mut entries = Vec::new();
			for part in &self.shape.parts {
				let (yb, xb) = (part.y_bits(), part.x_bits());
				let copies = part.copies.iter().map(|&(yh, xh)| eq_bits(&y[yb..], yh as usize) * eq_bits(&x[xb..], xh as usize)).sum::<B128>();
				if copies == B128::ZERO {
					// A part whose copies all lie outside the claim's Boolean coordinates (in `W*`,
					// another kind's part under a child's own claim, whose selector is Boolean)
					// adds zero: its pass is skipped (exact; the same messages).
					continue;
				}
				let by_key = part.table.pass_keys(&y[..yb], &x[..xb]);
				for (&key, value) in part.table.low_keys().iter().zip(by_key) {
					entries.push((usize::from(part.hidden) | (key as usize) << 1, copies * value));
				}
			}
			phase.push(Piece { claim: Some(i), dense: Ranged::one(), sparse: entries });
		}
		phase
	}

	/// Phase B: per claim and part a table over the part's words, times a list over the word
	/// blocks.
	fn phase_b(&self) -> Phase {
		let (y0, x0) = (Shape::Y0, self.shape.x0());
		let (r_segment, r_low) = (self.challenges[0], &self.challenges[1..y0]);
		let mut phase = Phase::new(y0, self.shape.log_words);
		for part in &self.shape.parts {
			let low_vals = part.table.low_values(r_low);
			let (yb, xb) = (part.y_bits(), part.x_bits());
			let segment = Self::segment_factor(part, r_segment);
			for (i, point) in self.points.iter().enumerate() {
				let x = &point[x0..];
				let mut sparse = part.copies.iter().map(|&(yh, xh)| (yh as usize, segment * eq_bits(&x[xb..], xh as usize))).filter(|entry| entry.1 != B128::ZERO).collect::<Vec<_>>();
				if sparse.is_empty() {
					// Zero under this claim (as in phase A): no pass.
					continue;
				}
				let span = profile::span();
				let vals = part.by_word.pass(&Self::scaled(&low_vals, &mut sparse), &x[..xb]);
				span.end(|| format!("B pass yb={yb} xb={xb}"));
				let span = profile::span();
				phase.push(Piece { claim: Some(i), dense: Ranged::new(yb, part.by_word.first_word(), vals), sparse });
				span.end(|| format!("B push yb={yb}"));
			}
		}
		phase
	}

	/// Phase C: per part one table over the part's rows, times a list over the row blocks.
	fn phase_c(&self) -> Phase {
		let (y0, x0) = (Shape::Y0, self.shape.x0());
		let (r_segment, r_low, r_y) = (self.challenges[0], &self.challenges[1..y0], &self.challenges[y0..x0]);
		let mut phase = Phase::new(x0, self.shape.log_rows);
		for part in &self.shape.parts {
			let low_vals = part.table.low_values(r_low);
			let (yb, xb) = (part.y_bits(), part.x_bits());
			let segment = Self::segment_factor(part, r_segment);
			let mut sparse = part.copies.iter().map(|&(yh, xh)| (xh as usize, segment * eq_bits(&r_y[yb..], yh as usize))).collect::<Vec<_>>();
			let by_row = part.table.pass_rows(&Self::scaled(&low_vals, &mut sparse), &r_y[..yb]);
			let rows = part.table.rows();
			let (Some(&first), Some(&last)) = (rows.first(), rows.last()) else { continue };
			let mut vals = vec![B128::ZERO; (last - first) as usize + 1];
			for (&row, value) in rows.iter().zip(by_row) {
				vals[(row - first) as usize] = value;
			}
			phase.push(Piece { claim: None, dense: Ranged::new(xb, first as usize, vals), sparse });
		}
		phase
	}

	fn bind(&mut self, r: B128) {
		let j = self.challenges.len();
		for (prefix, point) in self.prefix.iter_mut().zip(&self.points) {
			*prefix *= B128::ONE + point[j] + r;
		}
		self.challenges.push(r);
		let span = profile::span();
		self.phase.as_mut().expect("a round ran").bind(r);
		span.end(|| format!("phased terms={}: folds", self.shape.n_terms()));
	}

	/// The two coefficients of the next round; `challenge` is the previous round's.
	pub fn message(&mut self, challenge: Option<B128>) -> [B128; 2] {
		if let Some(r) = challenge {
			self.bind(r);
		}
		let j = self.challenges.len();
		let (y0, x0) = (Shape::Y0, self.shape.x0());
		let span = profile::span();
		let name = if j == 0 {
			self.phase = Some(self.phase_a());
			"A (pass by low address, a claim)"
		} else if j == y0 {
			// The previous phase is freed before the next is built (peak memory, parameters 25).
			self.phase = None;
			crate::batch::profile::rss_note("phased: before phase B", self.shape.n_terms());
			self.phase = Some(self.phase_b());
			crate::batch::profile::rss_note("phased: after phase B", self.shape.n_terms());
			"B (pass by word, a claim)"
		} else if j == x0 {
			// The previous phase is freed before the next is built (peak memory, parameters 25).
			self.phase = None;
			crate::batch::profile::rss_note("phased: before phase C", self.shape.n_terms());
			self.phase = Some(self.phase_c());
			crate::batch::profile::rss_note("phased: after phase C", self.shape.n_terms());
			"C (pass by row, once)"
		} else {
			""
		};
		if !name.is_empty() {
			span.end(|| format!("phased terms={}: phase {name}", self.shape.n_terms()));
		}
		let span = profile::span();
		let message = self.phase.as_ref().expect("set above").message(&self.points, &self.prefix);
		span.end(|| format!("phased terms={}: round messages", self.shape.n_terms()));
		message
	}

	/// `S~(r)` once the last challenge is known: what phase C's tables fold to.
	pub fn finish(mut self, last: B128) -> Vec<B128> {
		assert!(self.shape.log_rows > 0, "the last variable is a row variable");
		self.bind(last);
		vec![self.phase.expect("a round ran").value()]
	}
}
