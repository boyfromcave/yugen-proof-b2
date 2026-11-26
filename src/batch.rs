//! Same-shape batching of deferred claims (parameters tasks C-1 and C-2).
//!
//! Every claim a verifier circuit defers is an evaluation of a fixed, public, sparse 0/1 object
//! at a point the transcript chose:
//!
//! * a Binius64 wiring claim (`WiringEvalClaim`): `S~(z) = v`, `S` the wiring bit vector of one
//!   constraint system, `z = r_segment | low | r_y | r_x` ([`Family::of_wiring`]);
//! * a wiring evaluation of the zero-knowledge wrapper for one segment:
//!   `sum over o of lambda^o * S~_o(z) = v`, `S_o` the bit matrix of operand `o` (a, b, c) of the
//!   wrapper's multiplication constraints on that segment, `z = r_y | r_x`
//!   ([`Family::of_wrapper_segment`]).
//!
//! Both are `T(z; u) = sum over o of u_o * S~_o(z)` for a [`Family`] of bit vectors `S_o` and
//! weights `u` (`[1]`, or `[1, lambda, lambda^2]`). `K` claims `T(z_i; u_i) = v_i` on one family
//! are reduced to one by a sumcheck:
//!
//! ```text
//! sum over i of alpha^i v_i  =  sum over x in {0,1}^n of  sum over o of S_o(x) * E_o(x),
//! E_o(x) = sum over i of alpha^i u_{i,o} eq(z_i, x)
//! ```
//!
//! `n` rounds, each a quadratic sent as its constant and leading coefficients; at the end the
//! prover gives `s_o = S~_o(r)` and the verifier checks the last claim against
//! `sum over o of s_o * E_o(r)` (`K n` field products), draws `mu` and keeps the single claim
//! `T(r; [1, mu, ..]) = sum over o of mu^o s_o`: the same form as the claims that came in, so a
//! level above batches it again with its own.
//!
//! [`reduce`] is the verifier, written once over the channel trait: run on the builder channel
//! it is the gadget of a node circuit, run on the filler channel it is the witness replay, run
//! on a plain transcript it is the native reference. [`Prover`] computes the messages; the bit
//! vectors are never expanded: per chunk of the point one pass over the set bits gives each
//! claim's marginal table, and the rounds inside a chunk fold that table.
//!
//! **Soundness** (for task C-3). `alpha` is drawn after every incoming claim is in the
//! transcript: if one of the `K` claims is false, the combination is false except with
//! probability `(K - 1) / |F|`. The sumcheck adds `2 n / |F|`, the final `mu` `(o_max) / |F|`.
//! With `n <= 75`, `K <= 16`: at most `2^-120.5` per batching in GF(2^128) at the pin's field;
//! in the adopted 256-bit challenge field the same count gives `2^-248`. Nothing here fixes
//! the field size or a security level: the field is the channel's.

use std::ops::Range;

use binius_field::Field;
use binius_ip::channel::IPVerifierChannel;
use binius_math::multilinear::eq::eq_ind_partial_eval_scalars;
use binius_utils::rayon::prelude::*;
use binius_verifier::config::B128;

/// Bit vectors `S_o` over `{0,1}^n_vars`, each as the indices of its set bits. An index listed
/// twice counts twice, which in characteristic 2 is not at all.
pub struct Family {
	pub n_vars: usize,
	pub sets: Vec<Vec<u128>>,
	/// Further set bits given once and repeated (parameters task C-4): empty for a family built
	/// from one constraint system or one wrapper segment.
	pub stamped: Vec<Stamped>,
	/// A wiring vector held as a [`crate::phased::Shape`] in place of `sets` and `stamped` (one
	/// empty set stands for it): [`reduce_native`] then runs the phased prover.
	pub phased: Option<crate::phased::Shape>,
}

/// Set bits of `S_set` that occur `k` times: copy `c < k` of `index` is `index | c << f` for
/// every `f` in `fields` (the bits of every index are zero in those places). This is how the
/// wiring vector of a stamped constraint system (`src/stamp.rs`) repeats one slot's terms; the
/// prover and the evaluation read the terms once, whatever `k` is.
pub struct Stamped {
	pub set: usize,
	pub indices: Vec<u128>,
	pub k: usize,
	pub fields: Vec<usize>,
}

impl Stamped {
	fn copy_bits(&self) -> usize {
		self.k.next_power_of_two().trailing_zeros() as usize
	}

	/// Whether variable `v` is a bit of the copy number.
	fn is_field(&self, v: usize) -> bool {
		self.fields.iter().any(|&f| (f..f + self.copy_bits()).contains(&v))
	}

	/// The eq tensor of `point` (the coordinates of `range`) restricted to indices whose copy bits
	/// are zero, without the factors of those bits.
	fn table(&self, point: &[B128], range: &Range<usize>) -> Vec<B128> {
		let mut table = vec![B128::ONE];
		for (j, &p) in point.iter().enumerate() {
			let n = table.len();
			table.resize(2 * n, B128::ZERO);
			if !self.is_field(range.start + j) {
				for x in 0..n {
					let high = table[x] * p;
					table[n + x] = high;
					table[x] += high;
				}
			}
		}
		table
	}

	/// For copy `c`: the product of the eq factors of its bits outside `skip`, at `coordinate`,
	/// and the bits of `c` that fall inside `skip`, relative to its start.
	fn copy_factor(&self, c: usize, skip: &Range<usize>, coordinate: impl Fn(usize) -> B128) -> (B128, usize) {
		let (mut factor, mut inside) = (B128::ONE, 0usize);
		for &f in &self.fields {
			for b in 0..self.copy_bits() {
				let (v, bit) = (f + b, c >> b & 1);
				if skip.contains(&v) {
					inside |= bit << (v - skip.start);
				} else if bit == 1 {
					factor *= coordinate(v);
				} else {
					factor *= B128::ONE + coordinate(v);
				}
			}
		}
		(factor, inside)
	}
}

impl Family {
	/// The wiring bit vector of a constraint system as `WiringInfo` evaluates it: index
	/// `segment | (low | word | row) << 1`, the public segment's words padded to the hidden
	/// segment's width.
	pub fn of_wiring(info: &binius_verifier::protocols::shift::WiringInfo) -> Self {
		let low_and_public = crate::wiring::LOG_TERM_BITS + info.log_public_words();
		let widen = info.log_segment_words() - info.log_public_words();
		let mask = (1u128 << low_and_public) - 1;
		let mut set = Vec::with_capacity(info.public_segment().indices().len() + info.hidden_segment().indices().len());
		for &index in info.public_segment().indices() {
			set.push(((index & mask) | ((index >> low_and_public) << (low_and_public + widen))) << 1);
		}
		for &index in info.hidden_segment().indices() {
			set.push(index << 1 | 1);
		}
		Self { n_vars: 1 + info.hidden_segment().log_len(), sets: vec![set], stamped: Vec::new(), phased: None }
	}

	/// The wrapper's wiring on one segment: `S_o[wire | constraint << n_y]` for operand `o`.
	pub fn of_wrapper_segment(
		mul_constraints: &[binius_spartan_frontend::constraint_system::MulConstraint<
			binius_spartan_frontend::constraint_system::WitnessIndex,
		>],
		segment: binius_spartan_frontend::constraint_system::WitnessSegment,
		n_y: usize,
		n_x: usize,
	) -> Self {
		let mut sets = vec![Vec::new(), Vec::new(), Vec::new()];
		for (c, constraint) in mul_constraints.iter().enumerate() {
			for (set, operand) in sets.iter_mut().zip([&constraint.a, &constraint.b, &constraint.c]) {
				for index in operand.wires() {
					if index.segment == segment {
						assert!((index.index as usize) >> n_y == 0 && c >> n_x == 0);
						set.push(u128::from(index.index) | (c as u128) << n_y);
					}
				}
			}
		}
		Self { n_vars: n_y + n_x, sets, stamped: Vec::new(), phased: None }
	}

	/// A wiring vector as the phased prover reads it (parameters section 13).
	pub fn of_shape(shape: crate::phased::Shape) -> Self {
		Self { n_vars: shape.n_vars(), sets: vec![Vec::new()], stamped: Vec::new(), phased: Some(shape) }
	}

	/// Terms read in one pass: a repeated term counts once.
	pub fn n_terms(&self) -> usize {
		self.phased.as_ref().map_or(0, crate::phased::Shape::n_terms) + self.sets.iter().map(Vec::len).sum::<usize>() + self.stamped.iter().map(|group| group.indices.len()).sum::<usize>()
	}

	/// `S~_o(point)` for every `o`, by one pass over the set bits.
	pub fn evaluate(&self, point: &[B128]) -> Vec<B128> {
		assert_eq!(point.len(), self.n_vars);
		if let Some(shape) = &self.phased {
			return vec![shape.evaluate(point)];
		}
		let chunks = chunk_ranges(self.n_vars);
		let tables = chunks.iter().map(|range| eq_ind_partial_eval_scalars(&point[range.clone()])).collect::<Vec<_>>();
		let mut values = self
			.sets
			.iter()
			.map(|set| {
				set.par_iter()
					.map(|&index| chunks.iter().zip(&tables).map(|(range, table)| table[bits(index, range)]).product::<B128>())
					.sum()
			})
			.collect::<Vec<B128>>();
		for group in &self.stamped {
			let tables = chunks.iter().map(|range| group.table(&point[range.clone()], range)).collect::<Vec<_>>();
			let once = group
				.indices
				.par_iter()
				.map(|&index| chunks.iter().zip(&tables).map(|(range, table)| table[bits(index, range)]).product::<B128>())
				.sum::<B128>();
			let copies = (0..group.k).map(|c| group.copy_factor(c, &(0..0), |v| point[v]).0).sum::<B128>();
			values[group.set] += once * copies;
		}
		values
	}
}

/// Where the batching prover's time goes (parameters section 13.1): off unless [`profile::enable`]
/// was called. A measuring tool; nothing in a proof depends on it.
pub mod profile {
	use std::sync::{Mutex, atomic::{AtomicBool, Ordering}};

	static ON: AtomicBool = AtomicBool::new(false);
	static LOG: Mutex<Vec<(String, f64, f64)>> = Mutex::new(Vec::new());

	pub fn enable() {
		ON.store(true, Ordering::Relaxed);
	}

	/// `YUGEN_RSS=1`: prints the process's resident size at a point (memory diagnosis only).
	pub fn rss_note(at: &str, terms: usize) {
		if std::env::var_os("YUGEN_RSS").is_none() {
			return;
		}
		unsafe extern "C" {
			fn getrusage(who: i32, usage: *mut i64) -> i32;
		}
		let mut buf = [0i64; 32];
		// SAFETY: as in `cpu_seconds`.
		unsafe { getrusage(0, buf.as_mut_ptr()) };
		eprintln!("RSS {at} (terms {terms}): max resident {} MB", buf[4] >> 20);
	}

	pub fn on() -> bool {
		ON.load(Ordering::Relaxed)
	}

	/// Processor seconds of this process so far, user and system (`getrusage`).
	pub fn cpu_seconds() -> f64 {
		unsafe extern "C" {
			fn getrusage(who: i32, usage: *mut i64) -> i32;
		}
		let mut buf = [0i64; 32];
		// SAFETY: the buffer is larger than `struct rusage` (144 bytes on the platforms built for).
		unsafe { getrusage(0, buf.as_mut_ptr()) };
		let micros = |x: i64| (x & 0xffff_ffff) as f64 * 1e-6;
		buf[0] as f64 + micros(buf[1]) + buf[2] as f64 + micros(buf[3])
	}

	/// A started measurement; [`Span::end`] records it under `label`.
	pub struct Span(Option<(std::time::Instant, f64)>);

	pub fn span() -> Span {
		Span(on().then(|| (std::time::Instant::now(), cpu_seconds())))
	}

	impl Span {
		pub fn end(self, label: impl FnOnce() -> String) {
			if let Some((t, c)) = self.0 {
				LOG.lock().unwrap().push((label(), t.elapsed().as_secs_f64(), cpu_seconds() - c));
			}
		}
	}

	/// The records so far, `(label, wall seconds, processor seconds)`, summed by label in first-seen order.
	pub fn take() -> Vec<(String, f64, f64)> {
		let mut out = Vec::<(String, f64, f64)>::new();
		for (label, wall, cpu) in LOG.lock().unwrap().drain(..) {
			match out.iter_mut().find(|row| row.0 == label) {
				Some(row) => {
					row.1 += wall;
					row.2 += cpu;
				}
				None => out.push((label, wall, cpu)),
			}
		}
		out
	}
}

const CHUNK_BITS: usize = 12;

fn chunk_ranges(n_vars: usize) -> Vec<Range<usize>> {
	(0..n_vars).step_by(CHUNK_BITS).map(|start| start..(start + CHUNK_BITS).min(n_vars)).collect()
}

fn bits(index: u128, range: &Range<usize>) -> usize {
	(index >> range.start) as usize & ((1 << range.len()) - 1)
}

/// One claim `sum over o of weights[o] * S~_o(point) = value` in a channel's element type.
#[derive(Clone, Debug)]
pub struct Claim<E> {
	pub point: Vec<E>,
	pub weights: Vec<E>,
	pub value: E,
}

impl Claim<B128> {
	pub fn holds(&self, family: &Family) -> bool {
		let values = family.evaluate(&self.point);
		values.iter().zip(&self.weights).map(|(&s, &w)| s * w).sum::<B128>() == self.value
	}
}

/// The weights `[1, mu, mu^2, ..]`.
pub fn powers<E: Clone + std::ops::Mul<Output = E> + From<B128>>(mu: &E, n: usize) -> Vec<E> {
	let mut out = Vec::with_capacity(n);
	let mut power = E::from(B128::ONE);
	for _ in 0..n {
		out.push(power.clone());
		power = power * mu.clone();
	}
	out
}

/// The verifier of the batching sumcheck over a channel. Every element of every claim must
/// already be in the channel's transcript. `message(last challenge)` gives a round's two
/// coefficients and `finals(last challenge)` the values `S~_o(r)`; a circuit builder passes
/// zeros. Returns the one claim that is left.
pub fn reduce<C: IPVerifierChannel<B128>>(
	channel: &mut C,
	n_vars: usize,
	n_sets: usize,
	claims: &[Claim<C::Elem>],
	mut message: impl FnMut(Option<&C::Elem>) -> [B128; 2],
	finals: impl FnOnce(&C::Elem) -> Vec<B128>,
) -> Result<Claim<C::Elem>, binius_ip::channel::Error>
where
	C::Elem: From<B128>,
{
	assert!(!claims.is_empty() && n_vars >= 1);
	for claim in claims {
		assert_eq!(claim.point.len(), n_vars);
		assert_eq!(claim.weights.len(), n_sets);
	}
	let alpha = channel.sample();
	let coefficients = powers(&alpha, claims.len());
	let mut claim = claims
		.iter()
		.zip(&coefficients)
		.map(|(c, a)| a.clone() * c.value.clone())
		.reduce(|x, y| x + y)
		.expect("at least one claim");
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
	let values = finals(point.last().expect("n_vars >= 1"));
	assert_eq!(values.len(), n_sets);
	let values = values.into_iter().map(|value| channel.observe_one(value)).collect::<Vec<_>>();
	// E_o(r) = sum over i of alpha^i u_{i,o} eq(z_i, r); eq(a, b) = 1 + a + b in characteristic 2.
	let one = C::Elem::from(B128::ONE);
	let mut expected = None::<C::Elem>;
	for (c, a) in claims.iter().zip(&coefficients) {
		let eq = c
			.point
			.iter()
			.zip(&point)
			.map(|(z, r)| one.clone() + z.clone() + r.clone())
			.reduce(|x, y| x * y)
			.expect("n_vars >= 1");
		let weighted = c
			.weights
			.iter()
			.zip(&values)
			.map(|(u, s)| u.clone() * s.clone())
			.reduce(|x, y| x + y)
			.expect("at least one set");
		let term = a.clone() * eq * weighted;
		expected = Some(match expected {
			Some(sum) => sum + term,
			None => term,
		});
	}
	channel.assert_zero(claim - expected.expect("at least one claim"))?;
	let mu = if n_sets > 1 { channel.sample() } else { one };
	let weights = powers(&mu, n_sets);
	let value = weights
		.iter()
		.zip(&values)
		.map(|(u, s)| u.clone() * s.clone())
		.reduce(|x, y| x + y)
		.expect("at least one set");
	Ok(Claim { point, weights, value })
}

/// The prover of [`reduce`].
pub struct Prover<'a> {
	family: &'a Family,
	points: Vec<Vec<B128>>,
	/// `alpha^i u_{i,o}`.
	weights: Vec<Vec<B128>>,
	chunks: Vec<Range<usize>>,
	/// Tensors of each claim's point, per chunk.
	point_tables: Vec<Vec<Vec<B128>>>,
	/// Tensors of the challenges, per finished chunk.
	challenge_tables: Vec<Vec<B128>>,
	challenges: Vec<B128>,
	/// `eq(z_i[..j], r[..j])`.
	prefix: Vec<B128>,
	/// Per claim: its marginal table over the bits of the current chunk that are not bound yet.
	tables: Vec<Vec<B128>>,
}

impl<'a> Prover<'a> {
	/// `alpha` is the challenge [`reduce`] draws first.
	pub fn new(family: &'a Family, claims: &[Claim<B128>], alpha: B128) -> Self {
		let chunks = chunk_ranges(family.n_vars);
		let coefficients = powers(&alpha, claims.len());
		let point_tables = claims
			.iter()
			.map(|claim| chunks.iter().map(|range| eq_ind_partial_eval_scalars(&claim.point[range.clone()])).collect())
			.collect();
		Self {
			family,
			points: claims.iter().map(|claim| claim.point.clone()).collect(),
			weights: claims
				.iter()
				.zip(&coefficients)
				.map(|(claim, &a)| claim.weights.iter().map(|&u| a * u).collect())
				.collect(),
			chunks,
			point_tables,
			challenge_tables: Vec::new(),
			challenges: Vec::new(),
			prefix: vec![B128::ONE; claims.len()],
			tables: Vec::new(),
		}
	}

	/// Each claim's marginal over chunk `at`: for `u` in the chunk,
	/// `sum over o of weights[i][o] * sum over set bits k of S_o with k[chunk] = u of
	/// eq(r, k below the chunk) * eq(z_i, k above the chunk)`.
	fn marginals(&self, at: usize) -> Vec<Vec<B128>> {
		let n_claims = self.points.len();
		let size = 1usize << self.chunks[at].len();
		let mut out = vec![vec![B128::ZERO; size]; n_claims];
		for (o, set) in self.family.sets.iter().enumerate() {
			let partial = set
				.par_chunks(1 << 14)
				.fold(
					|| vec![B128::ZERO; n_claims * size],
					|mut acc, indices| {
						for &index in indices {
							let below = self.chunks[..at]
								.iter()
								.zip(&self.challenge_tables)
								.map(|(range, table)| table[bits(index, range)])
								.product::<B128>();
							let u = bits(index, &self.chunks[at]);
							for i in 0..n_claims {
								let above = self.chunks[at + 1..]
									.iter()
									.zip(&self.point_tables[i][at + 1..])
									.map(|(range, table)| table[bits(index, range)])
									.product::<B128>();
								acc[i * size + u] += below * above;
							}
						}
						acc
					},
				)
				.reduce(
					|| vec![B128::ZERO; n_claims * size],
					|mut a, b| {
						for (x, y) in a.iter_mut().zip(b) {
							*x += y;
						}
						a
					},
				);
			for i in 0..n_claims {
				let weight = self.weights[i][o];
				for (dst, &src) in out[i].iter_mut().zip(&partial[i * size..(i + 1) * size]) {
					*dst += weight * src;
				}
			}
		}
		// Repeated terms: one pass over the terms with the copy bits left out of every table, then
		// the copies as a factor that does not depend on the term (task C-4).
		let bound = self.challenges.len();
		for group in &self.family.stamped {
			let below = self.chunks[..at]
				.iter()
				.map(|range| group.table(&self.challenges[range.clone()], range))
				.collect::<Vec<_>>();
			let above = self
				.points
				.iter()
				.map(|point| self.chunks[at + 1..].iter().map(|range| group.table(&point[range.clone()], range)).collect::<Vec<_>>())
				.collect::<Vec<_>>();
			let partial = group
				.indices
				.par_chunks(1 << 14)
				.fold(
					|| vec![B128::ZERO; n_claims * size],
					|mut acc, indices| {
						for &index in indices {
							let low = self.chunks[..at].iter().zip(&below).map(|(range, table)| table[bits(index, range)]).product::<B128>();
							let u = bits(index, &self.chunks[at]);
							for i in 0..n_claims {
								let high = self.chunks[at + 1..]
									.iter()
									.zip(&above[i])
									.map(|(range, table)| table[bits(index, range)])
									.product::<B128>();
								acc[i * size + u] += low * high;
							}
						}
						acc
					},
				)
				.reduce(
					|| vec![B128::ZERO; n_claims * size],
					|mut a, b| {
						for (x, y) in a.iter_mut().zip(b) {
							*x += y;
						}
						a
					},
				);
			for i in 0..n_claims {
				let weight = self.weights[i][group.set];
				for c in 0..group.k {
					let (factor, inside) = group.copy_factor(c, &self.chunks[at], |v| {
						if v < bound { self.challenges[v] } else { self.points[i][v] }
					});
					let factor = weight * factor;
					for (u, &src) in partial[i * size..(i + 1) * size].iter().enumerate() {
						if src != B128::ZERO {
							out[i][u | inside] += factor * src;
						}
					}
				}
			}
		}
		out
	}

	fn bind(&mut self, r: B128) {
		let j = self.challenges.len();
		for (prefix, point) in self.prefix.iter_mut().zip(&self.points) {
			*prefix *= B128::ONE + point[j] + r;
		}
		for table in &mut self.tables {
			*table = table.chunks_exact(2).map(|pair| pair[0] + r * (pair[0] + pair[1])).collect();
		}
		self.challenges.push(r);
		let at = self.chunks.iter().position(|range| range.contains(&j)).expect("a bound variable");
		if self.chunks[at].end == j + 1 {
			self.challenge_tables.push(eq_ind_partial_eval_scalars(&self.challenges[self.chunks[at].clone()]));
			self.tables.clear();
		}
	}

	/// The two coefficients of the next round; `challenge` is the previous round's.
	pub fn message(&mut self, challenge: Option<B128>) -> [B128; 2] {
		if let Some(r) = challenge {
			self.bind(r);
		}
		let j = self.challenges.len();
		let at = self.chunks.iter().position(|range| range.contains(&j)).expect("a round is left");
		if self.chunks[at].start == j {
			let span = profile::span();
			self.tables = self.marginals(at);
			span.end(|| format!("n={} terms={}: marginal pass, chunk {at}", self.family.n_vars, self.family.n_terms()));
		}
		let span = profile::span();
		let (mut c0, mut c2) = (B128::ZERO, B128::ZERO);
		for ((table, point), &prefix) in self.tables.iter().zip(&self.points).zip(&self.prefix) {
			let rest = eq_ind_partial_eval_scalars(&point[j + 1..self.chunks[at].end]);
			let (mut q0, mut q1) = (B128::ZERO, B128::ZERO);
			for (pair, &eq) in table.chunks_exact(2).zip(&rest) {
				q0 += pair[0] * eq;
				q1 += pair[1] * eq;
			}
			c0 += prefix * (B128::ONE + point[j]) * q0;
			c2 += prefix * (q0 + q1);
		}
		span.end(|| format!("n={} terms={}: round messages", self.family.n_vars, self.family.n_terms()));
		[c0, c2]
	}

	/// `S~_o(r)` once the last challenge is known.
	pub fn finish(mut self, last: B128) -> Vec<B128> {
		self.challenges.push(last);
		let span = profile::span();
		let values = self.family.evaluate(&self.challenges);
		span.end(|| format!("n={} terms={}: final evaluation", self.family.n_vars, self.family.n_terms()));
		values
	}
}

/// Runs [`reduce`] with a real prover on a channel whose elements are field values (a plain
/// transcript or the witness filler). The claims must hold for the returned claim to hold.
pub fn reduce_native<C: IPVerifierChannel<B128, Elem = B128>>(
	channel: &mut C,
	family: &Family,
	claims: &[Claim<B128>],
) -> Result<Claim<B128>, binius_ip::channel::Error> {
	// The prover needs alpha, which `reduce` draws first: it is built at the first message.
	enum Either<'a> {
		Chunked(Prover<'a>),
		Phased(crate::phased::Prover<'a>),
	}
	let prover = std::cell::RefCell::new(None::<Either<'_>>);
	let alpha_cell = std::cell::Cell::new(None::<B128>);
	let mut sampler = AlphaTap { inner: channel, alpha: &alpha_cell };
	reduce(
		&mut sampler,
		family.n_vars,
		family.sets.len(),
		claims,
		|last| {
			let mut slot = prover.borrow_mut();
			let prover = slot.get_or_insert_with(|| {
				let alpha = alpha_cell.get().expect("alpha is drawn first");
				match &family.phased {
					Some(shape) => Either::Phased(crate::phased::Prover::new(shape, claims, alpha)),
					None => Either::Chunked(Prover::new(family, claims, alpha)),
				}
			});
			match prover {
				Either::Chunked(prover) => prover.message(last.copied()),
				Either::Phased(prover) => prover.message(last.copied()),
			}
		},
		|last| match prover.borrow_mut().take().expect("a round ran") {
			Either::Chunked(prover) => prover.finish(*last),
			Either::Phased(prover) => prover.finish(*last),
		},
	)
}

/// A channel that remembers the first challenge drawn through it.
struct AlphaTap<'a, C> {
	inner: &'a mut C,
	alpha: &'a std::cell::Cell<Option<B128>>,
}

impl<C: IPVerifierChannel<B128, Elem = B128>> IPVerifierChannel<B128> for AlphaTap<'_, C> {
	type Elem = B128;

	fn recv_one(&mut self) -> Result<B128, binius_ip::channel::Error> {
		self.inner.recv_one()
	}

	fn sample(&mut self) -> B128 {
		let value = self.inner.sample();
		if self.alpha.get().is_none() {
			self.alpha.set(Some(value));
		}
		value
	}

	fn observe_one(&mut self, val: B128) -> B128 {
		self.inner.observe_one(val)
	}

	fn assert_zero(&mut self, val: B128) -> Result<(), binius_ip::channel::Error> {
		self.inner.assert_zero(val)
	}
}
