//! Parallel-round batching of a node's deferred claims: protocol **P-sh** (shared challenges,
//! separate round polynomials). The whole protocol is this module; `node::batch_all` calls
//! [`run`] and nothing else.
//!
//! # What it is
//!
//! A node reduces the claims its slots deferred to one claim a *group* (a shape of claim:
//! `batch.rs`, head). The sequential form (`batch::reduce`, one sumcheck after the other) uses
//! `1 + n_g + [n_sets > 1]` verifier messages a group. Here the groups' sumchecks run in the
//! same global rounds and take the **same** challenge in each:
//!
//! ```text
//! before round 0   every claim element of every group is absorbed            (C-2)
//! round 0          one alpha; each group's running claim starts at
//!                  sum_i alpha^i v_i over its own claims                       (C-1, U-2)
//! round j = 1..n_max   for each group active in round j, in group order:
//!                  c0, c2 of its own round polynomial are absorbed;            (C-3)
//!                  then ONE challenge r_j; each active group folds its own
//!                  claim with its own c0, c2 and c1 = claim + c2               (C-1, C-3, C-5)
//! after round n_max    for each group, in group order: its s_o, absorbed;      (C-2)
//!                  then each group's final check;                              (C-6)
//!                  then ONE mu, drawn only if some group has more than one set (C-2, C-4)
//! ```
//!
//! **Alignment (U-1): end-aligned.** With `n_max` the largest `n_g`, group `g` is active in
//! global rounds `n_max - n_g + 1 ..= n_max` ([`Schedule::start`]); its reduced point is the
//! last `n_g` shared challenges in order. Verifier messages: `n_max + 1`, and one more when
//! `mu` is drawn ([`Schedule::verifier_messages`]).
//!
//! # Provenance
//!
//! * The protocol P-sh and its choices U-1 to U-4: `yugen-proofs/docs/decision-b-parallel-batching.md`
//!   section 3 (the Ycash developers, 2026; system B's proposal, fixed there). Its soundness is
//!   **Lemma P** of that record, section 5 (Original (the Ycash developers, 2026), refereed:
//!   `yugen-proofs/docs/b-batching-and-hash-referee.md` section 2.1, PASS), with **Lemma R**
//!   (Adapted there from the textbook sumcheck analysis) for one group. Lemma P is stated for
//!   the round-by-round soundness of Sharp and Grubbs, "Faster and Smaller Anonymous
//!   Credentials from Standardized Signatures", ePrint 2026/2615, Definition 2.24 (a), as the
//!   record reads it; this repository did not read that paper for this module and takes the
//!   definition through the record.
//! * The conditions **C-1 to C-8** named in the comments below are the referee's
//!   (`b-batching-and-hash-referee.md` section 6); each is enforced where its name appears.
//!   The referee's verdict covers the design; **this code is new and is not yet refereed.**
//! * The excluded variant (a short group's claim added to a common running claim when it
//!   starts, coefficients fixed at round 0) is finding PB-3 of the record: forged with
//!   probability 1 in characteristic 2. Nothing here adds two running claims (C-1);
//!   `tests/pbatch.rs` and `tests/pbatch_toy.rs` hold the tests of record.
//! * Written here (the Ycash developers, 2026): this module, [`Schedule`], the inner label
//!   ([`label`]), the mutation switches [`Rules`].
//!
//! # Conditions, where each is enforced
//!
//! | | Where |
//! |---|---|
//! | C-1 | [`run`]: `claims[g]` is written at `alpha` and then only by group `g`'s own fold; no expression reads two groups' running claims or coefficients |
//! | C-2 | [`run`]: `bind` (every element) precedes `sample` (alpha); the loop over every group's `s_o` precedes the `mu` draw |
//! | C-3 | [`run`]: in a round, the loop that observes every active group's `c0, c2` ends before `sample`; `c1 = claims[g] + c2` uses the group's own claim |
//! | C-4 | [`Schedule::of`] reads the group shapes only; [`label`] binds the schedule into the inner transcript; the node's key digest binds the circuit (the shapes) into the statement identifier |
//! | C-5 | [`run`]: every active group folds with, and pushes to its point, the one `r` as drawn |
//! | C-6 | [`run`]: `assert_zero` of every group's final check; a group of one set exports `[1]` and its `s`, with no `mu` |
//! | C-7 | [`label`]: the first element absorbed names this protocol, its version ([`VERSION`]) and the schedule; `node.rs` cannot build a node without it, so a node circuit made with this step has another key digest and another statement identifier than one made with the sequential step |
//! | C-8 | This module is called from `node::batch_all` only; no leaf (wallet) circuit or prover reaches it (`tests/pbatch.rs`, `c8_the_step_is_in_node_main_only`) |

use binius_field::Field;
use binius_ip::channel::IPVerifierChannel;
use binius_verifier::config::B128;

use crate::batch::{Claim, Family, powers};

/// Version of the protocol text above. It is part of [`label`]: a change of the step is a
/// change of this number, of every node circuit, and so of every node's statement identifier.
/// 1 is the first parallel form (the sequential form had no label).
pub const VERSION: u8 = 1;

/// Mutation switches (tests only; RT-2). The fields exist only in a build with the
/// `test-switches` feature (code referee MINOR-3): a production build can construct only the
/// built rules, `Rules::default()`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Rules {
	/// Breaks C-3: in each round the challenge is drawn before the last active group's
	/// coefficients are absorbed (they are absorbed after it).
	#[cfg(feature = "test-switches")]
	pub draw_before_last_group: bool,
	/// Breaks C-2 (second half): `mu` is drawn before the last group's `s_o` are absorbed.
	#[cfg(feature = "test-switches")]
	pub mu_before_last_finals: bool,
	/// Breaks C-2 (first half; code referee MINOR-2): `alpha` is drawn before the last bound
	/// element is absorbed (it is absorbed after `alpha`).
	#[cfg(feature = "test-switches")]
	pub alpha_before_last_bind: bool,
}

impl Rules {
	fn draw_before_last_group(&self) -> bool {
		#[cfg(feature = "test-switches")]
		return self.draw_before_last_group;
		#[cfg(not(feature = "test-switches"))]
		false
	}
	fn mu_before_last_finals(&self) -> bool {
		#[cfg(feature = "test-switches")]
		return self.mu_before_last_finals;
		#[cfg(not(feature = "test-switches"))]
		false
	}
	fn alpha_before_last_bind(&self) -> bool {
		#[cfg(feature = "test-switches")]
		return self.alpha_before_last_bind;
		#[cfg(not(feature = "test-switches"))]
		false
	}
}

/// The shape of one group: variables and sets. Nothing else of a group enters the schedule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GroupShape {
	pub n_vars: usize,
	pub n_sets: usize,
}

/// Which group is active in which global round, and whether `mu` is drawn: a function of the
/// group shapes alone (**C-4**).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Schedule {
	pub shapes: Vec<GroupShape>,
	pub n_max: usize,
	pub mu: bool,
}

impl Schedule {
	pub fn of(shapes: &[GroupShape]) -> Self {
		assert!(!shapes.is_empty() && shapes.iter().all(|shape| shape.n_vars >= 1 && shape.n_sets >= 1));
		Self {
			shapes: shapes.to_vec(),
			n_max: shapes.iter().map(|shape| shape.n_vars).max().expect("a group"),
			mu: shapes.iter().any(|shape| shape.n_sets > 1),
		}
	}

	/// The first global round (1-based) of group `g`: **end alignment (U-1)**.
	pub fn start(&self, g: usize) -> usize {
		self.n_max - self.shapes[g].n_vars + 1
	}

	/// Whether group `g` sends a round polynomial in global round `j` (`1 ..= n_max`).
	pub fn active(&self, g: usize, j: usize) -> bool {
		(self.start(g)..=self.n_max).contains(&j)
	}

	/// Verifier messages of the step: `alpha`, one a round, `mu` if drawn.
	pub fn verifier_messages(&self) -> usize {
		1 + self.n_max + usize::from(self.mu)
	}

	/// Field elements the prover sends: two a group a round it is active in, and its `s_o`.
	pub fn prover_elements(&self) -> usize {
		self.shapes.iter().map(|shape| 2 * shape.n_vars + shape.n_sets).sum()
	}

	/// Fixed-length encoding of the schedule (the group shapes in order; everything else of
	/// the schedule is a function of them).
	pub fn bytes(&self) -> Vec<u8> {
		let mut out = (self.shapes.len() as u32).to_le_bytes().to_vec();
		for shape in &self.shapes {
			out.extend_from_slice(&(shape.n_vars as u32).to_le_bytes());
			out.extend_from_slice(&(shape.n_sets as u32).to_le_bytes());
		}
		out
	}
}

/// The label of the inner batching transcript (**C-7**, **C-4**): one field element, the first
/// thing the step absorbs. It is SHA-256 of a context string, [`VERSION`], the claim count of
/// each group and the schedule's bytes, read as a field element (the first words of the
/// digest; a binary field of `2^128` or `2^256` elements has no invalid pattern).
#[cfg(feature = "recursion")]
pub fn label(schedule: &Schedule, claim_counts: &[usize]) -> B128 {
	use digest::Digest;
	let mut hasher = <binius_hash::StdDigest as Digest>::new();
	hasher.update(b"Yugen/B/node-batching/P-sh");
	hasher.update([VERSION]);
	hasher.update(schedule.bytes());
	for &count in claim_counts {
		hasher.update((count as u32).to_le_bytes());
	}
	let digest: [u8; 32] = hasher.finalize().into();
	let words: [u64; 4] = std::array::from_fn(|i| u64::from_le_bytes(digest[8 * i..8 * i + 8].try_into().expect("8 bytes")));
	// The step exists in a build with the node circuits only: without `recursion` neither
	// this function nor `run` is compiled (code referee NOTE-2).
	binius_recursion::symbolic::elem_of_words(&words.map(binius_core::word::Word::from_u64)[..binius_recursion::symbolic::ELEM_WIRES])
}

/// What the verifier asks of the prover in a round.
pub struct Ask<'a, E> {
	pub group: usize,
	/// The group's own round, from 0.
	pub round: usize,
	/// The challenge of the previous global round (`None` in global round 1).
	pub last: Option<&'a E>,
	/// The challenge of **this** round. `None` under the built rules: a prover never sees it
	/// before its coefficients are absorbed. `Some` only under a mutated [`Rules`] (RT-2); the
	/// field exists only with the `test-switches` feature (code referee MINOR-3).
	#[cfg(feature = "test-switches")]
	pub current: Option<&'a E>,
}

/// One group as [`run`] takes it: its shape and its claims (already weighted by any flag).
pub struct Group<'a, E> {
	pub shape: GroupShape,
	pub claims: &'a [Claim<E>],
}

/// The verifier of P-sh over a channel: on the builder channel it is the gadget of a node's
/// main circuit, on the filler channel the witness replay, on a plain transcript the native
/// reference.
///
/// * `bind`: every element the claims are made of (every slot's claim elements and flags), in
///   the node's order, each with its native value; they are absorbed here, before anything is
///   drawn. An element absorbed is a fresh element of the channel asserted equal to the given
///   one, as `node::batch_all` always did.
/// * `message(ask)`: the two coefficients `c0, c2` of group `ask.group` in its round
///   `ask.round`. `finals(g, last, mu)`: the values `S~_o(r_g)` of group `g` (`mu` is `None`
///   under the built rules).
///
/// Returns one claim a group, at the group's suffix of the shared challenges.
#[allow(clippy::too_many_arguments)]
pub fn run<C: IPVerifierChannel<B128>>(
	channel: &mut C,
	bind: &[(C::Elem, B128)],
	groups: &[Group<'_, C::Elem>],
	rules: Rules,
	mut message: impl FnMut(Ask<'_, C::Elem>) -> [B128; 2],
	mut finals: impl FnMut(usize, &C::Elem, Option<&C::Elem>) -> Vec<B128>,
) -> Result<Vec<Claim<C::Elem>>, binius_ip::channel::Error>
where
	C::Elem: From<B128>,
{
	let schedule = Schedule::of(&groups.iter().map(|group| group.shape).collect::<Vec<_>>());
	for group in groups {
		assert!(!group.claims.is_empty(), "a group has a claim");
		for claim in group.claims {
			assert_eq!(claim.point.len(), group.shape.n_vars);
			assert_eq!(claim.weights.len(), group.shape.n_sets);
		}
	}

	// C-7, C-4: the label of this protocol, its version and the schedule opens the inner
	// transcript, as a constant of the circuit.
	let tag = label(&schedule, &groups.iter().map(|group| group.claims.len()).collect::<Vec<_>>());
	let bound = channel.observe_one(tag);
	channel.assert_zero(bound - C::Elem::from(tag))?;

	// C-2 (first half): every claim element of every group, and every flag, is absorbed
	// before `alpha` is drawn. Nothing below this loop reads a claim that it did not bind.
	// (Mutation `alpha_before_last_bind` holds the last bound element back until after
	// `alpha`: MINOR-2.)
	let held_bind = if rules.alpha_before_last_bind() { bind.len().checked_sub(1) } else { None };
	for (i, (elem, native)) in bind.iter().enumerate() {
		if Some(i) == held_bind {
			continue;
		}
		let bound = channel.observe_one(*native);
		channel.assert_zero(bound - elem.clone())?;
	}

	// Round 0: ONE alpha for all groups (U-2). C-1: each group's running claim is initialised
	// here, once, from its own claims only: `sum_i alpha^i v_i`, `i` the claim's place in its
	// own group, so the first claim of every group has coefficient 1.
	let alpha = channel.sample();
	if let Some(i) = held_bind {
		let bound = channel.observe_one(bind[i].1);
		channel.assert_zero(bound - bind[i].0.clone())?;
	}
	let coefficients = groups.iter().map(|group| powers(&alpha, group.claims.len())).collect::<Vec<_>>();
	let mut claims = groups
		.iter()
		.zip(&coefficients)
		.map(|(group, powers)| {
			group
				.claims
				.iter()
				.zip(powers)
				.map(|(claim, a)| a.clone() * claim.value.clone())
				.reduce(|x, y| x + y)
				.expect("a group has a claim")
		})
		.collect::<Vec<C::Elem>>();
	let mut points = groups.iter().map(|group| Vec::<C::Elem>::with_capacity(group.shape.n_vars)).collect::<Vec<_>>();

	// Global rounds 1 ..= n_max. C-4: which groups are active is `schedule.active`, a function
	// of the shapes.
	let mut last = None::<C::Elem>;
	for j in 1..=schedule.n_max {
		let active = (0..groups.len()).filter(|&g| schedule.active(g, j)).collect::<Vec<_>>();
		// C-3: every active group's c0, c2 are absorbed, in group order, before the challenge.
		// (Mutation `draw_before_last_group` holds the last active group back: RT-2.)
		let held = if rules.draw_before_last_group() { active.last().copied() } else { None };
		let mut sent = Vec::<(usize, C::Elem, C::Elem)>::with_capacity(active.len());
		for &g in &active {
			if Some(g) == held {
				continue;
			}
			let [c0, c2] = message(Ask { group: g, round: j - schedule.start(g), last: last.as_ref(), #[cfg(feature = "test-switches")]
				current: None });
			let c0 = channel.observe_one(c0);
			let c2 = channel.observe_one(c2);
			sent.push((g, c0, c2));
		}
		// ONE challenge for the round.
		let r = channel.sample();
		if let Some(g) = held {
			let [c0, c2] = message(Ask { group: g, round: j - schedule.start(g), last: last.as_ref(), #[cfg(feature = "test-switches")]
				current: Some(&r) });
			let c0 = channel.observe_one(c0);
			let c2 = channel.observe_one(c2);
			sent.push((g, c0, c2));
		}
		for (g, c0, c2) in sent {
			// C-1, C-3: the group's own claim, its own coefficients, the linear coefficient
			// implicit from its OWN claim (`g(0) + g(1) = claim` holds by construction in
			// characteristic 2). C-5: the whole challenge, as drawn.
			let c1 = claims[g].clone() + c2.clone();
			claims[g] = c0 + r.clone() * (c1 + c2 * r.clone());
			points[g].push(r.clone());
		}
		last = Some(r);
	}
	let last = last.expect("n_max >= 1");

	// C-2 (second half): every group's s_o is absorbed, in group order, before `mu`.
	// (Mutation `mu_before_last_finals` draws `mu` before the last group's: RT-2.)
	let mut values = Vec::<Vec<C::Elem>>::with_capacity(groups.len());
	let mut early_mu = None::<C::Elem>;
	for (g, group) in groups.iter().enumerate() {
		if rules.mu_before_last_finals() && g == groups.len() - 1 && schedule.mu {
			early_mu = Some(channel.sample());
		}
		let given = finals(g, &last, early_mu.as_ref());
		assert_eq!(given.len(), group.shape.n_sets);
		values.push(given.into_iter().map(|value| channel.observe_one(value)).collect());
	}

	// C-6: every group's final check is asserted:
	// `claim_g = sum_i alpha^i eq(z_i, r_g) sum_o u_(i,o) s_o`, with `r_g` the group's own
	// point (eq(a, b) = 1 + a + b a coordinate in characteristic 2).
	let one = C::Elem::from(B128::ONE);
	for (g, group) in groups.iter().enumerate() {
		assert_eq!(points[g].len(), group.shape.n_vars, "U-1: the group's point is the last n_g shared challenges");
		let mut expected = None::<C::Elem>;
		for (claim, a) in group.claims.iter().zip(&coefficients[g]) {
			let eq = claim
				.point
				.iter()
				.zip(&points[g])
				.map(|(z, r)| one.clone() + z.clone() + r.clone())
				.reduce(|x, y| x * y)
				.expect("n_vars >= 1");
			let weighted = claim
				.weights
				.iter()
				.zip(&values[g])
				.map(|(u, s)| u.clone() * s.clone())
				.reduce(|x, y| x + y)
				.expect("at least one set");
			let term = a.clone() * eq * weighted;
			expected = Some(match expected {
				Some(sum) => sum + term,
				None => term,
			});
		}
		channel.assert_zero(claims[g].clone() - expected.expect("a group has a claim"))?;
	}

	// ONE mu, after every s_o (C-2), drawn only if some group has more than one set (C-4: a
	// function of the shapes). C-6: a group of one set exports its claim with no mu.
	let mu = match (schedule.mu, early_mu) {
		(false, _) => None,
		(true, Some(mu)) => Some(mu),
		(true, None) => Some(channel.sample()),
	};
	Ok(groups
		.iter()
		.zip(points)
		.zip(values)
		.map(|((group, point), values)| {
			if group.shape.n_sets == 1 {
				Claim { point, weights: vec![one.clone()], value: values[0].clone() }
			} else {
				let weights = powers(mu.as_ref().expect("drawn when a group has more than one set"), group.shape.n_sets);
				let value = weights
					.iter()
					.zip(&values)
					.map(|(u, s)| u.clone() * s.clone())
					.reduce(|x, y| x + y)
					.expect("at least one set");
				Claim { point, weights, value }
			}
		})
		.collect())
}

/// A channel that records every challenge drawn through it, in order (the prover's view of
/// the verifier's messages).
pub struct Tap<'a, C> {
	pub inner: &'a mut C,
	pub drawn: &'a std::cell::RefCell<Vec<B128>>,
}

impl<C: IPVerifierChannel<B128, Elem = B128>> IPVerifierChannel<B128> for Tap<'_, C> {
	type Elem = B128;

	fn recv_one(&mut self) -> Result<B128, binius_ip::channel::Error> {
		self.inner.recv_one()
	}

	fn sample(&mut self) -> B128 {
		let value = self.inner.sample();
		self.drawn.borrow_mut().push(value);
		value
	}

	fn observe_one(&mut self, val: B128) -> B128 {
		self.inner.observe_one(val)
	}

	fn assert_zero(&mut self, val: B128) -> Result<(), binius_ip::channel::Error> {
		self.inner.assert_zero(val)
	}
}

/// The prover of one group: the chunked or the phased prover of `batch.rs` / `phased.rs`
/// (unchanged: a group's messages are those of its own sumcheck), or none for a group whose
/// every claim has weight zero (its polynomial is zero and every message is zero).
enum GroupProver<'a> {
	Chunked(crate::batch::Prover<'a>),
	Phased(crate::phased::Prover<'a>),
	Zero,
}

/// Runs [`run`] with real provers on a channel whose elements are field values (a plain
/// transcript or the witness filler). Every group's prover is live from `alpha` to the end:
/// round `j`'s challenge depends on every active group's round-`j` message. `families[g]` is
/// read unless every claim of group `g` has weight zero.
pub fn run_native<'a, C: IPVerifierChannel<B128, Elem = B128>>(
	channel: &mut C,
	bind: &[B128],
	families: &[&'a Family],
	groups: &[Group<'a, B128>],
) -> Result<Vec<Claim<B128>>, binius_ip::channel::Error> {
	assert_eq!(families.len(), groups.len());
	let drawn = std::cell::RefCell::new(Vec::<B128>::new());
	let provers = std::cell::RefCell::new(Vec::<GroupProver<'a>>::new());
	let start = |provers: &mut Vec<GroupProver<'a>>| {
		if provers.is_empty() {
			let alpha = drawn.borrow()[0];
			for (group, family) in groups.iter().zip(families) {
				let dead = group.claims.iter().all(|claim| claim.weights.iter().all(|&u| u == B128::ZERO));
				provers.push(if dead {
					GroupProver::Zero
				} else {
					assert_eq!((family.n_vars, family.sets.len()), (group.shape.n_vars, group.shape.n_sets));
					match &family.phased {
						Some(shape) => GroupProver::Phased(crate::phased::Prover::new(shape, group.claims, alpha)),
						None => GroupProver::Chunked(crate::batch::Prover::new(family, group.claims, alpha)),
					}
				});
			}
		}
	};
	let mut tap = Tap { inner: channel, drawn: &drawn };
	let bind = bind.iter().map(|&elem| (elem, elem)).collect::<Vec<_>>();
	run(
		&mut tap,
		&bind,
		groups,
		Rules::default(),
		|ask| {
			let mut provers = provers.borrow_mut();
			start(&mut provers);
			// A group's own first round takes no challenge; later rounds take the previous
			// shared challenge.
			let challenge = if ask.round == 0 { None } else { ask.last.copied() };
			match &mut provers[ask.group] {
				GroupProver::Chunked(prover) => prover.message(challenge),
				GroupProver::Phased(prover) => prover.message(challenge),
				GroupProver::Zero => [B128::ZERO; 2],
			}
		},
		|g, last, _| {
			let mut provers = provers.borrow_mut();
			match std::mem::replace(&mut provers[g], GroupProver::Zero) {
				GroupProver::Chunked(prover) => prover.finish(*last),
				GroupProver::Phased(prover) => prover.finish(*last),
				GroupProver::Zero => vec![B128::ZERO; groups[g].shape.n_sets],
			}
		},
	)
}
