//! Parameter rows: everything about a proof's security parameters that is data.
//!
//! A [`Row`] fixes the level, the rate, the number of FRI test queries, the grinding (none), the
//! digest length, the challenge field and the tree bound the row was solved for. Its bytes are
//! part of the statement identifier (`prove::StatementId`), so a proof made under one row is
//! refused under any other. The verifier and prover objects are set up from a row
//! ([`Row::verifier`], [`Row::zk_verifier`]); nothing in this repository reads the pin's
//! `SECURITY_BITS` any more.
//!
//! The challenge field is a type of the build (`binius_field::arch::ChallengeField`, selected by
//! the cargo feature `cat1`): a row whose field is not the build's cannot be set up
//! ([`Row::check_build`]). A change of level within one field (queries, rate, tree bound) is a
//! change of this table only.
//!
//! Figures: `docs/parameters.md` section 2a (the category 1 row and its certification) and
//! section 1 (the pin's row).

use binius_core::constraint_system::ConstraintSystem;
use binius_field::{BinaryField, arch::ChallengeField};
use binius_hash::StdHashSuite;
use binius_verifier::{Verifier, zk_config::ZKVerifier};

/// What a row's query count was solved for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Level {
	/// The pin's constant: 96 bits for the query phase alone, one proof, no tree.
	Pin96 = 0,
	/// NIST category 1 from proven bounds for a whole tree of at most [`Row::tree_proofs`]
	/// proofs, every round of every proof counted, no grinding.
	Cat1 = 1,
	/// **Candidate, under review; not adopted.** Category 1 for the same tree with the query
	/// phase in the list-decoding (Johnson) regime at proximity parameter `m`
	/// (`yugen-proofs/docs/binius-johnson-row.md`, lemmas L-J1 to L-J3 and section 7.2; the
	/// regime is that of Haböck, "Basefold in the List Decoding Regime", ePrint 2024/1571,
	/// Theorem 1: proximity `theta = 1 - (1 + 1/(2m)) sqrt(rho)`). The shipping row is [`Level::Cat1`].
	Cat1Johnson = 2,
}

/// A challenge field the proof system can be built over.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum FieldId {
	/// GF(2^128), the GHASH field (the pin's).
	Ghash128 = 0,
	/// GF(2^256) = GHASH[Y] / (Y^2 + X Y + X) (`binius_field::GhashSq256b`).
	GhashSq256 = 1,
}

impl FieldId {
	pub const fn bits(self) -> u16 {
		match self {
			FieldId::Ghash128 => 128,
			FieldId::GhashSq256 => 256,
		}
	}

	pub const fn name(self) -> &'static str {
		match self {
			FieldId::Ghash128 => "ghash128",
			FieldId::GhashSq256 => "ghash128[Y]/(Y^2+X*Y+X)",
		}
	}

	/// The field of this build.
	pub const fn of_build() -> Self {
		if ChallengeField::N_BITS == 256 { FieldId::GhashSq256 } else { FieldId::Ghash128 }
	}
}

/// The hash of a proof's Merkle commitments (leaves and inner nodes). The transcript is SHA-256
/// and the statement Keccak in either case.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum MerkleHash {
	/// SHA-256 leaves, one SHA-256 compression from a domain-separating state a node (the pin's).
	Sha256 = 0,
	/// BLAKE3 leaves and nodes (cargo feature `blake3`; VENDOR.md change 28).
	Blake3 = 1,
}

impl MerkleHash {
	/// The Merkle hash of this build.
	pub const fn of_build() -> Self {
		if cfg!(feature = "blake3") { MerkleHash::Blake3 } else { MerkleHash::Sha256 }
	}
}

/// One parameter row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Row {
	pub level: Level,
	/// Bits every round of every proof of the tree must reach, in hundredths (`Cat1`), or the
	/// query-phase target (`Pin96`: 9,600).
	pub round_centibits: u16,
	pub log_inv_rate: u8,
	pub n_queries: u16,
	/// Proof-of-work bits. Zero in every row: no part of the soundness is grinding.
	pub grinding_bits: u8,
	pub digest_bits: u16,
	pub field: FieldId,
	/// The largest number of proofs in one tree the row covers (0: a single proof, no tree).
	pub tree_proofs: u32,
	/// Bits of one cell of the packed trace: the field's bits, or 128 under a 256-bit field for
	/// the mixed form T (`yugen-proofs/docs/binius-extension-challenges.md` section 3.1; VENDOR.md
	/// change 27).
	pub cell_bits: u16,
	/// Bits of salt in every leaf of a hiding commitment: 256, 384, 512 or 576 (VENDOR.md change 26).
	pub salt_bits: u16,
	/// The proximity parameter `m` of a list-decoding row (0: unique decoding). The list size
	/// every algebraic term is multiplied by is `(m + 1/2) / sqrt(rho)` ([`Row::list_size`]):
	/// the conservative figure (29.70 at rate 1/8, 42 at 1/16); DKT26 (38) gives 19 and 31
	/// (finding R8-14 of `yugen-proofs/docs/soundness-rev8-referee.md`, section 6.4).
	pub proximity_m: u16,
	/// The hash of the Merkle commitments.
	pub merkle_hash: MerkleHash,
	/// The long-output function of the spBCS transcript's streams (VENDOR.md change 31).
	pub stream: Stream,
	/// The deepest Merkle layer a multi-opening sends in full (the cap layer); 0: the pin's rule
	/// alone, `min(ceil(log2 queries), tree depth)`. With a cap the depth is
	/// `min(rule, layer_cap)` (VENDOR.md change 35; `docs/parameters.md` 9.3 b', section 11).
	pub layer_cap: u8,
}

/// The stream function of the spBCS transcript (`yugen-proofs/docs/qrom-compilation.md` 2.2,
/// 2.5). SHAKE256 is the default and the cheaper in circuit (measured, `docs/parameters.md`
/// section 10.3); counter-mode SHA-256 is the cargo feature `stream-ctr`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Stream {
	Shake256 = 0,
	Sha256Ctr = 1,
}

impl Stream {
	pub const fn of_build() -> Self {
		if cfg!(feature = "stream-ctr") { Stream::Sha256Ctr } else { Stream::Shake256 }
	}
}

/// Version of the framing every row identifier names: the spBCS transcript (tags 0x20 and
/// 0x23, label "Yugen/spBCS/B/v1", 80-byte proof salt since version 3; 64 bytes before), SHA-256 leaves tagged 0x21 with
/// compression nodes from the domain-separated state, or BLAKE3 `derive_key` leaves and nodes
/// under the contexts of `binius_hash::blake3` (VENDOR.md changes 31 and 32). Version 2
/// (VENDOR.md changes 34 to 36): query positions de-duplicated in the proof, salted fold-round
/// trees in a hiding proof, the terminal check by evaluation.
/// Version 3 (security profile Y, lead decision of 2026-11-20 after `yugen-proofs/docs/
/// zk-quantum.md` 2.2; `decision-security-profile.md` W-5): the proof salt is 80 bytes.
pub const FRAMING_VERSION: u8 = 3;

/// The salt length of every row unless the lead architect adopts a longer one: `2 lambda` at
/// `lambda = 128` (Ben-Sasson, Chiesa, Spooner, ePrint 2016/116, Section 3.2).
pub const DEFAULT_SALT_BITS: u16 = 256;
/// The salt length of the category 1 rows (lead decision P2, 2026-11-19): 512 bits, so the salt
/// is the whole final hash block of every salted leaf and no padding question arises
/// (`docs/parameters.md` 10.4 (iv)). A row may name another allowed length (the security profile
/// may set 768).
/// Security profile Y (`yugen-proofs/docs/decision-security-profile.md`, W-5, row (P)): 768
/// bits (96 bytes) since 2026-11-20, against the floor of 79 bytes at `Q = 2^37`.
pub const CAT1_SALT_BITS: u16 = 768;
/// The cap layer of the category 1 rows: depth 5 at every rate (lead decision of 2026-11-19 on
/// the fourteenth agent's question: a cap layer in 3 to 5 with query groups, chosen by count;
/// `docs/parameters.md` section 15.3 and the decision record 15.8). With query groups a
/// lower cap moves rows from the residue, which every reader of a node's wiring shape reads,
/// into the group, which is read once. Counted at 184 queries (the count before the calculator's
/// revision 9; the row is 192 queries since, `docs/parameters.md` section 16.1) and rate 1/8 (residue AND rows at
/// depth 7, 5, 4, 3): the level-1 slot 607,291, 527,611, 514,331, 507,691; the leaf slot
/// 769,182, 673,566, 657,630, 649,662. Depth 5 takes four fifths of the gain; at depth 3 the
/// leaf slot's group of two queries is 33,484 AND rows and no longer fits its 2^15 block (the
/// slot would pad to 2^23), and depth 4 leaves that group 4% of its block. Before query
/// groups the table was `[5, 6, 7, 7]` by rate (section 12.5): identifiers made under it are
/// other identifiers. Provenance: Original (the Ycash developers, 2026): a parameter choice
/// on the pin's rule (`optimal_verify_layer`); no soundness term moves (the cap layer is sent
/// in full and hashed to the root at any depth).
pub const CAT1_LAYER_CAP: u8 = 5;
/// The cap layer of a category 1 row by `log_inv_rate`.
const CAT1_LAYER_CAPS: [u8; 5] = [0, CAT1_LAYER_CAP, CAT1_LAYER_CAP, CAT1_LAYER_CAP, CAT1_LAYER_CAP];

/// Queries of the pin at its 96-bit constant: `ceil(96 / -log2((1 + rho) / 2))`.
const PIN96_QUERIES: [u16; 5] = [0, 232, 142, 116, 106];
/// Queries of the category 1 row under the counting convention "every t" (calculator revision 9,
/// `yugen-proofs/soundness/CHANGELOG.md`; decision record
/// `yugen-proofs/docs/decision-qrom-counting.md`, lead architect 2026-11-19): the least fixed
/// point of `q * -log2((1 + rho) / 2) >= need(q)`, where the need of a round is
/// `129 + log2(N) + log2(1 + k_q)` with `N = 20,000` proofs and `k_q` the hash queries of the
/// row's own verifier (Sharp and Grubbs, "Faster and Smaller Anonymous Credentials from
/// Standardized Signatures", ePrint 2026/2615, Theorem 6.6 (2) and Definitions H.3, H.4 as that
/// record reads them; `k_q` is the calculator's `category.b_counts`). Published bound, applied;
/// the counts are the calculator's, reproduced by `soundness/rev9_rows.py`.
/// Before revision 9 (convention `t >= k_q`, one need of 152.52 bits): `[0, 368, 226, 184, 168]`;
/// identifiers made under those rows are other identifiers. At rate 1/4 the row is the smallest
/// count, 235 (0.52 bits of margin); the 226 built before does not meet the need.
const CAT1_QUERIES: [u16; 5] = [0, 385, 235, 192, 174];
/// `k_q` of each category 1 row at its count (calculator revision 9), by `log_inv_rate`.
pub const CAT1_KQ: [u32; 5] = [0, 74_010, 47_520, 40_416, 37_896];
/// The bits a round must reach in the category 1 row, in hundredths, by `log_inv_rate`: the
/// row's own need `129 + log2(20,000) + log2(1 + k_q)` rounded up (159.47, 158.83, 158.60,
/// 158.50). Before revision 9 this was one figure for every rate, 15,252.
pub const CAT1_ROUND_CENTIBITS: [u16; 5] = [0, 15_947, 15_883, 15_860, 15_850];
/// The candidate Johnson row (`binius-johnson-row.md` section 7.2 for the regime; the count under
/// "every t" from calculator revision 9): `m = 10`, 111 queries at rate 1/8 (1.4296 bits a
/// query, 158.69 bits against a need of 157.87; 107 before revision 9). Other rates have no row
/// in that document at `m = 10` but 1/16.
pub const JOHNSON_M: u16 = 10;
pub const JOHNSON_QUERIES_RATE_8: u16 = 111;
/// The candidate row at rate 1/16 (`binius-johnson-row.md` revision 2; the referee's C-7): 82
/// queries under "every t" (80 before revision 9).
pub const JOHNSON_QUERIES_RATE_16: u16 = 82;
/// `k_q` and the need in hundredths of the candidate rows at rates 1/8 and 1/16 (revision 9).
pub const JOHNSON_KQ: [u32; 2] = [24_378, 19_128];
pub const JOHNSON_ROUND_CENTIBITS: [u16; 2] = [15_787, 15_752];
/// The tree bound of specification 0.3.2 (`MAX_TREE_PROOFS`).
pub const MAX_TREE_PROOFS: u32 = 20_000;

impl Row {
	/// The row of `level` at rate `2^-log_inv_rate` (1 to 4).
	pub fn new(level: Level, log_inv_rate: usize) -> Self {
		assert!((1..=4).contains(&log_inv_rate), "rows exist for rates 1/2 to 1/16");
		match level {
			Level::Pin96 => Row {
				level,
				round_centibits: 9_600,
				log_inv_rate: log_inv_rate as u8,
				n_queries: PIN96_QUERIES[log_inv_rate],
				grinding_bits: 0,
				digest_bits: 256,
				field: FieldId::Ghash128,
				tree_proofs: 0,
				cell_bits: 128,
				salt_bits: DEFAULT_SALT_BITS,
				proximity_m: 0,
				merkle_hash: MerkleHash::of_build(),
				stream: Stream::of_build(),
				layer_cap: 0,
			},
			Level::Cat1 => Row {
				level,
				round_centibits: CAT1_ROUND_CENTIBITS[log_inv_rate],
				log_inv_rate: log_inv_rate as u8,
				n_queries: CAT1_QUERIES[log_inv_rate],
				grinding_bits: 0,
				digest_bits: 256,
				field: FieldId::GhashSq256,
				tree_proofs: MAX_TREE_PROOFS,
				cell_bits: 256,
				salt_bits: CAT1_SALT_BITS,
				proximity_m: 0,
				merkle_hash: MerkleHash::of_build(),
				stream: Stream::of_build(),
				layer_cap: CAT1_LAYER_CAPS[log_inv_rate],
			},
			Level::Cat1Johnson => {
				// Candidate rows (second referee report, `johnson-row-referee-2.md` section 0:
				// pass with conditions C-1 to C-7), at the counts of calculator revision 9: 111
				// queries at rate 1/8, 82 at rate 1/16,
				// both at `m = 10`.
				assert!(matches!(log_inv_rate, 3 | 4), "the candidate Johnson rows exist at rates 1/8 and 1/16");
				Row {
					level,
					n_queries: if log_inv_rate == 3 { JOHNSON_QUERIES_RATE_8 } else { JOHNSON_QUERIES_RATE_16 },
					round_centibits: JOHNSON_ROUND_CENTIBITS[log_inv_rate - 3],
					proximity_m: JOHNSON_M,
					..Self::new(Level::Cat1, log_inv_rate)
				}
			}
		}
	}

	/// Bits one query contributes: `-log2((1 + rho) / 2)` in unique decoding,
	/// `-log2((1 + 1/(2m)) sqrt(rho))` in the list-decoding regime at parameter `m`.
	pub fn bits_per_query(&self) -> f64 {
		let rho = 0.5f64.powi(self.log_inv_rate as i32);
		if self.proximity_m == 0 {
			-((1.0 + rho) / 2.0).log2()
		} else {
			-((1.0 + 1.0 / (2.0 * self.proximity_m as f64)) * rho.sqrt()).log2()
		}
	}

	/// The list size of the row's regime: 1 in unique decoding, `(m + 1/2) / sqrt(rho)` otherwise.
	/// The latter is conservative (29.70 at rate 1/8, 42 at 1/16): DKT26 (38) gives 19 and 31,
	/// the figures the calculator's revision 9 rows print (finding R8-14).
	pub fn list_size(&self) -> f64 {
		if self.proximity_m == 0 {
			1.0
		} else {
			(self.proximity_m as f64 + 0.5) / 0.5f64.powi(self.log_inv_rate as i32).sqrt()
		}
	}

	/// The category 1 row in the mixed form T: 128-bit cells, 256-bit challenges. The query
	/// count, the target and the tree bound are the all-256-bit row's (the mixed form changes no
	/// count: `binius-extension-challenges.md` section 4.3).
	pub fn cat1_mixed(log_inv_rate: usize) -> Self {
		Row { cell_bits: 128, ..Self::new(Level::Cat1, log_inv_rate) }
	}

	/// This row with another salt length (256, 384 or 512 bits).
	pub fn with_salt_bits(self, salt_bits: u16) -> Self {
		Row { salt_bits, ..self }
	}

	/// This row with another cap layer (0: the pin's rule alone).
	pub fn with_layer_cap(self, layer_cap: u8) -> Self {
		Row { layer_cap, ..self }
	}

	/// The cap as the vendored setters take it.
	pub fn layer_cap_or_max(&self) -> usize {
		if self.layer_cap == 0 { usize::MAX } else { self.layer_cap as usize }
	}

	/// The level this build proves at: category 1 with the `cat1` feature, the pin's otherwise.
	/// With `johnson` on top of `cat1`: the candidate Johnson row (rate 1/8 only).
	pub const fn build_level() -> Level {
		if cfg!(all(feature = "cat1", feature = "johnson")) {
			Level::Cat1Johnson
		} else if cfg!(feature = "cat1") {
			Level::Cat1
		} else {
			Level::Pin96
		}
	}

	/// The two lowest `log_inv_rate` the build has rows at: `(1, 2)` (rates 1/2 and 1/4), and in
	/// the `johnson` build, whose candidate rows exist at rates 1/8 and 1/16 only, `(3, 4)`.
	/// Tests that prove "at some rate" and "at another rate" take these, so that every suite
	/// runs in every build (lead decision of 2026-11-20 on `docs/parameters.md` 16.11 item 3).
	/// Nothing a test asserts depends on which rate it is.
	pub const fn build_rates() -> (usize, usize) {
		if matches!(Self::build_level(), Level::Cat1Johnson) { (3, 4) } else { (1, 2) }
	}

	/// The build's row at a rate.
	/// (`cat1`: all-256-bit cells; `cat1t`: the mixed form T.)
	pub fn of_build(log_inv_rate: usize) -> Self {
		let row = Self::new(Self::build_level(), log_inv_rate);
		Row { cell_bits: (binius_field::arch::CELL_WORDS * 64) as u16, ..row }
	}

	/// Fixed-length encoding, part of the statement identifier.
	pub fn bytes(&self) -> Vec<u8> {
		let mut m = Vec::new();
		// `row/v5` (2026-11-19): every row names its Merkle hash, the transcript's stream
		// function, the framing version (v4) and its cap layer (v5). No identifier of an earlier
		// version verifies.
		m.extend_from_slice(b"row/v5");
		m.push(self.merkle_hash as u8);
		m.push(self.stream as u8);
		m.push(FRAMING_VERSION);
		m.push(self.level as u8);
		m.extend_from_slice(&self.round_centibits.to_le_bytes());
		m.push(self.log_inv_rate);
		m.extend_from_slice(&self.n_queries.to_le_bytes());
		m.push(self.grinding_bits);
		m.extend_from_slice(&self.digest_bits.to_le_bytes());
		m.push(self.field as u8);
		m.extend_from_slice(&self.field.bits().to_le_bytes());
		m.extend_from_slice(&(self.field.name().len() as u32).to_le_bytes());
		m.extend_from_slice(self.field.name().as_bytes());
		m.extend_from_slice(&self.tree_proofs.to_le_bytes());
		m.extend_from_slice(&self.cell_bits.to_le_bytes());
		m.extend_from_slice(&self.salt_bits.to_le_bytes());
		m.extend_from_slice(&self.proximity_m.to_le_bytes());
		m.push(self.layer_cap);
		m
	}

	/// A row can be proven or verified only by a build over its field, with SHA-256 digests and
	/// without grinding (the only kinds the code has).
	pub fn check_build(&self) -> Result<(), String> {
		if self.field != FieldId::of_build() {
			return Err(format!("row field {} is not this build's ({})", self.field.name(), FieldId::of_build().name()));
		}
		if self.cell_bits as usize != binius_field::arch::CELL_WORDS * 64 {
			return Err(format!(
				"row cells of {} bits are not this build's ({})",
				self.cell_bits,
				binius_field::arch::CELL_WORDS * 64
			));
		}
		if !binius_iop::merkle_tree::LEAF_SALT_BITS_ALLOWED.contains(&(self.salt_bits as usize)) {
			return Err("the salt of a hiding leaf is 256, 384 or 512 bits".into());
		}
		if self.stream != Stream::of_build() {
			return Err(format!("row stream {:?} is not this build's ({:?})", self.stream, Stream::of_build()));
		}
		if self.merkle_hash != MerkleHash::of_build() {
			return Err(format!("row Merkle hash {:?} is not this build's ({:?})", self.merkle_hash, MerkleHash::of_build()));
		}
		if self.digest_bits != 256 || self.grinding_bits != 0 {
			return Err("this build has 256-bit digests and no grinding".into());
		}
		// The query count must be the one the formula gives for the row's target: a row cannot
		// name a level and carry fewer queries.
		if (self.proximity_m != 0) != (self.level == Level::Cat1Johnson) {
			return Err("only the Johnson level names a proximity parameter".into());
		}
		if (self.n_queries as f64) * self.bits_per_query() < self.round_centibits as f64 / 100.0 {
			return Err("the row's queries do not reach its round target".into());
		}
		Ok(())
	}

	/// The transparent verifier of a constraint system under this row.
	pub fn verifier(&self, cs: ConstraintSystem) -> Verifier<StdHashSuite> {
		self.check_build().expect("row");
		Verifier::setup_with_queries(cs, self.log_inv_rate as usize, self.n_queries as usize)
			.expect("setup")
			.with_layer_cap(self.layer_cap_or_max())
	}

	/// [`Self::verifier`] without the wiring matrix (VENDOR.md change 14).
	pub fn verifier_deferring_wiring(&self, cs: ConstraintSystem) -> Verifier<StdHashSuite> {
		self.check_build().expect("row");
		Verifier::setup_deferring_wiring_with_queries(cs, self.log_inv_rate as usize, self.n_queries as usize)
			.expect("setup")
			.with_layer_cap(self.layer_cap_or_max())
	}

	/// The zero-knowledge verifier under this row; the pad has `n_queries` coordinates a masked
	/// round. `derive_public`: the wrapper layout (VENDOR.md change 8).
	pub fn zk_verifier(&self, cs: ConstraintSystem, derive_public: bool) -> ZKVerifier<StdHashSuite> {
		self.check_build().expect("row");
		ZKVerifier::setup_with_queries_and_salt(
			cs,
			self.log_inv_rate as usize,
			derive_public,
			self.n_queries as usize,
			self.salt_bits as usize,
		)
		.expect("setup")
		.with_layer_cap(self.layer_cap_or_max())
	}
}

#[cfg(test)]
mod tests {
	use super::*;

	/// The cap layer is carried by the row; at category 1 it is 5 at every rate (section 15.3;
	/// it was `[5, 6, 7, 7]` by rate before query groups, section 12.5).
	#[test]
	fn the_cap_layer_is_a_field_of_the_row_by_rate() {
		let caps: Vec<u8> = (1..=4).map(|rate| Row::new(Level::Cat1, rate).layer_cap).collect();
		assert_eq!(caps, [5, 5, 5, 5]);
		// Two rows that differ in the cap alone have different identifiers.
		let row = Row::new(Level::Cat1, 2);
		assert_ne!(row.bytes(), row.with_layer_cap(7).bytes());
	}

	#[test]
	fn pin_rows_are_the_formula_at_96_bits() {
		for rate in 1..=4 {
			let row = Row::new(Level::Pin96, rate);
			assert_eq!(row.n_queries as usize, binius_iop::fri::calculate_n_test_queries(96, rate));
		}
	}

	#[test]
	fn cat1_rows_are_minimal_for_their_target() {
		for rate in 1..=4 {
			let row = Row::new(Level::Cat1, rate);
			let per_query = -((1.0 + 0.5f64.powi(rate as i32)) / 2.0).log2();
			let need = row.round_centibits as f64 / 100.0;
			assert!(row.n_queries as f64 * per_query >= need);
			// The smallest count: one query fewer misses the row's need (which is the need at
			// the row's own `k_q`, an upper bound of the need at a lower count).
			assert!((row.n_queries - 1) as f64 * per_query < need);
			// The need is the formula at the row's `k_q`, rounded up to a hundredth.
			let formula = 129.0 + (MAX_TREE_PROOFS as f64).log2() + (1.0 + CAT1_KQ[rate] as f64).log2();
			assert_eq!(row.round_centibits, (formula * 100.0).ceil() as u16);
		}
		assert_eq!((1..=4).map(|rate| Row::new(Level::Cat1, rate).n_queries).collect::<Vec<_>>(), [385, 235, 192, 174]);
	}

	#[test]
	fn rows_differ_in_bytes_field_by_field() {
		let base = Row::new(Level::Cat1, 3);
		let mut seen = vec![base.bytes()];
		for other in [
			Row { level: Level::Pin96, ..base },
			Row { round_centibits: base.round_centibits + 1, ..base },
			Row { log_inv_rate: 2, ..base },
			Row { n_queries: base.n_queries + 1, ..base },
			Row { grinding_bits: 1, ..base },
			Row { digest_bits: 264, ..base },
			Row { field: FieldId::Ghash128, ..base },
			Row { tree_proofs: base.tree_proofs + 1, ..base },
			Row { cell_bits: 128, ..base },
			Row { salt_bits: 256, ..base },
			Row { salt_bits: 384, ..base },
			Row { salt_bits: 576, ..base },
			Row { salt_bits: 512, ..base },
			Row { layer_cap: 0, ..base },
			Row { layer_cap: 8, ..base },
			Row { proximity_m: 10, ..base },
			Row::new(Level::Cat1Johnson, 3),
		] {
			let b = other.bytes();
			assert!(!seen.contains(&b));
			seen.push(b);
		}
	}

	#[test]
	fn a_row_of_another_field_is_refused() {
		let other = if FieldId::of_build() == FieldId::Ghash128 { Level::Cat1 } else { Level::Pin96 };
		assert!(Row::new(other, 3).check_build().is_err());
		assert!(Row::of_build(3).check_build().is_ok());
		let short = Row { n_queries: Row::of_build(3).n_queries - 1, ..Row::of_build(3) };
		assert!(short.check_build().is_err());
	}

	#[test]
	fn a_row_of_other_cells_or_another_salt_is_refused() {
		let row = Row::of_build(3);
		let other_cells = if row.cell_bits == 128 { 256 } else { 128 };
		assert!(Row { cell_bits: other_cells, ..row }.check_build().is_err());
		for bits in [256, 384, 512, 576, 768] {
			assert!(row.with_salt_bits(bits).check_build().is_ok());
		}
		for bits in [0, 128, 255, 320, 1024] {
			assert!(row.with_salt_bits(bits).check_build().is_err());
		}
		assert_eq!(Row::cat1_mixed(3).n_queries, Row::new(Level::Cat1, 3).n_queries);
		assert_ne!(Row::cat1_mixed(3).bytes(), Row::new(Level::Cat1, 3).bytes());
	}

	/// The candidate Johnson rows: the regime of `binius-johnson-row.md` section 7.2 at the counts
	/// of calculator revision 9 (111 and 82). The list size asserted is the conservative
	/// `(m + 1/2) / sqrt(rho)`; DKT26 (38) gives 19 and 31 (finding R8-14).
	#[test]
	fn the_johnson_rows_are_111_and_82_queries_at_m_10() {
		let row = Row::new(Level::Cat1Johnson, 3);
		assert_eq!((row.n_queries, row.proximity_m), (111, 10));
		assert!((row.bits_per_query() - 1.4296).abs() < 1e-4);
		assert!((row.list_size() - 29.70).abs() < 1e-2);
		let need = row.round_centibits as f64 / 100.0;
		assert!(111.0 * row.bits_per_query() >= need);
		assert!(110.0 * row.bits_per_query() < need);
		let wide = Row::new(Level::Cat1Johnson, 4);
		assert_eq!((wide.n_queries, wide.proximity_m), (82, 10));
		assert!((wide.list_size() - 42.0).abs() < 1e-9);
		let wide_need = wide.round_centibits as f64 / 100.0;
		assert!(82.0 * wide.bits_per_query() >= wide_need);
		assert!(81.0 * wide.bits_per_query() < wide_need);
		for (index, r) in [row, wide].iter().enumerate() {
			let formula = 129.0 + (MAX_TREE_PROOFS as f64).log2() + (1.0 + JOHNSON_KQ[index] as f64).log2();
			assert_eq!(r.round_centibits, (formula * 100.0).ceil() as u16);
		}
		// The count does not reach the target as a unique-decoding row, and a unique-decoding
		// level cannot carry a proximity parameter.
		assert!(Row { proximity_m: 0, level: Level::Cat1, ..row }.bits_per_query() * 111.0 < need);
		let mislabelled = Row { level: Level::Cat1, cell_bits: Row::of_build(3).cell_bits, field: FieldId::of_build(), ..row };
		assert!(mislabelled.check_build().is_err());
	}
}
