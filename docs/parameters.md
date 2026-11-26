# System B on Binius64: parameters as built, and the tasks to the adopted set

**M** measured here, **C** counted by building the circuit, **S** read in the vendored source
(paths under `vendor/binius64/crates/`), **E** estimated with the method of
`yugen-proofs/docs/soundness-method.md` section 8.5b. Since the fifth agent (section 2a) the
category 1 row is built for the native prover and verifier and the wallet leaf is measured at
it; sections 3 to 5 are still measured at the pin's row (96-bit query level, GF(2^128)), which
remains the default build.

## 1. What is built

The table is the pin's row (`params::Level::Pin96`, the default build). The category 1 row
(`Level::Cat1`, cargo feature `cat1`: 184 queries at rate 1/8, GF(2^256), no grinding, 256-bit
digests, a tree of at most 20,000 proofs) is section 2a. Neither is a constant of the code any
more: `src/params.rs`.

| Parameter | Value at the pin | Where (S) |
|---|---|---|
| Query soundness target | 96 bits, a constant; covers the query phase only | `verifier/src/verify.rs:37` (`SECURITY_BITS`); used at `verify.rs:351`, `verifier/src/zk_config.rs:111` |
| Queries | `ceil(96 / -log2((1 + rho) / 2))`: 232, 142, 116 at rate 1/2, 1/4, 1/8 (M) | `iop/src/fri/common.rs:456-460`; unique decoding |
| Grinding | none on the leaf path (S: no call of `verify_grind` in `iop/src/basefold`, `verifier/` or `spartan-verifier/`; only the trait and its implementations, `iop/src/merkle_channel.rs:181-192`) | to be fixed at 0 explicitly, task A-1 |
| Challenge field | GF(2^128), the GHASH field, a type alias | `verifier/src/config.rs:12`, `spartan-verifier/src/config.rs:10` |
| First zerocheck coordinates | fixed constants of GF(2^8), not transcript challenges | `verify.rs:465-476` |
| Hash | SHA-256 for Merkle trees and the transcript (`StdHashSuite`); digest 256 bits | `hash/` |
| Zero-knowledge blinding | pad of `q` = number of queries per masked round | `spartan-frontend` `BlindingInfo::for_fri_queries`, `verifier/src/zk_config.rs:112` |
| Rate | a setup argument (`log_inv_rate`) | |
| Statement identifier | bound first in the transcript by this repository | `src/prove.rs`, `docs/transcript-binding.md` |
| Wiring address | 128 bits (local change 1) | `VENDOR.md` |

Leaf sizes and times at these parameters: `docs/statement-layout.md` section 7.

## 2. (a) Category 1 from proven bounds, a tree of 2^14 proofs, no grinding

**Target (E).** Specification 0.3 tree limits: sub-bundles of at most 16 leaves, three merge
levels of arity at most 16, at most 2^14 leaves. The largest tree has
`N = 16,384 + 1,024 + 64 + 4 + 1 = 17,477` proofs, `log2 N = 14.1`. With the union bound of the
method (one collision term for the tree, `(t + k) 2^-e` per proof) and `k` the number of rounds
of one proof (not yet counted for Binius64; 512 is used as the upper figure, as for the other
systems):

- classical: every round of every proof needs `e >= 129 + log2 N + log2(1 + k) = 152.1` bits;
- QROM (CMS19): `e >= 129 + log2 6 + log2 N = 145.7`; the classical condition binds;
- digest: 256 bits meets the attack rule; the proven classical hash term is 126.6 bits at 256
  (the same finding S-2 as for system A), 264 bits would be needed for the proven rule.

**Queries without grinding (E).** `ceil(152.1 / -log2((1 + rho) / 2))`: 367 at rate 1/2, 225 at
1/4, 184 at 1/8, 167 at 1/16, against 232, 142, 116 built: a factor 1.58. The zero-knowledge pad
grows with it.

**Is a larger challenge field needed? Yes (E).** Every algebraic round has error at least
`d / |F|` (`d` the round polynomial's degree, 2 or 3 in the sumchecks, 64 to 128 in the
univariate-skip round) and the BaseFold fold rounds under unique decoding have about `n / |F|`
(`n` the codeword length: 2^18 to 2^20 for the leaf opening, 2^22 to 2^24 for a layer). In
GF(2^128) the best round has 126 bits and a fold round of a layer 104 to 106, against 152.1
needed. Raising queries does nothing for these rounds, and grinding is excluded. The field must
have at least `152.1 + 24 = 176` bits. The GHASH field has no subfield structure that gives 192
bits; its quadratic extension, 256 bits, is the smallest that fits and matches the 256-bit field
the design basis already assumes for both systems. Running each algebraic round twice with
independent challenges on one commitment would keep GF(2^128) but needs a soundness proof of
its own for every reduction (zerocheck with univariate skip, shift reduction, ring switch,
BaseFold, the masked check); the method does not cover it and it is not proposed.

**The fixed zerocheck coordinates.** Up to three coordinates of the zerocheck point are fixed
elements of GF(2^8) that are linearly independent over GF(2); this is sound only while the
constraint values on the hypercube are in GF(2). It contributes no error term if that holds for
every use, including the multi-instance (M4) and wrapper uses. To be confirmed in A-3.

| # | Task | Files | Done when |
|---|---|---|---|
| A-1 | Parameter set as data: query target, grinding (0), rate, digest length, challenge-field identifier, tree shape; `SECURITY_BITS` and the two `B128` aliases stop being constants; the set's digest goes into the statement identifier in place of the single `security_bits` field | `verifier/src/verify.rs`, `verifier/src/zk_config.rs`, `verifier/src/config.rs`, `spartan-verifier/src/config.rs`, `iop/src/fri/common.rs`; `src/prove.rs` | the built set reproduces today's proofs byte for byte in size; a proof under one set is refused under another (test) |
| A-2 | Round-by-round error table of Binius64 for the calculator: every round of the AND check with univariate skip, the shift reduction, public-input check, ring switch, BaseFold (unique decoding, Diamond–Posen ePrint 2024/504 §5.2), and of the wrapper (IronSpartan checks, masked check, batched zero-knowledge BaseFold); `k` counted from the code for the leaf and for a layer | `yugen-proofs/soundness` (new model `binius64.py`), Blueprint sections 3 to 7 | the calculator prints `e` per round and the composed tree figure for the built set and for the adopted set; the 152.1 above is replaced by the figure with the real `k` |
| A-3 | Soundness of the fixed GF(2^8) zerocheck coordinates for every caller, written out; if any caller's values leave GF(2), that caller draws its coordinates from the transcript | `verifier/src/verify.rs:465-476`, `verifier/src/protocols/bitand.rs`, `m4-verifier` | a lemma with its hypothesis checked per call site, or the changed call site with its test |
| A-4 | The 256-bit challenge field: the quadratic extension of GHASH as a `BinaryField`, with packed arithmetic (PMULL on aarch64, CLMUL, simd128, portable); challenges, sumcheck messages, fold coefficients and wrapper witness in the extension; the trace stays packed in GF(2^128) words as now | `field/`, `math/`, `verifier/`, `prover/`, `iop/`, `iop-prover/`, `spartan-*` | the vendored tests pass over the extension; leaf prove time, proof size and memory measured at the adopted set replace section 7 of `statement-layout.md` |
| A-5 | Query count 184 (rate 1/8) or 225 (rate 1/4) through A-1, with the pad size following; leaf rate chosen from the measured size, time and recursion rows | parameter set file | measured table for the leaf at the adopted set |
| A-6 | Recursion gadgets for the extension: in-circuit field multiplication of the quadratic extension (three or four BMUL rows per product in place of one) | `recursion/src/symbolic`, `recursion/src/challenger.rs` | row count of the leaf-verifying circuit at the adopted set (E today: 1.58 times the hashing rows and 3 to 4 times the BMUL rows of the 2.25 M measured, about 4.3 to 4.7 M) |
| A-7 | Digest: decide 256 bits with the attack rule (as system A) or a 264-bit-or-longer digest for the proven rule (SHA-512 truncated: new suite and recursion gadgets) | `hash/`, `recursion/src/merkle` | the lead architect's decision recorded; if longer, the suite and its tests |

## 2a. Category 1 as built (fifth agent, 2026-11-19): rows as data, the 256-bit field, the leaf

Supersedes the "not started" state of A-1 to A-5 and gives A-2's count. A-6 (recursion over the
256-bit field) is started, not done: section 2a.7. Results: `bench/results/cat1-20261119.txt`,
`cat1-node-20261119.txt`, `tests-20261119-f.txt`, `-g.txt`. Certification:
`soundness/cat1_row.py`.

### 2a.1 What changed (A-1, A-4)

**Parameter rows are data** (`src/params.rs`). A `Row` is level, round target, rate, query
count, grinding (0), digest length, challenge field and tree bound. Verifier and prover objects
are set up from a row (`Row::verifier`, `verifier_deferring_wiring`, `zk_verifier`; VENDOR.md
change 17 makes the query count an argument of the vendored constructors). Nothing in this
repository reads `SECURITY_BITS`. The pin's row (`Level::Pin96`: 232, 142, 116, 106 queries at
rates 1/2 to 1/16) reproduces the earlier proofs in size: 283,216 bytes for the wallet leaf at
rate 1/8, 144,240 transparent (M, the default build).

**The row is in the statement identifier** (`prove::StatementId`, label
`YugenProofB2/statement-id/v2`; layout in `docs/transcript-binding.md` section 2). The single
`security_bits` field and the rate byte are replaced by `Row::bytes()`. A node circuit holds
the digest of its child's identifier as a constant, so a child proof of another row does not
satisfy it. Tests (`tests/transcript_binding.rs`, run in both builds): changing any one of the
eight row fields in the identifier makes a proof fail; a verifier of a row with other queries
refuses the proof, and still refuses it when handed that proof's identifier (the query count
shapes the transcript); `Row::check_build` refuses a row of another field and a row whose
queries do not reach its own target (`src/params.rs`, 4 tests).

**The challenge field is a type of the build** (VENDOR.md change 16; cargo feature `cat1` here,
`binius-field/challenge256` in the vendored tree). Decision on the extension: the pin already
ships `GhashSq256b` = GHASH[Y] / (Y^2 + X·Y + X) with packed arithmetic (three GHASH products a
product by Karatsuba, deferred reduction, PMULL on aarch64) and no protocol crate uses it; it is
adopted as is. **The whole protocol moves to it, not the challenges alone**: the trace is packed
four 64-bit words to an element, and commitments, FRI codewords, sumcheck messages, fold
coefficients, the ring switch and the wrapper's witness are all in the 256-bit field. This
departs from task A-4's wording ("the trace stays packed in GF(2^128) words"): a trace packed in
GF(2^128) with challenges in GF(2^256) needs a ring switch over a three-field tower, which the
pin does not have and whose soundness the method does not cover; the uniform move is the pin's
own protocol over a larger field and needs no new argument. Its cost is the ring-switch message
(section 2a.5). A change of level within one field (queries, rate, tree bound) is a change of
the table in `src/params.rs` only; a change of field is a build of the same source with the
other feature.

**Field tests.** `tests/field256.rs` (8 tests, run in both builds): a reference written from
the definition (shift-and-add GHASH product, schoolbook extension product with four GHASH
products, inverse by the exponent 2^256 - 2) against the library on 464 fixed and random
elements: product, square, power, inverse; the defining relation; the Frobenius of order 128
fixes exactly the subfield; the GHASH and GF(2^8) embeddings are ring homomorphisms; the byte
encoding is the two coordinates, little-endian. Upstream's 41 property tests of the field pass.

**Runs.** With the 256-bit field: the vendored `prove_verify.rs` (17 tests: transparent and
zero-knowledge proofs, BinMul, signature entry, serialized prover) passes; this repository's
`wallet_prove`, `transcript_binding`, `stamp`, `batch`, `field256` and library tests pass.
`src/wiring.rs`, `src/stamp.rs` and `src/batch.rs` compile and pass unchanged, as section 3.6.6
predicted. `zk_statistics` passes (3.5 GB); `zk_pad_rank` passes at rate 1/8 (above 6 GB: heavy slot) and
was **not run at rate 1/2**: its rank computation passed 12 GB with the 368-query pad and was
stopped. The vendored `prove_verify.rs` at 256 bits has a peak footprint of 10.7 GB on one
test thread (heavy slot; `test_prove_verify_public_wider_than_hidden` alone passes 6 GB).
Not ported: the test modules of the vendored verifier crates that build elements from `u128`
(they do not compile with the feature; the library code does), and the recursion crate
(section 2a.7). Raw: `bench/results/tests-20261119-h.txt`.

### 2a.2 The category 1 row and its certification (A-2, A-5)

> **Note of 2026-11-20 (calculator revision 9, counting convention "every t";
> `yugen-proofs/docs/decision-qrom-counting.md`): the row of this section is superseded.** The
> need of a round is `129 + log2(20,000) + log2(1 + k_q)` at the row's own `k_q` (Sharp and
> Grubbs, ePrint 2026/2615, Theorem 6.6 (2), as that record reads it), not one figure of
> 152.52: 159.47, 158.83, 158.60, 158.50 bits at rates 1/2 to 1/16, and the rows are **385,
> 235, 192, 174** queries (`params::CAT1_QUERIES`, `CAT1_KQ`, `CAT1_ROUND_CENTIBITS`; checked
> against the calculator by `soundness/rev9_rows.py`). The text and table below are the record
> of the convention before it; section 16.1 has the rows as built.

`k_i` is the number of verifier challenges of proof `i`; the union bound over a tree is
`sum over i of (1 + k_i) * 2^-e`, so every round needs
`e >= 129 + log2(sum over the tree of (1 + k_i))`. The row fixes a budget for that sum:
**20,000 proofs (the tree bound of specification 0.3.2) at 600 challenges a proof on average,
`2^23.52`**, hence `e >= 152.52` bits (classical; the QROM condition, 145.9, does not bind).

| Rate | Bits a query | Queries (row) | Query round reaches |
|---|---|---|---|
| 1/2 | 0.4150 | 368 | 152.73 |
| 1/4 | 0.6781 | 225 | 152.57 |
| **1/8** | 0.8301 | **184** | 152.73 |
| 1/16 | 0.9125 | 168 | 153.31 |

Against the calculator's printed rows (17,477 proofs, `k` = listed rounds + 512: 152.18 bits;
367, 225, 184, 167): rates 1/2 and 1/16 gain one query from the larger tree bound. The budget
against the count from the code (section 2a.4): a leaf has 182 challenges, a node under 700
with its batching transcript; the largest tree (2^14 leaves and 3,616 nodes) sums to at most
5.53 M = `2^22.40`, a margin of 1.1 bits under the budget.

`soundness/cat1_row.py` runs the calculator's own target (`tree_target(CAT1, proofs=20,000)`)
and its Binius64 round model on these figures and reads `src/params.rs`: it prints 152.519
bits, confirms each row count is the smallest that reaches the target, that every algebraic
round of the measured leaf and of a node of 2^31 elements reaches it in GF(2^256) (weakest:
the first fold round, 234 and 222 bits; field needed 175 and 187 bits) and that GF(2^128)
fails (106 and 94 bits): **CERTIFIED** (run 2026-11-19). The calculator's own table is
unchanged (read-only here); what it should change is in section 2a.4.

### 2a.3 The fixed zerocheck coordinates (A-3)

**Lemma.** Let `f : {0,1}^n -> GF(2)`, `n >= 3`, and let `beta_1, beta_2, beta_3` in GF(2^8)
be such that the eight products `eq(beta, b)`, `b` in `{0,1}^3`, are linearly independent
over GF(2). For `r'` uniform in `F^(n-3)`, `F` any field containing GF(2^8): if `f` is not
identically zero then `sum over x of eq((beta, r'), x) f(x) = 0` with probability at most
`(n - 3) / |F|`.

*Proof.* The sum is `h~(r')` for `h(x') = sum over b of eq(beta, b) f(b, x')`, a value of
GF(2^8). By independence `h(x') = 0` only if `f(b, x') = 0` for all `b`. So `h` is not
identically zero, `h~` is a nonzero multilinear polynomial in `n - 3` variables, and
Schwartz-Zippel gives the bound. With `n < 3` there is no random coordinate and the claim is
exact. ∎

The constants are `X, X^2, X^4` of the AES field (`verifier/src/config.rs:31`): the eight
subset products are `1, X, ..., X^7`, a basis, and the `eq` products are an invertible GF(2)
combination of them. Embedding GF(2^8) in GHASH and in `GhashSq256b` preserves independence
(`From<Rijndael8b>`, tested as a ring homomorphism in `tests/field256.rs`).

**Hypothesis per call site (S).** The constants are read in one verifier function,
`verify_bitand_reduction` (`verifier/src/verify.rs`), and its prover counterpart
(`prover/src/protocols/bitand/`). There the round polynomial sent by the prover is forced to
zero on the 64-point skip domain, and what the lemma is applied to is the true value at a
domain point `d_i`: `sum over x of eq(r, x) (a_i(x) b_i(x) + c_i(x))` with `a_i, b_i, c_i` bit
`i` of the operand words of row `x`. These are bits for every committed trace, honest or not:
an operand is an XOR of shifted trace words and the trace is a vector of bits (any 256-bit
element is 256 bits). So the hypothesis holds unconditionally; off the domain the polynomial's
values are in GF(2^8), and the lemma is not used there (the univariate round's own
`127 / |F|` covers it). The BinMul and IntMul reductions and the wrapper's multiplication
check draw every coordinate from the transcript (`binmul.rs:78`, `spartan-verifier/src/lib.rs:377`);
the operand claims they pass into the BitAnd sumcheck are separate summands with their own
points. `m4-verifier` does not read the constants and is not used. **A-3 is closed: no error
term beyond `(n - 3) / |F|`, no caller to change.**

### 2a.4 Round structure of one proof, from the code (task A-2; for the calculator)

Counted by `binius_transcript::sample_census` (VENDOR.md change 18: every field element and
index string a `VerifierTranscript` samples, by part) on real proofs, and read in the source.
Symbols: `a, m, b, z` = log2 of the padded AND, IMUL, BMUL, ZERO row counts; `n* = max(a, m, b)`;
`w` = log2 hidden-segment words; `p` = log2 public-segment elements; `kappa` = log2 of the
field's bits (7 or 8); `v` = variables of the opening (largest round oracle); `o` =
`ceil(log2(round commitments))`; `c` = log2 of the wrapper's multiplication constraints.

| Part (source) | Challenges | Error of each, in units of `1 / |F|` |
|---|---|---|
| BinMul reduction (`protocols/binmul.rs`), if BMUL rows exist | `b` zerocheck coordinates; `b` sumcheck rounds | 1; 3 (degree 2 times the eq factor) |
| IntMul reduction, if IMUL rows exist | not counted: no circuit of this repository has IMUL rows | |
| BitAnd reduction (`verify.rs` `verify_bitand_reduction`, `protocols/rerand.rs`) | `a - 3` zerocheck coordinates (three are fixed, 2a.3); the univariate-skip point `z`; one batch coefficient; `n*` sumcheck rounds | 1; 127 (64 coefficients sent, degree under 128); number of batched sums minus 1 (at most 10); 3 (`SUMCHECK_DEGREE`) |
| Zero reduction (`reduction.rs:256`) | `max(0, z - n*)` extension coordinates | 1 |
| Shift reduction (`protocols/shift/verify.rs`) | 4 operand-batch coordinates (`ceil(log2 13)`); `36 + w + 1` sumcheck rounds (`SHIFT_LOG_VARS` = 36) | 1; 2 |
| Public input (`reduction.rs` `verify_public_eval`) | `kappa` ring-switch coordinates; `p` sumcheck rounds | 1; 2 |
| Ring switch of the trace claim (`ring_switch.rs:74`) | `kappa` | 1 |
| Wrapper, zero-knowledge leaf only (`spartan-verifier/src/lib.rs`) | `c` zerocheck coordinates; the blend challenge of the masked check; `c` sumcheck rounds; `lambda` | 1; 1; 3; 2 |
| Opening (`iop/src/basefold/channel.rs`, `opening.rs`) | `mu` batching the relations; `gamma` if a round is masked; `o + v` sumcheck-and-fold rounds | relations minus 1 (0 transparent, 3 for the leaf); `n + 1`; `n_j + 2` (`n_j` the codeword length at that round) |
| Query phase (`iop/src/fri/verify.rs:194`) | one round: `q` indices of `index_bits` bits each, uniform (no modular reduction) | `((1 + rho) / 2)^q` absolute |

Measured (M), all at rate 1/8; "elements" is `k` without the query round:

| Proof | BitAnd | Shift | Public | Ring switch | Wrapper | Opening | Elements | `k` |
|---|---|---|---|---|---|---|---|---|
| Wallet leaf, transparent, pin field (`a` = 17, `w` = 17, `p` = 9, `v` = 16) | 33 | 58 | 16 | 7 | | 1 + 16 | 131 | 132 |
| Wallet leaf, zero knowledge, pin field (`c` = 19, `v` = 17, `o` = 1) | 33 | 58 | 16 | 7 | 40 | 2 + 18 | 174 | 175 |
| Wallet leaf, transparent, 256-bit field (`p` = 8, `v` = 15) | 33 | 58 | 16 | 8 | | 1 + 15 | 131 | 132 |
| **Wallet leaf, zero knowledge, 256-bit field** (`c` = 21, `v` = 19, `o` = 1) | 33 | 58 | 16 | 8 | 44 | 2 + 20 | **181** | **182** |
| Leaf-verifier slot circuit as one transparent proof, 256-bit field (`a` = 23, `b` = 20, `w` = 23, `p` = 10, `v` = 21); BinMul 40 | 45 | 64 | 18 | 8 | | 1 + 21 | 197 | 198 |

So `k = (2 n* - 1) + 2 b + max(0, z - n*) + (41 + w) + (kappa + p) + kappa + (1 + [zk] + o + v) + [zk](2 c + 2) + 1`.
A node of 2^30 AND rows (beyond any node here: `n*` = 30, `b` = 29, `w` = 30, `p` = 12,
`v` = 28) has `k` = 59 + 58 + 71 + 20 + 8 + 29 + 1 = 246.

**The batching transcript of a node (C-3).** A node circuit runs one more Fiat-Shamir
transcript in circuit (`src/batch.rs`, `src/node.rs`): per shape, `alpha` (error
`(K - 1) / |F|` for `K` claims), `n` sumcheck rounds (2 each) and, for a wrapper shape, `mu`
(2). Its challenges are functions of the node's witness, so they count in the node's `k`.
Level 0 has four shapes with 161 sumcheck rounds at the pin's field (M, section 3.6.2): 168
challenges; each level above adds one wiring shape of at most 78 variables: at most 79. A
level-3 node: at most 168 + 3 x 79 = 405, plus about 12 for the larger wrapper shapes at 256
bits. **Every node: `k <= 246 + 417 = 663 < 700`.**

**For the calculator (corrections to `binius64.py`; the file is not edited from here).**

1. `OTHER_ROUNDS = 512` overstates a leaf (listed rounds 38 + 512 against 182 counted) and
   understates nothing; with the batching transcript a node can reach 663, which
   `len(rounds) + 512` (about 540) does not cover. Use the formula above per proof and add
   the batching rounds per level, or the row's budget (600 on average, 20,000 proofs).
2. Rounds to list that are missing: `opening.mu` (relations - 1), the `o` rounds over the
   commitment index (each a fold-type round, `n + 2`), the wrapper's `2 c + 1` further rounds,
   the batching transcript (`alpha`: `K - 1`; `n` rounds of 2; `mu`: 2). None is near the
   fold rounds' `n_j / |F|`; they change `k` only.
3. `inner.skip` is 127, not 128, and unconditional (2a.3).
4. Tree: 20,000 proofs (`MAX_TREE_PROOFS`), not 17,477: + 0.19 bits.
5. The leaf at 256 bits in the pin's layout is 633,280 bytes measured against 562 KiB
   modelled: the wrapper is four times the model's (section 2a.5), round oracle 1 is 2^19
   elements of 32 bytes, not 2^17.

**Where the code's accounting differs from proven bounds.**

- The pin has one soundness parameter, `SECURITY_BITS` = 96, applied to the query phase alone
  (`calculate_n_test_queries`); no algebraic round, no union over rounds or proofs and no
  field-size condition is computed anywhere. At the pin's field the fold rounds give 103 to
  106 bits for these circuits whatever the constant says. The rows of `src/params.rs`
  replace it.
- The query formula `((1 + rho) / 2)^q` is the unique-decoding bound the calculator uses; the
  code cites Diamond-Posen (ePrint 2024/504) section 5.2 for it. That theorem was not read
  here either: status unchanged (unconfirmed against the paper, equal to the method's Lemma
  4/5 form).
- Fold arities above 1 (4, 4, 3, 3 and longer for nodes): one challenge is drawn per folded
  variable inside each arity block, and the count above has one fold round per variable, as
  the calculator does. Whether DP24's bound for a block of arity `a` is `a` rounds of `n / |F|`
  or one round of `a n / |F|` does not change the bits needed (both are far below the field).
- Query indices are `sample_bits(index_bits)` each: uniform on the codeword's cosets, no bias.
- Nothing but prover messages, public words and the caller's message enters the transcript;
  parameters are bound only through the statement identifier (`docs/transcript-binding.md`).
- Zero challenge: the prover stops if the blend challenge or `gamma` is zero (VENDOR.md
  change 5); probability 2^-255 a proof in the 256-bit field, completeness only.

### 2a.5 The wallet leaf at the category 1 row (M)

Same source, two builds (`leafbench-pin`, `leafbench-cat1`), run minutes apart on the shared
machine at load 7.0 to 8.0 (10 cores, 24 GB), `bench/cat1-20261119.sh`; zero knowledge, the
pin's wrapper layout, instance `valid-shape-1`; median of 5 (3 at rates 1/4 and 1/16). Peak is
`/usr/bin/time -l` "peak memory footprint" of the whole process (builder, setup, proving and
verifying), not a prover-only worker.

| Wallet leaf, zero knowledge | Pin row (96-bit query level, GF(2^128)) | **Category 1 row (GF(2^256))** | Factor |
|---|---|---|---|
| Rate 1/8: queries | 116 | **184** | 1.59 |
| Rate 1/8: proof | 283,216 B | **633,280 B** | 2.24 |
| Rate 1/8: prove, 1 / 4 / 10 threads | 0.370 / 0.215 / 0.172 s | **1.388 / 0.799 / 0.631 s** | 3.8 / 3.7 / 3.7 |
| Rate 1/8: verify, one thread | 136 to 158 ms | **649 to 733 ms** | 4.7 |
| Rate 1/8: peak footprint | 1,274 MB | **3,829 MB** | 3.0 |
| Rate 1/2 (232 / 368 queries): proof; prove 1 / 4 threads; peak | 409,136 B; 0.198 / 0.129 s; 1,049 MB | 928,416 B; 0.812 / 0.581 s; 3,179 MB | 2.3; 4.1 / 4.5; 3.0 |
| Rate 1/4 (225 queries): proof; prove 1 thread; peak | | 685,248 B; 1.088 s; 3,363 MB | |
| Rate 1/16 (168 queries): proof; prove 1 thread; peak | | 638,688 B; 2.344 s; 4,350 MB | |
| Transparent leaf, rate 1/8, 4 threads: proof; prove; verify | 144,240 B; 0.019 s; 17.5 ms | 276,960 B; 0.041 s; 41.8 ms | 1.9; 2.2; 2.4 |
| wasm32-wasip1 (Node 23.3, one thread, no SIMD), rate 1/8, zero knowledge: prove; verify; wasm memory | (rate 1/2, earlier run: 1.289 s; 0.684 s; 834 MB) | **19.34 s; 4.80 s; 3,298 MB** | |
| wasm32, transparent, rate 1/8: prove; verify; wasm memory | | 1.137 s; 1.043 s; 369 MB | |

Every proof is under 1.75 MiB. **Rate 1/8 is the leaf row**: smallest proof, and 184 queries
is the lowest count that keeps proving near its minimum (rate 1/2 proves in 0.81 s but is
928 KB and costs its verifier slot twice the queries).

**Why the leaf costs 3.7 times, not 1.6: the wrapper is four times larger.** The ring switch
sends one element per GF(2) coordinate of the field and the wrapper decomposes each into
bits: 256 x 256 bits a ring switch against 128 x 128. Measured wrapper
(`ZKVerifier::outer_layout`):

| Wrapper of the wallet leaf | GF(2^128) | GF(2^256) |
|---|---|---|
| Multiplication constraints | 524,288 (2^19) | 2,097,152 (2^21) |
| Private wires (round oracle 1) | 98,354 (2^17) | 393,008 (2^19) |
| Public segment; derived wires in it | 2^20; 594,439 | 2^22; 2,105,223 |
| Precommit (pad) | 503 | 757 |

The inner proof of the same statement grows by 1.9 (the transparent row); the rest is the
wrapper. Consequences: the wallet's peak (3.8 GB native, 3.3 GB wasm memory) and the wasm
time (19 s on one thread without carry-less multiplication: the portable `GhashSq256b` product)
are far from the L-n targets, and a leaf verified on its own by a node costs 0.65 to 0.73 s
on one thread (task D-5). Tasks:

- **A-8 (new): the ring switch at degree 128 under 256-bit challenges.** Keep the trace
  packed two words to a GF(2^128) element and draw challenges in the extension: the ring-switch
  message is then 128 elements of 256 bits (2 times the pin's bits, not 4), the inner
  commitment's first oracle stays 16 bytes a symbol. This is a protocol change (a ring switch
  over GF(2) < GF(2^128) < GF(2^256)) and needs its soundness written against DP24 before any
  code. Done when the lemma is in `yugen-proofs` (it is: `binius-extension-challenges.md`, Theorem 1,
  form T) and the ring switch is built with its reference tests. **Amended 2026-11-19 (the lead
  architect):** the wrapper's size is no longer this task's acceptance; it is met by task W-1
  (section 7.1), not by the message change.
- **A-9 (new): committed derivation at 256 bits, measured.** With `derive_public = false` the
  verifier recomputes no derived wire (the 2^22-slot public segment shrinks to constants and inout) at the cost of a larger
  private segment; at 128 bits it cost the prover 2.9 times. Done when `leafbench prove 3 zk`
  is run in the `cat1` build (needs the heavy slot) and the table has its row.
- **L-9 (new, for the wallet-memory agent):** wasm with `simd128` and the wasm carry-less
  path (`field/src/arch/wasm32`) for `GhashSq256b`; today the wasm32 build takes the portable
  product. Done when the wasm prove time at the category 1 row is measured with it.

**A node-size circuit in both fields (M).** The stored leaf-verifier slot of the pin's field
(4,234,518 AND rows, 791,872 BMUL rows; `target/slot/slot.cs`, witness `slot-0.wit`) proven as
one transparent circuit at rate 1/8 by both builds (`examples/csbench.rs`,
`bench/cat1-node-20261119.sh`; a constraint system and its witness are words and do not depend
on the challenge field):

| Node-size circuit, rate 1/8 | Pin row | Category 1 row | Factor |
|---|---|---|---|
| Core-seconds, 10 threads (wall) | 2.69 (0.39 s) | 3.91 (0.56 s) | **1.45** |
| Core-seconds, 4 threads (wall) | 1.85 (0.50 s) | 2.67 (0.74 s) | **1.44** |
| Proof | 275,536 B | **538,272 B** | 1.95 |
| Peak footprint of the process (constraint system, verifier object, prover; with the evaluator's tables 7,038 and 7,772 MB) | 5,545 MB | 6,238 to 6,252 MB (heavy slot) | 1.13 |
| Verifier challenges `k` | 198 | 198 | |
| Core-seconds, 1 thread | 1.34 | 2.32 | 1.73 |
| Verification, 4 threads: whole = reduction + wiring evaluation (62.8 M terms, grouped evaluator) + opening | 34.0 ms = 0.4 + 33.1 + 0.4 | **94.5 ms = 0.7 + 92.4 + 1.3** | 2.8 |
| Verification, 1 thread | 96.1 ms = 0.4 + 95.3 + 0.4 | 368.2 ms = 0.7 + 365.5 + 2.0 | 3.8 |

So for one and the same circuit the 256-bit field and 184 queries cost a node prover 1.45
times, 13% more memory, and double the proof bytes (0.54 MB against a 1.75 MiB limit).

### 2a.6 The N = 1,500 model at category 1 (E from M), and the factor against E2

Not measured: no circuit verifies a category 1 proof yet (section 2a.7). Inputs: the measured
field-and-query factor on a fixed circuit, 1.45 (section 2a.5); section 3.6.5's per-slot
figures at the pin row; and the growth of the slots:

| Slot | Rows at the pin row (M) | At category 1 (E) | How |
|---|---|---|---|
| Leaf verifier | 4.23 M AND, 0.79 M BMUL | about 8.7 M AND, 3 to 4 M BMUL | AND: 95% hashing, times 184/116 queries, times about 1.3 for the leaf's deeper second oracle (2^19 against 2^17) and 32-byte symbols; the calculator's figure for the larger wrapper is the same 8.7 M. BMUL: 4 rows a product (section 2a.7) |
| Level slot (verifier of a rate-1/8 node proof) | 4.14 M | about 8.5 M AND | times 184/116, times about 1.3 for 32-byte symbols in every opened coset |

| Part (K = 8, arity 16, as section 3.6.5) | Slots | Pin row (M-based) | Category 1 (E) |
|---|---|---|---|
| Level 0 | 1,504 | 4,100 | 12,300 (2.73 x 1.45 x 2.06 = 8.2 core-seconds a slot) |
| Witness replay and level-0 batching | 1,504 | 510 | 1,100 |
| Levels 1 and 2 | 208 | 470 | 1,400 |
| Batching at levels 1 and 2 | 208 | 1,400 (200 after C-4) | 4,500 (about 500 after C-4) |
| **System B** | | **6,500 (5,300)** | **about 19,300 (15,300 after C-4)** |

**Against E2's 7,680 core-seconds for both systems: 2.5 (2.0 after C-4).** The previous
estimate (10,000) multiplied the hashing rows by 1.59 only; it had no field factor (1.45,
measured), no wrapper growth and no BMUL growth. System B alone is over the whole budget at
category 1. What moves it, by size:

1. **Leaf-slot rows (64% of the total).** 8.7 M AND rows a leaf is the leaf proof's opening:
   184 queries through two commitment trees (round oracle 1 is 2^19 elements at category 1
   against 2^17) and the fold trees. A-8 shrinks the second oracle and halves the symbol bytes
   of the first; fold arities
   chosen for rows (section 3.2's levers) and B-9's row trimming apply on top. Each 10% of
   leaf-slot rows is 1,200 core-seconds.
2. **C-4** (batching prover that uses the stamped structure): 4,000 core-seconds.
3. **Rate 1/16 leaves** (168 queries): 9% fewer queries for a leaf prover at 2.3 s; not
   proposed while the wallet's time is the tighter limit.

Memory: a level-0 worker at category 1 is (E) `1.0 + 4.3 K x 2.06 x 1.13` GB, about 10 GB a
leaf slot: K = 8 needs about 81 GB and no longer fits a 64 GB host; **K = 5 is the largest
that does** (51 GB), or K = 8 after A-8. The N = 1,500 wall time of section 3.6.5 (70 to 95 s)
scales with the core-seconds and with the smaller K: about 4 to 5 minutes on the same eight
hosts (E).

Final-proof verification at category 1 (E from M): the wiring evaluation of one fixed slot
shape (62.8 M terms) takes 92 ms on four threads in the 256-bit field against 33 ms (section
2a.5: one field product is three GHASH products). With the slots about twice as large, a
level-0 final proof owes about 190 ms for its own wiring and about 85 ms for the four leaf
claims (the wrapper is four times larger): **about 280 ms on four threads; each merge level adds
about 145 ms; a level-3 root about 700 ms (E)**, against 34, 68 and 117 ms at the pin row and a
limit of 100 ms. No depth meets the limit at category 1 as built. **D-6 (the query as a slot)
is required, not optional**: it takes a level's evaluation from a whole slot to one query and
the residue (about a tenth of the rows: 15 to 20 ms a level, E), which leaves the leaf claims'
85 ms as the largest part; A-8 (a wrapper of the pin's size) or a leaf claim settled in
circuit at level 0 is then what brings a level-3 root under 100 ms. Not measured: needs A-6.

### 2a.7 A-6: recursion over the 256-bit field. State, design, and the sites

**Built and tested** (VENDOR.md change 19, `recursion/src/symbolic/ext.rs`): the in-circuit
product of `GhashSq256b` on four wires `[a0_lo, a0_hi, a1_lo, a1_hi]`, **4 BMUL rows and no
AND row** (three Karatsuba GHASH products and one product by the constant `X`), and the
inverse check, 12 BMUL and 8 ZERO rows. Tests: the product gate is satisfied exactly by the
field product on 204 pairs, with two mutations each; the inverse constraints admit exactly the
inverse. Run in the default build with the recursion crate's library tests (36 pass).

**Not built: the recursion crate does not compile with `challenge256`** (17 errors, every one a
place where an element is two words), so in the `cat1` build `src/bundle.rs` and `src/node.rs`
are compiled out (cargo feature `recursion`, on by default; a `cat1` build is
`--no-default-features --features cat1`), and no node circuit exists at category 1. Rows per
verified leaf, node proofs over real children and the final-proof verify time at category 1 are
therefore estimates (section 2a.6).

Task **A-6**, as it stands. Done when the vendored `recursion_end_to_end.rs` and
`zk_recursion.rs` pass with `challenge256`, `tests/node_main.rs` and `tests/bundle_statement.rs`
pass in the `cat1` build, and `recbench slotmeta` prints the leaf slot's rows at the category 1
row.

| Step | Files and lines | Change |
|---|---|---|
| 1. Element on `CHALLENGE_WORDS` wires | `recursion/src/symbolic/elem.rs`: `SymbolicElem::Wires { lo, hi }` (l. 31), `to_wires` (l. 62), `combine` (l. 77), `Mul` (l. 126), `InvertOrZero` (l. 221), `constrain_inverse` (l. 262) | `Wires { w: [Wire; CHALLENGE_WORDS] }`; constants through `challenge_to_words`; addition is word-wise XOR; product and inverse check are `ext::ext_mul` / `ext_constrain_inverse` when `CHALLENGE_WORDS == 4` and the present BMUL when 2 |
| 2. Bit transposition | `elem.rs` `square_transpose` (l. 286 to 400): a network over four 64 x 64 blocks, 768 AND rows, asserts `basis(i) = X^i` through `From<u128>` | sixteen 64 x 64 blocks (3,072 AND rows); the basis check through `challenge_from_words` (bit `j` of the four words is coefficient `j`: true for `GhashSq256b` over GF(2), `tests/field256.rs` `words_are_the_two_coordinates`) |
| 3. Sampling and reading | `recursion/src/challenger.rs` `sample_b128` (l. 241: sixteen sampler bytes); `channel.rs` `elem` (l. 279), `recv_one` (l. 301), `sample` (l. 309), l. 725, l. 817; `merkle.rs` `element_words`, `populate_element` (l. 200 to 206), the leaf hashing that reads four message words an element (l. 671) | 32 sampler bytes; an element is four words on the tape and eight message words in a hashed leaf |
| 4. Witness replay and hints | `recursion/src/filler.rs` l. 91; `hints.rs` l. 17 to 23 (`InvertOrZeroHint` on two words) | four words; the hint inverts in `ChallengeField` |
| 5. Deferred claims on public wires | `recursion/src/circuit.rs` l. 295, 467, 586, 609 (elements as word pairs) | `challenge_from_words` / `challenge_to_words` |
| 6. The wrapper's instance generator | `recursion/src/zk.rs`: `SymbolicInstanceGenerator` (l. 130 to 330: coefficient-bit products as rewiring, `B128::new(1 << j)`, groups of 128 wires), `square_transpose_direct` (l. 443 to 480: `DEGREE != 128`), `public_sumcheck` | groups of 256 wires; the coefficient of bit `j` through `ExtensionField::<B1>::basis(j)`; the direct transposition for degree 256 |
| 7. This repository | `src/node.rs` `elem_of_words`, `words_of_elem`, `SymbolicElem::wires(lo, hi)` (8 places); `tests/node_main.rs`, `tests/batch.rs` helpers | a claim element is `CHALLENGE_WORDS` public words; claim layouts are read from `ZkSlot::claim_layout` and need no other change |

Order: 1 to 5 make the transparent recursion (`RecursiveCircuit`, the level-1 slot) compile
and are testable with `recursion_end_to_end.rs`; 6 gives the leaf slot; 7 the node circuits.

### 2a.8 State of the tasks after the fifth agent

| Task | State |
|---|---|
| Housekeeping | done: tests after changes 14 and 15 and the layout switch pass (`tests-20261119-f.txt`); `bundle::SubBundle` and `bundle::Merge` removed with the `recbench` modes `sub` and `merge` (the stamped node circuits of `src/node.rs` replace them) |
| A-1 | done: rows as data, row in the identifier (v2), a proof of one row refused under another |
| A-2 | done here: `k` counted from the code, round list in 2a.4; the calculator's file is to be corrected by its maintainers (five items in 2a.4) |
| A-3 | closed: lemma and call sites in 2a.3 |
| A-4 | done for the native prover and verifier, transparent and zero knowledge (the pin's `GhashSq256b`, whole protocol); not for the recursion crate |
| A-5 | done: 184 queries at rate 1/8 (368, 225, 168 at 1/2, 1/4, 1/16), certified (`soundness/cat1_row.py`); the leaf measured (2a.5) |
| A-6 | started: the product and inverse gates (4 and 12 BMUL rows), tested; seven steps open (2a.7). No node circuit at category 1 |
| A-7 | decided earlier (256-bit digests) |
| A-8, A-9, L-9 (new) | open: the ring switch at degree 128; committed derivation at 256 bits; wasm carry-less path (2a.5) |
| Category 1 leaf to level 0 to level 1 as real proofs | not run: needs A-6 |
| Measurements at category 1 | leaf (size, 1/4/10 threads, verify, footprint, wasm32) and a node-size circuit measured; rows and core-seconds a verified leaf, node proofs over real children, final-proof verification: estimates (2a.6) |
| C-3 | the batching rounds and their error terms are in 2a.4; the calculator does not have them yet |
| B-9, C-4, D-5, D-6, D-7, L-n | not touched. D-6 and C-4 matter more at category 1 (2a.6) |

## 3. (b) Recursion over a zero-knowledge leaf; bundle and merge circuits

Built upstream (S): `binius-recursion` verifies one transparent proof inside a circuit
(`RecursiveCircuit::build_with`, `recursion/src/circuit.rs`), with the wiring claim checked in
circuit or deferred to public wires, and the channel API (`Binius64BuilderChannel`,
`bind_public`, `recursion/src/channel.rs:106`) public for other shapes. Not built anywhere:
verification of a zero-knowledge proof in circuit, more than one child, and the statement of
specification 0.3 section 15. Counted here (C): the circuit that verifies this repository's
transparent leaf proof, wiring deferred, has 2,249,238 rows at leaf rate 1/8 and 2,445,316 at
1/4, and its builder needs 4.1 GB (M).

| # | Task | Files | Done when |
|---|---|---|---|
| B-1 | The zero-knowledge leaf verifier over the builder channel: the steps of `ZKVerifier::verify` (pad oracle, wrapped channel, inner verifier whose values become public wires of the wrapper, IronSpartan verifier, one batched opening) driven over `Binius64BuilderChannel` | `recursion/src/circuit.rs`, `recursion/src/channel.rs`, new `recursion/src/zk.rs`; `verifier/src/zk_config.rs`, `spartan-verifier/src/wrapper/` | a circuit that accepts exactly the proofs `ZkLeaf::verify_words` accepts: real proof satisfies it, the tamper tests of `recursion/tests/recursion_end_to_end.rs` repeated on it; rows per leaf measured (the evaluation assumed 1.8 times the transparent figure) |
| B-2 | The statement identifier in circuit: the in-circuit challenger starts with the digest of `StatementId::bytes()` of the mode's leaf circuit, as a constant of the bundle circuit | `recursion/src/challenger.rs`, `src/prove.rs`, new `src/bundle.rs` | a leaf proof under another identifier does not satisfy the bundle circuit (test) |
| B-3 | Sub-bundle circuit of specification 0.3 §15: 1 to 16 leaves; per leaf the 281-byte `lpi = H_leaf-pi(pi)` computed in circuit from the same 36 public words the leaf verifier absorbs, PC-1 against the node's mode cell (taken from the bundle's own public input, never from a leaf), PC-2 (`nf_1 != nf_2`), the leaf verifier of that mode (BC-1); `content = Hvar_bundle-list(lpi…)`, `attr = host_rec`; public input the digest `H_bundle-node(depth, auth_mode, LE16(count), content, attr)` | new `src/bundle.rs`, `src/sponge.rs` (framed SHAKE256 already there), `vectors/bundle.json` | `bundle.json` positive vectors accepted; kind `statement-differs` and every `prechecks.json` entry whose verdict is not `accept` refused, including the four whose leaf constraints hold; the recursion-canary statements have no satisfying assignment |
| B-4 | Unused leaf slots of a sub-bundle without data-dependent control flow: every slot runs the verifier; a slot's assertions are bound by its occupancy bit, as `dummy_i` binds the leaf's | `src/bundle.rs`, `recursion/src/channel.rs` (conditional assertions) | a sub-bundle of 1 and of 16 leaves prove with one circuit; an occupied slot with a bad proof is refused |
| B-5 | Merge circuit (BC-3, BC-4): 1 to 16 children; per child recompute its digest from its five cells, verify its proof against the verifying key of its level, equal mode, `depth_c <= 2`, own depth `1 + max`; three merge levels and no fourth; a merge adds no host record | new `src/merge.rs` | merge vectors of `bundle.json`; a fourth level and a mixed-mode merge refused |
| B-6 | One circuit shape per level, or a universal one: decide from measured rows whether each level has its own verifying key (three merge keys) or the child key is a public input bound into the node digest | `src/merge.rs`, parameters | the lead architect's decision with the measured sizes |
| B-7 | Builder memory for layer circuits: build a layer circuit once and ship it compiled; the prover process loads the constraint system and evaluation form without a `CircuitBuilder` (the same artefact work as L-3, L-6); wiring table as flat arrays | `frontend/`, `recursion/src/circuit.rs` | a 16-leaf sub-bundle prover within the host memory limit the lead architect sets; measured |
| B-8 | Tree bench: N = 16, 256, 1,500 leaves end to end on a machine without the 6 GB rule | `bench/` | measured core-seconds, proof sizes and memory replace the evaluation's model |

### 3.1 B-1 and B-2 as built (2026-11-19)

Code: `vendor/binius64/crates/recursion/src/zk.rs` (VENDOR.md changes 6, 7). Tests:
`vendor/binius64/crates/recursion/tests/zk_recursion.rs` (toy inner statement, run),
`tests/zk_recursion_leaf.rs` (the wallet leaf, ignored: memory).

**What the circuit does.** `ZkRecursiveCircuit::build(zk_verifier, message, discharge)` records
`ZKVerifier::verify_sig` over wires:

1. The digest of `message` (for Yugen `StatementId::bytes()`) is absorbed first as constants of
   the circuit (B-2).
2. The inner verifier runs through `ZKWrappedBuilderChannel`. Every value it receives is a
   ciphertext wire; every value the native wrapper would compute on public wires is computed on
   wires by `SymbolicInstanceGenerator`, with the wrapper circuit's derived-wire numbering, so
   the wrapper's public vector `[constants | inout | derived]` exists as wires.
3. The wrapper's own verifier (masked check, operand claims, public-segment evaluation) and the
   one batched opening (Merkle paths with salts, folds, terminal codeword) run on wires.
4. With `Discharge::Deferred` three evaluations go to public wires instead of being computed:
   the inner proof's wiring claim, and the wrapper's wiring transparent at the opening point for
   its precommit and private segments (`[r_x | lambda | point_pre | v_pre | point_priv | v_priv]`).
   `check_deferred` settles all three natively. Each depends on a fixed constraint system and on
   challenges only, so each is a claim of the kind task C-1 batches.

The witness is filled by replaying the proof through the native wrapper channel over
`WitnessFillerChannel`.

**Verified (M, toy inner statement of 25 AND rows with one private word, inner rate 1/8, 116
queries, proof 255,984 bytes).** A real proof satisfies the circuit and the three deferred
claims hold; a changed claim word is refused by `check_deferred`; flipping one bit of the first
recorded wire of each of the seven input kinds (`observe_words`, `merkle_root`, `recv_one`,
`merkle_layer`, `opening`, `merkle_branch`, `committed_vector`) leaves the circuit unsatisfied;
so does a statement word that differs on the public wires; a proof made under another message
does not satisfy the circuit. The outer proof of this circuit was **not run** (memory).

**Size (C, same toy statement, frontend fusion and common-subexpression passes off).**
11,729,951 gates; 2,833,662 AND rows and 844,452 BMUL rows. The ZERO count without fusion
(9,831,631) is not a row count of the fused circuit: fusion inlines linear definitions. With
fusion on the compile step passed 5.3 GB and was stopped by the guard; the fused row count is
**not measured**. Peak resident memory of the unfused build and witness: 3.8 GB.

The wrapper of the toy statement has 262,144 multiplication constraints and a public vector of
2^17: the wrapper's size comes from the inner verifier, not from the inner statement.

**The wallet leaf (C, partly).** Recording completes: 3.66 GB resident, 884,457 field products
on public wires before the bit rewiring below (not re-counted after it), 294,912 coefficient
bits (18 subfield decompositions of public values); the wrapper has 524,288 multiplication
constraints and a public vector of 2^20. The compile step was stopped by the guard at 5.1 GB
with the two passes off. **No row count and no proof exist for the circuit that verifies the
zero-knowledge wallet leaf.** Estimate (E), from the toy circuit's AND rows and the counted
operations: about 3.1 M AND rows (the toy circuit's 2.83 M, the two proofs having the same
round-oracle sizes, plus one AND row for each of the 262,144 further coefficient bits) and 1.5
to 2.2 M BMUL rows (the wrapper has twice the constraints; at toy size 97,792 of the 99,523
public products were bit products, three per coefficient bit, and the same share is expected
here), against 2.25 M rows for the transparent leaf: a factor of 2.0 to 2.4 before the fused
circuit's ZERO rows are counted, where the evaluation assumed 1.8.

**Model for N = 1,500 with sub-bundles of 8 (E, nothing here is measured).** Inputs: the leaf
verifier estimate above with ZERO rows in the transparent circuit's proportion (5.4 to 6.3 M
rows per zero-knowledge leaf verified); the evaluation's measured 0.46 core-seconds for a
1.97 M-row layer at 96 bits (`yugen-b-eval/docs/system-b-decision.md`), assumed linear in rows;
201 node proofs (188 sub-bundles, 12 merges, one root) verified at about 4 M rows each.
Leaves: 1,500 x 5.4 to 6.3 M rows = 8.1 to 9.5 G rows, 1,900 to 2,200 core-seconds; nodes: 0.8 G
rows, 190 core-seconds; together 2,100 to 2,400 core-seconds at the built 96-bit parameters,
0.27 to 0.31 of E2's 7,680 for system B alone. The category 1 set (1.58 times the hashing rows,
3 to 4 times the BMUL rows, section 2) roughly doubles it. A sub-bundle of 8 is a circuit of 43
to 50 M rows; the frontend held about 1.8 KB per row while building the transparent circuit, so
such a circuit is not buildable on a 64 GB machine before B-1a, B-1b and B-7. Not measured:
core-seconds per leaf verified, any proof size or verify time above the leaf, peak memory per
worker.

**Reductions made.** (i) The subfield decomposition's products of a coefficient bit (`b * b`,
`b * 2^j`) are rewirings: field products on public wires fell from 99,523 to 1,731 for the toy
statement, BMUL rows from 1,007,395 to 844,452. (ii) Deferring the wrapper's two wiring
transparents (not measured separately: the circuit did not compile under the guard without it).

| # | Task | Files | Done when |
|---|---|---|---|
| B-1a | Compile-step memory: the frontend's fusion pass needs more than 5.3 GB for an 11.7 M-gate graph. Run fusion per subcircuit, or stream gates to constraints. Until then `ZKREC_PASSES=fusion,cse` | `frontend/src/builder`, `frontend/src/compiler` (fusion) | the toy circuit compiles fused under 4 GB; its fused row count replaces the figures above |
| B-1b | The wrapper's public-segment evaluation in circuit costs one field product per public operand of each of its multiplication constraints, plus the tensor of `r_x` (262,144 to 524,288 products). Move the wrapper's derived wires from its public to its private segment in the prover's layout (they are then committed and masked like the rest; the leaf prover's private oracle doubles), or keep the layout and add an in-circuit sumcheck that reduces the evaluation to one deferred claim | `spartan-frontend/src/constraint_system.rs` (layout), `spartan-prover`, `recursion/src/zk.rs` | BMUL rows of the leaf verifier circuit under 400,000; the leaf prover's time and memory re-measured |
| B-1c | The 18 public subfield decompositions of the wallet leaf's inner verifier: emit the transposed elements with the recursion crate's own bit network and fill the wrapper's derived wires from it | `recursion/src/zk.rs`, `spartan-verifier/src/wrapper/gadgets.rs` | no AND row per coefficient bit beyond the network's |
| B-1d | The outer proof of the verifier circuit, and the tamper tests on the wallet leaf's circuit, on a machine without the 6 GB rule (or after B-1a, B-7) | `tests/zk_recursion_leaf.rs` | the ignored test passes; proof size and prover time recorded |

### 3.2 The leaf verifier as built and measured (2026-11-19, third agent)

Supersedes the estimates of 3.1 (its "Model for N = 1,500" and its row estimates are wrong:
see 3.5). Code: `vendor/binius64/crates/recursion/src/zk.rs`, VENDOR.md changes 8 to 13.
Measurement binary: `examples/recbench.rs`; results: `bench/results/heavy-20261119.txt` (the lines "Binary file ... matches" are two runs whose output the result filter lost; both were run again),
`heavy-20261119-b.txt` (heavy slot), commands in `bench/heavy-retry.sh`.

**Correct by construction (the lead architect's decision on B-1b).** Two changes, both in the
vendored wrapper:

1. *Words without a value do not select.* The wrapper circuit is built once for every
   statement and transcript. Its builder channel now carries `BuilderWord::{Fixed, Unknown}`:
   statement and sampled words are `Unknown`, and `select` / `subset_sum` by an `Unknown` word
   stop the build. At the pin those words were zero while building and the choice was settled
   on zero. Tests (fail on the pinned code): `a_verifier_that_selects_by_a_sampled_word_does_not_build`,
   `a_verifier_that_sums_by_a_statement_word_does_not_build`, `a_fixed_word_selects_by_its_bits`
   (`spartan-verifier/src/wrapper/mod.rs`). This removes the hazard in either layout below.
2. *Committed derivation.* Results of operations on public wires of the wrapper are private
   wires with their defining constraints; the public segment is `[constants | inout]`
   (1,330 values in place of 595,769) and no verifier, native or in circuit, reproduces a
   derived wire of the wrapper. Test: `the_wrapper_builder_allocates_no_derived_wire`.
   `ZKVerifier::setup_with_derivation(.., true)` keeps the pin's layout for comparison; the
   statement identifier distinguishes the two (`StatementId::wrapper_derives_public`).

**What committed derivation costs the leaf prover (M, wallet statement, four threads, load 6 to
8, `leafbench prove <rate> zkpub|zk 7`):**

| Leaf rate | Layout | Wrapper constraints | Private wires | Prove | Proof bytes | Peak resident | Native verify |
|---|---|---|---|---|---|---|---|
| 1/2 | pin (derived public) | 524,288 | 98,354 | 0.109 s | 409,136 | 1,058 MB | 123.9 ms |
| 1/2 | committed | 1,048,576 | 980,507 | 0.254 s | 534,736 | 2,079 MB | 95.6 ms |
| 1/8 | pin (derived public) | 524,288 | 98,354 | 0.177 s | 283,216 | 1,273 MB | 128.7 ms |
| 1/8 | committed | 1,048,576 | 980,507 | 0.509 s | 354,288 | 3,044 MB | 94.8 ms |

2.3 to 2.9 times the time, 2.0 to 2.4 times the memory, 71 to 126 KB more proof. The cost is
the 18 subfield decompositions of the inner verifier (294,912 coefficient bits, three wires and
two constraints each). **Decision for the lead architect:** with the hazard removed by item 1
in both layouts, the layout is a cost choice. The circuit that verifies the leaf has the same
size in both within the accuracy of the gate census below (pin layout: 4.32 M AND-row gates
and 1.08 M BMUL-row gates; committed: 3.91 M and 0.60 M), because the pin layout trades three
levels of every Merkle path for the 2^20 public vector. The wallet-memory tasks (L-n) weigh
against committed derivation; the recursion code supports both.

**Reductions, each with the row gates of the wallet leaf's verifier circuit before and after
(C: gate census of the recorded circuit before compiler passes, `recbench census 3`; AND-row
gates are `Band + Iadd32`, BMUL-row gates are `Select + Bmul`; rate 1/8, 116 queries).**

| Step | AND-row gates | BMUL-row gates | Note |
|---|---|---|---|
| At hand-over (`b0d8548`) | not measurable | not measurable | the circuit did not compile under 6 GB; 3.1's estimate was 3.1 M and 1.5 to 2.2 M |
| Committed derivation, lazy instance generator | not measured at wallet size (the compile was stopped at 5.9 GB) | | toy statement, compiled: 3.04 M AND and 1.02 M BMUL rows, against 2.83 M and 0.84 M at hand-over: deeper trees, the tensor of `r_x` still in circuit |
| Public contribution by sumcheck to a third deferred claim (change 9) | 4.83 M | 0.60 M | removes the tensor of `r_x` (2^20 field products); costs 11 rounds and 2,047 products. Toy statement: BMUL rows 1.02 M to 0.62 M |
| Bit-network transposition of the 60 transposes in the opening's transparents (change 11, task B-1c) | 3.91 M | 0.60 M | 983,040 coefficient bits were one AND row each |

**Compiled (M, heavy slot, every frontend pass on: task B-1a, B-1d).** The circuit that verifies
one zero-knowledge wallet leaf proof (leaf rate 1/8, 354,288-byte proof, four claims deferred):

| | |
|---|---|
| Rows | 5,476,609: 3,831,644 AND, 601,435 BMUL, 1,043,530 ZERO (13,082,099 gates before the passes) |
| Build | 7.8 s, one thread |
| Witness (replay of the leaf proof) | 0.18 s |
| Outer proof, transparent, rate 1/2 | 0.31 s wall on 10 cores, 1.88 core-seconds; 406,176 bytes |
| Outer verify | 425 ms, one thread (the wiring evaluation of a 5.5 M-row circuit) |
| Deferred claims, native check | 36.5 ms for the four (one inner wiring evaluation, three passes over the wrapper's 2^20 constraints) |
| Refused | a wrong statement, a wrong statement identifier, a changed claim word, one flipped wire of each of the eight recorded kinds; on the outer proof a changed public word and a changed proof byte |
| Slot peak (resident, summed over the process group) | 8,470 MB, of which 4.1 GB is the leaf prover in the same process |

B-1a as found: fusion needs about 3.4 GB above the recorded graph for this circuit, so the
compile fits the heavy slot and not the 6 GB rule. With `ZKREC_PASSES=fusion,cse` it compiles
under 6 GB (5,476 MB) to 3,894,160 AND, 601,568 BMUL and 11,550,361 ZERO rows, which is not a
circuit to prove.

**Where the rows are (C, `ZKREC_TRACE_MERKLE=1 recbench census 3`).** 95% of the AND rows are
SHA-256 in Merkle checks, 377 rows per compression per query:

| Merkle check (116 queries each) | AND-row gates | Selects |
|---|---|---|
| Zero-knowledge round 1 (precommit and inner trace): leaf 2 elements + salt, depth 20 | 709,460 | 70,992 |
| Zero-knowledge round 2 (wrapper private and mask): leaf 2 + salt, depth 23 | 841,700 | 73,776 |
| Fold round 1: leaf 16, depth 19 | 803,188 | 70,064 |
| Fold round 2: leaf 16, depth 15 | 626,868 | 66,352 |
| Fold round 3: leaf 8, depth 12 | 402,756 | 63,568 |
| Fold round 4: leaf 8, depth 9 | 270,516 | 60,784 |
| Terminal codeword (512 elements, rebuilt) | 56,260 | 0 |
| Everything else (transcript hashing, arithmetic, transposes, the statement) | 201,188 | 174,928 |

So the leaf verifier costs about 32,000 AND rows and 5,000 BMUL rows **per query**, and what
remains to decide it is the query count and the tree depths:

| Lever | Measured or counted | Result |
|---|---|---|
| Leaf rate (C, census) | 1/2: 232 queries, 5.76 M + 1.85 M; 1/4: 142, 4.16 M + 1.15 M; 1/8: 116, 3.91 M + 0.60 M; 1/16: 106, 3.87 M + 0.56 M | 1/8 stays: under the unique-decoding rule a query is worth at most one bit, so a lower rate saves 10 queries and adds a tree level |
| Fewer, wider queries | not available at the pin: the query count is `ceil(96 / -log2((1+rho)/2))` whatever the leaf width; it falls only with another soundness rule (list decoding), which is task A-2's | per query: 32 K AND + 5 K BMUL at these depths; at 64 queries the circuit would be about 2.2 M + 0.33 M + ZERO |
| Merkle layer (cap) depth | the native rule `ceil(log2 q)` = 7 is the AND optimum (`recursion/src/merkle.rs`); at 142 and 232 queries it is 8 and the selects double | keep 7: a reason to stay at or below 128 queries |
| Fold arities | chosen for proof size (`[4, 4, 3, 3]`); the row objective (a quarter compression per coset element, one per level) has the same shape as the size objective (16 bytes per element, 32 per level) | no change made; a row-objective search is a few percent at most |
| Tree depths | committed derivation makes the wrapper's private oracle 2^20: round 2 and every fold tree are three levels deeper than in the pin's layout (about 0.6 M AND rows) | the layout decision above |
| Salts (F-1) | 81,664 AND rows (second agent, M): a leaf of two elements and a 256-bit salt is 64 bytes, two SHA-256 blocks | a salt of 184 bits (23 bytes) keeps the leaf in one block and saves the 81,664 rows; not made: it needs the lead architect's word on the salt length |
| BMUL rows | 580,464 of 601,602 are selects (Merkle path ordering and layer lookup), 21,138 are carry-less products of field arithmetic (about 8,000 field products in all) | nothing to batch: field products are 0.4% of the circuit |
| Fusion | ZERO rows 11,550,361 unfused, 1,043,530 fused | on, in the heavy slot |
| Batching of the deferred claims (2c) | four claims per leaf verified: 246 public words and 36.5 ms of native work each leaf | not built (C-1); see 3.5 for why the tree cannot ship without it |

### 3.3 The bundle statement and the sub-bundle circuit (written for specification 0.3.1; the statement is now 0.3.2's, section 3.6)

Code: `src/bundle.rs`. Tests: `tests/bundle_statement.rs` (run, 5 tests). Vectors re-pinned at
yugen-spec `75fed98` (0.3.1).

- **Native statement** (`bundle::native`): `H_leaf-pi` over the 281 bytes, `Hvar_bundle-list`,
  `H_host-rec`, `Hvar_bundle-kids`, `H_bundle-node`. Every `lpi`, every node digest (33 nodes)
  and every `bstmt` of the 12 `bundle` vectors, the 10 `statement-differs` vectors and the 4
  `recursion-canary` vectors of `bundle.json` match byte for byte.
- **Gadgets**: `leaf_pi_digest` (from the same 36 words the leaf verifier's transcript absorbs),
  `list_digest` for a count between 1 and the capacity (one sponge; the padding and the block
  the digest is read after are selected by the count), `node_digest`, `sub_bundle_statement`
  (PC-1, PC-2, BC-2), `merge_statement` (BC-3: child digests recomputed from the five cells,
  `depth_c <= 2`, own depth `1 + max`; BC-4). Checked on every sub-bundle (21) and merge of the
  vectors at capacities 4 and 16 (mode 0) and 2 (mode 1).
- **Refused** (run): a count of 0, a count above the list, above the capacity and 17; an
  altered leaf, an altered host record, a reordered list, a leaf of the other mode in a used or
  unused slot; every `prechecks.json` entry whose verdict is not `accept`, the four whose leaf
  constraints hold included; the four recursion canaries (no satisfying assignment: PC-2); for a
  merge a changed depth, count, content or record cell of a child, reordered children, and a
  child of depth 3 under every claimed depth (no fourth level).
- **Mutation pass** (run): PC-1, PC-2, the count range, the occupancy mask, the depth bound and
  the depth rule each switched off alone make the gadget accept an input the circuit refuses
  (`each_statement_rule_is_needed`).
- **Count without conditional verification (task B-4).** A circuit of capacity `K` proves any
  count `n <= K`: every slot verifies a leaf proof, with PC-1 and PC-2, and only the first `n`
  digests enter the list hash. A host with fewer leaves repeats one of its proofs in the unused
  slots. No assertion of the verifier is conditional.
- **`SubBundle`** (`bundle::SubBundle`): `K` recorded leaf verifications over one builder (each
  its own transcript, the leaf's statement identifier a constant: the mode's verifying key),
  the statement gadget on the words those transcripts absorbed, public input `[D | 4 claims
  per slot]`.
- **`Merge`** (`bundle::Merge`): `A` recorded transparent verifications of the child circuit
  (its constraint system, rate and statement identifier are constants of the merge: the
  verifying key of the level below), child digests recomputed from the cells and bound to the
  first four public words of each child proof, the child's carried claims passed up on public
  wires, the child proof's own wiring claim deferred. **One child shape per merge circuit.**

**Measured (M, heavy slot, leaf rate 1/8, node proofs transparent at rate 1/2, 10 cores, every
pass on).** Real leaf proofs of the valid statement vectors; the public digest equals the
native `bstmt`; all deferred claims hold natively.

| Circuit | Rows | AND / BMUL / ZERO | Build | Prove wall | Prove core-seconds | Proof bytes | Verify (one thread) | Public words |
|---|---|---|---|---|---|---|---|---|
| Sub-bundle, K = 1 | 5,479,552 | 3,834,596 / 601,436 / 1,043,520 | 6.1 s | 0.29 s | 1.82 | 406,176 | 434 ms | 250 |
| Sub-bundle, K = 2 | 10,957,164 | 7,667,482 / 1,202,872 / 2,086,810 | 16.4 s | 1.02 s | 5.25 | 444,208 | 886 ms | 496 |
| Sub-bundle, K = 3 | 16,434,776 | 11,500,368 / 1,804,308 / 3,130,100 | 29.9 s | 1.64 s | 7.79 | 444,256 | 1,323 ms | 742 |
| Sub-bundle, K = 1, node rate 1/8 | 5,479,552 | as above | 8.2 s | 1.14 s (load 6 to 8) | 2.37 | 275,488 | 759 ms (loaded) | 250 |
| Merge, A = 1, child K = 1 at rate 1/2 | 6,551,994 | 4,106,905 / 1,333,091 / 1,111,998 | 6.5 s | not run (guard) | | | | 388 |
| Merge, A = 1, child K = 1 at rate 1/8, own rate 1/8 | 4,141,026 | 2,803,877 / 577,668 / 759,481 | 7.5 s | 0.38 s | 2.28 | 275,488 | 404 ms | 388 |

The statement part of a sub-bundle is 1,940 rows; a slot is 5,477,612 rows. Prover setup (once
per circuit): 2.9, 6.8 and 13.2 s.

**One path of the tree end to end (M).** Wallet leaf proof (zero knowledge, 354,288 bytes) →
sub-bundle proof of capacity 1 (275,488 bytes at rate 1/8) → merge proof of capacity 1
(275,488 bytes). The merge's public digest equals `merge_digest(1, 0, [D_sub])` computed
natively; its 388 public words are the digest, the 246 words of the leaf's four claims carried
through the sub-bundle, and the 138 words of the sub-bundle proof's wiring claim; all five
claims hold natively. Refused by the merge circuit: a wrong depth cell, a wrong count cell, a
changed carried claim, a changed child proof; by its outer verifier: a changed public word,
another statement identifier, a changed proof byte. Node proofs bind the statement identifier
of their circuit (`bundle/sub/mode0`, `bundle/merge1/mode0`: name, constraint-system digest,
rate) first in the transcript, and the level above holds that identifier's digest as a
constant: one verifying key per level, bound into the level above.

**Not run:** a sub-bundle above K = 3; a merge above A = 1 (A = 2 was stopped by the guard at
12.3 GB while compiling); a merge of merges; any `bundle.json` tree as real proofs (its
transfers have no witnesses: the vectors are met at the statement level, section 3.3's
tests, and by the three real-proof circuits' public digests against the native definition).

**The node's rate.** A child proved at rate 1/2 has 232 queries and costs its parent 6.55 M
rows; at rate 1/8, 116 queries and 4.14 M rows, for 1.3 times the child's proving time. Rate
1/2 is the cheaper choice for a sub-bundle of two or more leaves, rate 1/8 for merges.

### 3.4 Memory per worker

Measured with `/usr/bin/time -l` (peak memory footprint, which counts compressed pages) where
stated; the heavy slot's own guard sums resident sizes and does not see pages the operating
system has compressed.

| Process | Peak |
|---|---|
| Leaf verifier circuit recorded and compiled with fusion and common-subexpression elimination off | 5,476 MB resident (guard) |
| Sub-bundle K = 1: verifier set up (969 MB), circuit recorded and compiled with every pass (8,843 MB), witness, prover set up and one proof at rate 1/8, all in one process | **12,064 MB footprint**, 11,460 MB resident (M) |
| Sub-bundle K = 2, the same in one process, memory free | stopped by the guard at 12,565 MB while compiling (M) |
| Sub-bundle K = 2 and K = 3, earlier runs (section 3.3's rows, proofs and times) | completed with resident peaks of 8,957 and 10,744 MB because the operating system compressed part of their memory; their footprint was above 12 GB and was **not measured**. Their rows and proofs are valid; their times are upper values |
| Merge A = 1 over a K = 1 sub-bundle (child rate 1/2): child verifier set up 3,939 MB, compiled 10,921 MB | stopped by the guard at 12,294 MB in the outer prover's setup (M) |

**As a function of K (E from the two K = 1 points and the K = 2 lower bound).** A worker that
builds its circuit and proves in one process needs about `1 + 8 K` GB to compile (fused) and
about `1.2 K` GB more to set up the prover and prove: **about `1 + 9.2 K` to `1 + 11 K` GB**.
The compile is one thread and holds about 600 bytes per gate of the unfused graph.

**Largest K a 64 GB host can prove.** Building and proving in one process: **K = 5** (57 to 62
GB by the formula; K = 6 does not fit). A merge slot at child rate 1/2 is 1.2 times a leaf slot
(6.55 M rows) and the child's verifying key is held once (3.9 GB for a K = 1 child, in
proportion to the child's rows): a merge of arity 5 over K = 5 children needs about 20 GB for
the child key and 45 GB for its own circuit and does **not** fit; arity 4 does. Task B-7 (the
prover loads a compiled constraint system and evaluation form; no builder, no gate graph)
removes the `8 K` term. What a prover-only process needs was **not measured**: the frontend at
the pin has no artefact for the witness evaluation form of a circuit of this size other than the
`Circuit` the builder returns.


### 3.5 Model for N = 1,500 from the measured values

Inputs, all from sections 3.2 to 3.4 at the built 96-bit parameters, 10 cores, leaf rate 1/8:
a leaf slot is 5,477,612 rows and 2.6 core-seconds of sub-bundle proving at rate 1/2 (K = 2
and 3; 1.82 at K = 1), plus 0.15 s of witness replay on one thread; a merge slot is 6.55 M
rows over a rate-1/2 child (3.1 core-seconds, E by rows) or 4.14 M over a rate-1/8 child
(2.28, M); the native wiring evaluation is 79 ms per million rows on one thread (M: 434 ms for
5.48 M); a leaf's four claims cost 36.5 ms to check (M).

**1. With one-process workers on 64 GB hosts, N = 1,500 does not fit the specification's
tree.** K = 5 and arity 4 are the largest that fit (section 3.4); three merge levels then hold
5 x 4^3 = 320 leaves. Task B-7 comes before any tree bench.

**2. Core-seconds, assuming B-7 (E).** The specification's example shape, K = 8 and arity 16:
188 sub-bundles, 12 merges and a root of 12 children; every slot of a circuit is proven
whatever the count.

| Part | Slots | Core-seconds |
|---|---|---|
| Sub-bundles (188 x 8 leaf slots, rate 1/2) | 1,504 | 3,910 |
| Witness replay of the leaf proofs | 1,504 | 226 |
| Merges (13 x 16 slots over rate-1/2 children) | 208 | 645 |
| **System B, 96 bits** | | **about 4,800** |

This is 0.62 of E2's 7,680 and twice section 3.1's estimate. The category 1 set multiplies the
hashing rows by the query ratio (task A-5), which is nearly all of the circuit.

**3. Wall time on eight 16-core 64 GB machines shared with system A (E).** With half of the
128 cores: a sub-bundle of 8 is 21 core-seconds, about 2.5 s on a 16-core host with its replay
in parallel; 188 of them on four host-equivalents take about 120 s; the 12 merges (50
core-seconds each) about 10 s; the root 3 s: **about 130 s**, the three levels in sequence.
Two things are outside this figure: the hosts' memory is shared with system A as well, and a
K = 8 worker needs most of a host until B-7; and circuits built on the host cost a one-thread
compile per shape (30 s at K = 3, measured) and a prover setup (13 s at K = 3) once.

**4. Final proof size against 1.75 MiB (1,835,008 bytes).** The root proof itself is 275,488
bytes at rate 1/8 and 406,176 to 444,256 at rate 1/2 (M, circuits of 4 to 16 M rows; a larger
root adds a few Merkle levels per query). **The claims are the problem:** every leaf carries
246 public words to the root (1,968 bytes) and every node proof 138: for N = 1,500, 3.2 MB of
claims that the node cannot recompute and must be given. Without task C-1 a bundle above about
700 leaves does not fit. With C-1 and C-2 the root carries one claim per shape, about 10 KB.

**5. Verification against 100 ms wall on four cores.** Not met, by a wide margin, and C-1
alone does not meet it:

| What the node evaluates | One thread |
|---|---|
| The root proof (a merge of 16 slots, 66 to 105 M rows): its own wiring evaluation | 5 to 8 s (E from 79 ms per million rows) |
| Without C-1: four claims per leaf, N = 1,500 | 55 s (E from 36.5 ms per leaf, M) |
| With C-1 and C-2: one evaluation per shape. Leaf circuit and wrapper (three passes over 2^20 constraints) | 36.5 ms (M) |
| ... sub-bundle shape, K = 8 (43.8 M rows) | 3.5 s (E) |
| ... merge shape (66 to 105 M rows), once per merge level that has its own shape | 5 to 8 s each (E) |

A deferred claim costs its final verifier one evaluation of the shape's wiring polynomial,
linear in the shape, however many proofs of that shape the tree holds. The shapes here are tens
of millions of rows. Four cores divide the figures by at most four. What changes the order of
magnitude is task D-4: 95% of a leaf slot's AND rows are SHA-256 compressions (section 3.2),
about 10,000 per leaf slot, so a node circuit laid out as one compression chip with many
instances (`CircuitM4`, `frontend/src/artifact/chip.rs`, `m4-verifier`) has a wiring
polynomial the size of the chip and its call table. That was not built or measured here, and
recursion over an M4 proof does not exist at the pin. **For the lead architect:** system B
meets the node's time limit only with C-1, C-2 and D-4 all built; until then its root verifies
in seconds.

**6. B-6 from the measured sizes.** A slot that could verify either of two child shapes would
hold both verifiers (4 to 6.5 M rows each). One shape per level, the child key a constant of
the level above, is what `bundle::Merge` implements; a merge whose children have different
depths then needs slots of each child kind and a valid proof for each unused slot, which is
open (a proof of a fixed, publicly known statement per kind would serve).


### 3.6 Fourth agent (2026-11-19): stamped node circuits, batched claims, the verifier's wiring evaluation

Supersedes sections 3.4 and 3.5 and the "open" rows of 5.1 for B-5, B-6, B-7, C-1, C-2 and D-1
to D-4. The wallet leaf uses **the pin's wrapper layout** (the lead architect's decision);
salts stay 256 bits. Results: `bench/results/heavy-20261119-c.txt`, `-d.txt`, `-e.txt`.
Measurement binary: `examples/recbench.rs` modes `slot`, `slotmeta`, `stamped`, `sverify`,
`node0`, `mslot`, `node1`. All figures at the pin's 96-bit constant, 10 cores shared (load 4.5
to 7), every frontend pass on.

**Specification 0.3.2 (SPEC-109) is implemented.** `H_bundle-node` absorbs the 72-byte body
with `LE32(proofs)` last; BC-2 (`proofs = 1 + n`), BC-3 (six cells, `proofs_c < 2^17`), BC-4
(`proofs = 1 + sum`), BC-5 (the count is recomputed, never read from a proof). Vectors re-pinned
at `01058da`: every node digest and `bstmt` of the 12 bundle, 10 statement-differs and 4
recursion-canary vectors matches byte for byte; the 8 tree-limit vectors give the stated proof
counts and verdicts against `MAX_TREE_PROOFS` = 20,000 (a node rule; no circuit enforces it).
Mutations: `proofs_bound` and `proofs_sum` each off alone accept an input the circuit refuses
(`tests/bundle_statement.rs`, 6 tests).

#### 3.6.1 B-7: one compiled slot, stamped K times (`src/stamp.rs`)

A node circuit is a small main circuit and `K` copies of one slot circuit (the verifier of a
leaf proof or of a child proof). The slot is built and compiled once; its constraint system is
copied `K` times at power-of-two offsets (words and, per operation, rows), and main reads the
slots' public words through links (one word, two names). The result is an ordinary Binius64
constraint system: the pinned prover and verifier run on it unchanged
(`tests/stamp.rs`: holds exactly when the parts hold; a link is one word; proves and verifies).

| Process | Peak memory footprint (`/usr/bin/time -l`) |
|---|---|
| Slot compile, once per circuit shape: the leaf verifier in the pin's layout, 17,941,799 gates | **13,839 MB: over the 12 GB limit of this machine** (resident 9,680 MB; run once, before its footprint was known; not repeated) |
| Slot compile: the level-1 slot (verifier of a level-0 proof made at rate 1/8), 9,883,995 gates | 8,425 MB |
| Prover-only worker, sub-bundle without batching, K = 1 / K = 2 (rate 1/2) | 4,157 MB / 8,252 MB |
| Prover-only worker, level-0 node with batching (holds the leaf key's families), K = 1 / K = 2 | 5,289 MB / 9,614 MB |
| Level-1 node, one slot, with the level-0 wiring family (65 M terms) and both verifier tables | 6,999 MB |

**Scaling law (M, two points each).** A prover-only worker needs **about 1.0 + 4.3 K GB** for a
level-0 node of `K` leaf slots (4.1 K without batching). A 64 GB host proves **K = 8 in about
35 GB** and up to K = 14. Where the 4.3 GB per slot goes (K = 1, resident, by stage): the
constraint system 1.5 GB (250 bytes per row as vectors of vectors), the prover's key collection
1.1 to 1.5 GB, proving 0.9 to 1.0 GB. The verifier's wiring matrix (1.7 GB per slot) is no
longer built in a prover (VENDOR.md change 14). Before: about 1 + 9 to 11 K GB, K = 5 at most.

The slot's witness needs the slot `Circuit` (evaluation form), which the frontend cannot
serialize: a host builds each slot shape once at start (the compile above, one thread, 6 to 10
s) and then serves witnesses (0.14 s per leaf, one thread). Open: a serializable evaluation
form (L-3, L-6), which would remove the compile from hosts; a compact constraint-system
representation (the 1.5 GB per slot is the same data K times).

**The slot is 0.95% over a power of two.** The pin-layout leaf verifier has 4,234,518 AND
rows (2^22 = 4,194,304), 791,872 BMUL, 1,005,565 ZERO, 6.36 M words. Slots are spaced 2^23 AND
rows apart, so a node of K slots has an AND domain of `K * 2^23` rows where `K * 2^22` would do
if the slot lost 40,214 rows; and at K = 8 the true count (33.9 M) is itself above 2^25.
Task **B-9**: bring the leaf slot under 2^22 AND rows (fold arities chosen for rows, section
3.2's levers; not the salts), or choose K = 7 or 15 per level; done when a K = 8 node has a
2^25-row AND domain and its prove time is measured.

#### 3.6.2 C-1, C-2: one claim per shape, whatever the tree (`src/batch.rs`, `src/node.rs`)

Every deferred claim is `sum over o of u_o * S~_o(z) = v` for fixed public bit vectors `S_o`
(a Binius64 wiring matrix: one vector; a wrapper segment: three, weighted `1, lambda,
lambda^2`). `K` claims of one shape are reduced in circuit to one by a sumcheck over the random
combination, drawn from an in-circuit transcript that has absorbed every incoming claim; the
reduced claim has the form of the incoming ones, so the level above batches it again.
`batch::reduce` is written once over the channel trait and is the gadget, the witness replay
and the native reference. The prover never expands a vector: per 12-bit chunk of the point one
pass over the set bits.

Tests (`tests/batch.rs`, `tests/node_main.rs`, run): the families equal the polynomials the
pinned verifiers evaluate; 1, 2, 5 and 16 true claims reduce to a true claim; one false claim
among them is refused, in the native run and as an unsatisfied circuit; main's public input has
the same length at capacities 1, 2 and 5.

**Public input of every level: `[D | one claim per shape below]`.**

| Proof (M) | Proof bytes | Public words | Public bytes |
|---|---|---|---|
| Level 0 (sub-bundle), K = 1, rate 1/2 | 406,224 | 340 | 2,720 |
| Level 0, K = 2, rate 1/2 | 444,256 | 340 | 2,720 |
| Level 0, K = 1, rate 1/8 | 275,536 | 340 | 2,720 |
| Level 1 (merge or lift) over one level-0 proof, rate 1/8 | 275,488 | 480 | 3,840 |
| Before (section 3.3): K = 1, 2, 3 | 406,176 to 444,256 | 250, 496, 742 | 2,000 per leaf, without bound |

**At 2^14 leaves (E from the law).** The root is a level-3 node: 4 + 336 (four leaf claims)
+ 140 + about 2 x 150 (one wiring claim per level below) = about 780 words, **6.3 KB**,
whatever the number of leaves; the root proof itself is 275 KB at rate 1/8 or about 0.45 to
0.47 MB at rate 1/2 (232 queries, 32 bytes per query per doubling of the circuit). Total under
0.5 MB against 1.75 MiB (1,835,008 bytes), independent of N. The 700-leaf limit is gone.

Cost of batching. In circuit: main is 140,073 AND rows at K = 1 and 154,586 at K = 2 (about
14,500 per slot: hashing 128 claim elements into the batching transcript; 125,000 fixed: 161
sumcheck rounds), against 4.2 M per leaf slot. Prover: 0.30 core-seconds for the four leaf
shapes at K = 1, 0.42 at K = 2; 6.8 core-seconds per child for a level-0 wiring claim
(65 M terms) at level 1. Open (task **C-4**): the batching prover for a node shape should use
the stamped structure (one slot's terms, block factors in closed form), as the verifier
does; done when the per-child cost at level 1 is under one core-second.

Soundness entry for C-3 is in the head of `src/batch.rs`: `(K - 1 + 2 n + 2) / |F|` per
batching, `n <= 77`, in the channel's field. Not yet in the calculator.

#### 3.6.3 D-1 to D-4: what the 425 ms was, and the verifier now

**D-1 (M, `sverify 1 .. pinned`, the K = 1 sub-bundle proof, one thread):** 444.7 ms =
reduction (transcript, sumchecks) 0.4 ms + **wiring evaluation 443.6 ms** + opening (232
queries, Merkle paths, folds) 0.7 ms. The wiring evaluation reads 62.9 M operand terms at 7 ns
each: five table lookups and four field products per term, on one thread.

| Step | One thread | Four threads |
|---|---|---|
| Pinned evaluator (`WiringInfo::call_native`) | 443.6 ms | (one thread only) |
| Grouped evaluator (`src/wiring.rs`: terms grouped by row, one product and one unreduced product per term, rows split over the pool) | 105.7 ms | **30.6 ms** |
| One slot and main (`stamp::StampedWiring`): the same value from one slot's terms, for any K | 105.3 ms (K = 1), 96.2 ms (K = 2) | 32.7 ms (K = 1) |

All three return the same field element (`tests/stamp.rs` on random points and on the
hypercube; the real proofs above verify with each). Nothing in the proof system changes: the
claim is the one `IOPVerifier::verify` returns.

**A final proof, everything the node owes (M):**

| Final proof | One thread | Four threads | Parts on four threads |
|---|---|---|---|
| Level 0, K = 1 | 124.5 ms | **34.1 ms** | own wiring 25.6, four leaf claims 7.6, rest 1.0 |
| Level 0, K = 2 | 126.9 ms | 54.3 ms (load 4.5 on the machine during the run; one thread shows no growth with K) | own wiring 40.4, leaf claims 12.7 |
| Level 1 over a level-0 proof (merge, and lift) | 209.0 ms | **67.7 ms** | own wiring 24.6, four leaf claims 9.8, level-0 wiring claim 32.3 |

**By the law (E):** each merge level adds one slot shape of about 4.1 M rows (25 ms on four
threads): a level-2 root about 92 ms, **a level-3 root about 117 ms** on four threads, 360 ms
on one. So trees of depth 0 to 2 meet 100 ms wall on four cores now; a full-depth tree is
about 17% over on this machine under load. What closes it, in order of cost:

- **D-6 (new):** per level the node evaluates a slot of 4 to 6 M rows of which 95% is the
  query phase repeated 116 or 232 times. Record one query as a slot of the verifier circuit
  (the stamping of `src/stamp.rs` one level down): the wiring evaluation of a level falls from
  one leaf-verifier slot to one query and the residue (about 0.4 M rows, section 3.2's "everything
  else"), 5 to 10 ms a level on one thread. Needs the recursion crate's FRI query loop recorded
  per query (`recursion/src/channel.rs`, `merkle.rs`). Done when a level-3 root verifies under
  100 ms on four cores, measured.
- Child proofs at rate 1/8 everywhere (116 queries, 4.1 M-row slots) is already assumed above;
  a rate-1/2 child costs its parent 6.5 M rows.
- A wrap proof does not remove a claim: each shape below is still owed one evaluation. Not built.
- SHA-256 as M4 chips: **not usable at the pin.** `m4-verifier` proves each chip's constraints
  on its own committed instances and states that chip calls are unconstrained
  (`m4-verifier/src/composite.rs`, "What a composite proof does not prove"). Stamping gives the
  same wiring saving inside plain Binius64 without that gap.

The node's verifier needs, per level, one slot's constraint system and main's (1.5 GB per leaf
slot as the pin stores it; the term tables are 0.5 to 1 GB per shape). A verifying key that is
the tables alone, built once and stored, is task **D-7**; the pinned `Verifier` still holds the
`K`-fold constraint system for its row counts.

#### 3.6.4 Levels, merges and children of differing depth (`src/node.rs`)

One circuit, one verifying key, per level and mode: level 0 (sub-bundle, slots verify leaf
proofs), level `d` = 1, 2, 3 (slots verify level `d - 1` proofs; the key below is a constant of
the slot). This is B-6 decided by construction. A level-`d` slot verifies exactly one shape;
**a child whose tree is shallower is lifted**: the level circuit in lift mode proves the digest
of the child in its slot 0, recomputed from the child's six cells, as its own public digest,
unchanged. A merge's depth is `1 + max` of its children's depth *cells* (BC-3), never the level
a proof was made at, so every digest is section 15.3's. **For the lead architect (specification
note):** BC-3 says a merge "verifies the child's proof for that digest"; with lifting the proof
verified may be a level proof of the same digest, and the verifying key of a root is chosen by
the level it was proven at (0 to 3), which the bundler may raise by lifting. The node needs the
level of the root proof (two bits beside the proof, or always lift the root to level 3). A lift
costs one level proof.

| Run | State |
|---|---|
| Merge statement with six cells, lift mode, claims batched: children of differing depth cells, a merge of one and of two, a lift; refused: cells that are not the proof's digest (depth, count, proofs, content), a child of depth 3, a child of 2^17 proofs, a false carried claim, a false wiring claim, a lift of another node (`tests/node_main.rs`) | run, statement level (slots are their public words) |
| Mutation pass on the merge circuit: `child_binding`, `proofs_bound`, and the lift mode, each off alone; the gadget's own rules (depth bound, depth rule, count range, occupancy, proof sum) in `tests/bundle_statement.rs` | run |
| Real proofs: wallet leaf (zero knowledge, 283,216 bytes) -> level 0, K = 1, rate 1/8 -> level 1 as a merge of one, and as a lift; public digest equals the native `merge_digest(1, 0, [D], 3)` and `D`; all five carried claims hold natively; refused by the slot: a changed carried claim, a changed child proof; by main: a changed proof-count cell, a changed depth cell, a false wiring claim | run (`heavy-20261119-e.txt`) |
| A level-1 node of two or more slots; level 2 and level 3 (a merge of merges) as real proofs; a merge whose real children differ in depth | **not run**: each level needs its slot compiled (8.4 GB footprint, one heavy run) and one proof; the circuits are the ones above with another slot |
| Mode 1 | no leaf circuit in this repository |

Unused slots repeat a used child's proof, as before.

#### 3.6.5 The N = 1,500 model from measured values

Inputs (M): a leaf slot costs 1.9 to 2.1 core-seconds of node proving at rate 1/2 (1.88 at
K = 1, 4.08 at K = 2) and 2.73 at rate 1/8 (K = 1); witness replay 0.14 s per leaf on one
thread; batching 0.2 core-seconds per leaf slot at level 0; a level-1 slot over a rate-1/8
child 2.27 core-seconds and 6.8 core-seconds of batching per child (before C-4); memory
1.0 + 4.3 K GB per level-0 worker, about 3.5 + 3.5 A GB per merge worker (E from the one-slot
run: 7.0 GB at A = 1 including both verifier tables).

Shape: K = 8 and arity 16: 188 level-0 nodes, 12 level-1 nodes, one level-2 root (12 of 16
slots used); every slot of a circuit is proven whatever the count. Level-0 proofs at rate 1/8
(their parents' slots are then 4.1 M rows).

| Part | Slots | Core-seconds (E from M) |
|---|---|---|
| Level 0: 188 x 8 leaf slots at rate 1/8 | 1,504 | 4,100 |
| Witness replay and level-0 batching | 1,504 | 510 |
| Level 1 and 2: 13 x 16 slots | 208 | 470 |
| Batching at levels 1 and 2 (6.8 per child; under 1 after C-4) | 208 | 1,400 (about 200 after C-4) |
| **System B, 96 bits** | | **about 6,500 (5,300 after C-4)** |

Against E2's 7,680: 0.85 (0.69). The earlier 4,800 used rate-1/2 slots and committed
derivation's smaller slot (5.48 M rows against 6.03 M) and had no batching. The category 1 set
(184 queries at rate 1/8 for every layer, a 256-bit challenge field) multiplies the hashing
rows by 184/116 = 1.59: about 10,000 core-seconds (E), which is above 7,680; B-9 and D-6 do
not change proving cost, a lower leaf-slot row count does (A-5).

**Wall time on eight 16-core 64 GB hosts shared with system A (half of 128 cores, E).** A
level-0 node of 8 is 25 core-seconds, 2 s on a 16-core host; 188 of them on four
host-equivalents about 75 s plus the hosts' share of memory: a K = 8 worker is 35 GB, so one
worker per host at a time beside system A, which makes level 0 **188 x 2 s / 8 hosts = about
50 s if system A leaves 35 GB free on each host, and not otherwise**. Level 1: 12 nodes of 16
slots, 60 GB each (E) and so one per host with nothing else on it: about 15 s for the twelve;
the root 5 s. **About 70 to 95 s**, the three levels in sequence, with memory and not cores
the binding resource. Circuits are compiled once per host and shape before the bundle (6 to
10 s, one thread, up to 13.8 GB).

**Cost per transfer at small N (M/E).** One transfer: one leaf slot and a level-0 node of
capacity 1: 2.7 core-seconds, 5.3 GB, 0.4 s wall on ten cores. Eight transfers in one level-0
node of 8: 25 core-seconds, 3.1 per transfer, 35 GB. A host that only ever proves K = 8 and
has fewer transfers repeats one in the unused slots: the cost per bundle is the K = 8 cost.

#### 3.6.6 What would obstruct a 256-bit challenge field

Nothing built here fixes the field or the 96-bit level: query counts, fold shapes and claim
lengths are read from the verifier objects, and the channel's element type carries the
arithmetic. What assumes GF(2^128) by type and must change with task A-4:

- `src/wiring.rs`, `src/stamp.rs`, `src/batch.rs`: tables and points are `B128`
  (`binius_verifier::config::B128`), and `eq(a, b) = 1 + a + b` and the unreduced
  `WideMul` accumulation are characteristic-2 identities that hold in the extension; the
  types become the extension's. No algorithm changes.
- `src/node.rs`: a claim element travels as **two 64-bit public words** (`elem_of_words`,
  `words_of_elem`, `SymbolicElem::wires(lo, hi)`): four words in a 256-bit field. Public input
  per claim doubles (6.3 KB to about 12.6 KB at the root); the claim layout numbers come from
  `ZkSlot::claim_layout` and `GroupSpec` and need no other change.
- The recursion crate's in-circuit field arithmetic (`SymbolicElem`: one GHASH product is
  BMUL rows) is task A-6; batching adds about `K n` products per shape, negligible beside the
  verifier's own.
- The wiring address is 22 + log words + log rows bits (up to 77 here) in a `u128`
  (VENDOR.md change 1): independent of the field.
- Batching soundness is `(K + 2 n + 1) / |F|` per shape per node: 2^-120 in GF(2^128), which
  with 20,000 proofs fails the tree target exactly as the calculator says of every other
  round; in the 256-bit field 2^-248.

#### 3.6.7 State of the tasks after the fourth agent

| Task | State |
|---|---|
| B-5, B-6 | done at the statement level and as real proofs for level 0 and level 1 with one slot; levels 2 and 3 and several real children not run (section 3.6.4) |
| B-7 | done: 1.0 + 4.3 K GB, K = 8 in 35 GB (E from K = 1, 2). Open: slot compile footprint 13.8 GB for the pin-layout leaf verifier (a host has it; this machine's heavy slot does not); serializable evaluation form |
| B-8 | not run |
| B-9 (new) | open: leaf slot 0.95% above 2^22 AND rows |
| C-1, C-2 | done and measured |
| C-3 | the bound is written (`src/batch.rs`); not in the calculator |
| C-4 (new) | open: batching prover that uses the stamped structure |
| D-1, D-2, D-3 | done: 34 ms (level 0) and 68 ms (level 1) on four threads |
| D-4 | by stamping instead of M4 chips (M4's chip calls are unconstrained at the pin) |
| D-5 | not started (the leaf route) |
| D-6, D-7 (new) | open: the query as a slot; a stored verifying key of tables |
| A-1 to A-6, L-n | next agent |

## 4. (c) Batching of deferred wiring claims

Built upstream (S): one deferred claim per verified child is put on public wires and whoever
verifies the outer proof owes one native evaluation of the child's wiring polynomial, linear in
the child circuit (`check_deferred`, `recursion/src/circuit.rs:267`; `verify_outer`, `:326`).
Upstream states that closing a tower of such claims is not shipped. Measured by the evaluation:
11 ms for a 54,000-row child; in-circuit discharge costs about 79 rows per child constraint.

| # | Task | Files | Done when |
|---|---|---|---|
| C-1 | Same-shape batching: the k claims `W(r_i) = v_i` on one wiring polynomial (k leaves of one mode in a sub-bundle; k children of one level in a merge) are reduced in circuit to one claim `W(r*) = v*` by a sumcheck over the random combination, with challenges from the in-circuit transcript after all k claims are bound | `recursion/src/circuit.rs`, new `recursion/src/batch.rs`, `src/bundle.rs`, `src/merge.rs` | one deferred claim per shape leaves a node whatever k is; tampering with any of the k claims leaves the circuit unsatisfied |
| C-2 | Carrying claims up: a node's public input gains one deferred claim per shape below it (leaf mode 0, leaf mode 1, sub-bundle, merge levels); a merge batches its children's carried claims of each shape with its own by C-1 | `src/merge.rs`, specification note for the lead architect (the node digest's cells are fixed by §15; the claims travel beside the digest and are bound by the transcript) | the root proof carries at most one claim per shape; the count is a constant of the tree shape |
| C-3 | Soundness entry for the batching sumcheck and for deferred evaluation in the tree model (the claim is checked natively only at the root) | `yugen-proofs/soundness`, `docs/` | the calculator's tree figure includes it |

## 5. (d) Node verification under 100 ms wall on four cores

Measured: the transparent leaf verifies in 15 ms and the zero-knowledge leaf in 117 to 119 ms
(M, one thread, wallet statement), nearly all of the latter in the wrapper's verifier and the
wiring evaluation; the evaluation measured 132 to 139 ms for a 2.0 M-row layer proof, 99.7% of
it the wiring evaluation, which is linear in the circuit verified.

| # | Task | Files | Done when |
|---|---|---|---|
| D-1 | Profile of the root verifier by phase at the root's real size | `bench/`, tracing spans already in `verifier/` | a table: transcript and Merkle, sumcheck arithmetic, wiring evaluation, per thread count |
| D-2 | Wiring evaluation in parallel: the sparse evaluation split by chunks of the index table over four threads; the 128-bit index kept in two 64-bit halves so that the common case stays in 64-bit arithmetic | `math/src/multilinear/sparse.rs`, `verifier/src/protocols/shift/wiring.rs` | root wiring evaluation under 40 ms on four cores at the root's size, or the measured figure |
| D-3 | After C-2 the node owes one evaluation per shape (at most six): evaluate them in parallel; precompute per shape whatever does not depend on the point | `src/` node verifier, `verifier/src/protocols/shift/` | all deferred evaluations together within the budget D-1 leaves |
| D-4 | If D-2 and D-3 do not reach 100 ms: lay each layer circuit out as repeated chips (the SHA-256 compression and the field multiplication as M4 chips) so that the wiring polynomial is a small table times a selector and its evaluation is sublinear | `frontend/src/artifact/chip.rs`, `m4-verifier/`, `recursion/` | root verification under 100 ms wall on four cores on the reference machine, or the measured figure and thread count given to the lead architect for E2 |
| D-5 | Leaf route: a leaf transfer submitted on its own is verified by the node as a zero-knowledge proof (117 ms measured on one thread at 96 bits); the same parallel wiring evaluation and a parallel wrapper verifier | `verifier/src/zk_config.rs`, `spartan-verifier/` | leaf verification on four cores measured against the same 100 ms |

## 5.1 State of the tasks (2026-11-19, third agent)

| Task | State |
|---|---|
| B-1, B-2 | done for the wallet leaf: the circuit compiles, proves and refuses (section 3.2) |
| B-1a | found: the fused compile needs about 8 GB per leaf slot; it runs in the heavy slot. Not reduced in the frontend |
| B-1b | done both ways: the hazard is removed in the wrapper's builder (change 8 a), committed derivation is built and measured (change 8 b), the pin's layout is kept for comparison; the lead architect chooses the layout (section 3.2) |
| B-1c | done (change 11) |
| B-1d | done at K = 1; K = 2 and 3 ran with part of their memory compressed by the operating system (section 3.4) |
| B-3, B-4 | built and tested: the statement against every vector, the sub-bundle circuit with real leaves at K = 1 to 3 (section 3.3). Mode 1 has no leaf circuit in this repository: the statement gadgets are tested in mode 1, the sub-bundle circuit is mode 0 |
| B-5 | the merge statement (BC-3, BC-4) is built and tested on every vector; the merge circuit is built for children of one shape and run over one real sub-bundle proof (section 3.3). Open: a slot kind per child shape for merges with children of different depths; merges of merges were not run |
| B-6 | open; the measured sizes say one shape per level (section 3.5) |
| B-7 | open and now the binding constraint: section 3.4 |
| B-8 | not run: no machine here can |
| C-1 to C-3 | not started. A zero-knowledge leaf exports four claims (246 words). Without C-1 the root's public input and verification grow with the number of leaves (section 3.5) |
| D-1 to D-5 | not started; measured inputs in section 3.5. D-4 (chips) is the one that decides the 100 ms limit |
| A-1 to A-7 | A-7 decided by the lead architect (256 bits). A-1 to A-6 not started (next agent). Nothing added here fixes the 96-bit level: the query count and the fold shape are read from the leaf's `ZKVerifier` |
| L-2 to L-6 | not started (next agent); committed derivation raises the leaf prover's memory (section 3.2) |

## 6. Order

A-2 and A-3 (figures) and B-1 (the unshipped verifier) come first: they decide the adopted
set and the per-leaf rows. A-1, A-4 to A-6 follow A-2. C-1 before B-5. D-1 as soon as B-3 gives
a root of real size.

## 7. Sixth agent (2026-11-19): W-1, the stamped batching prover, mode 1, wallet memory

At the pin's row, default build. The machine's load was 50 to 130 from other teams for the
whole run, so **no timing below is a measurement** unless it says so; counts, sizes and memory
footprints do not depend on load. `bench/w1-20261119.sh` runs every timing and every node proof
named here when load allows (section 7.6).

### 7.1 W-1: public transpositions computed directly (VENDOR.md change 24)

Provenance: task W-1 is from `yugen-proofs/docs/binius-extension-challenges.md` section 5.1
(Original, the Ycash developers, 2026); the builder hook is VENDOR.md change 11. Built here for
the three frontend builders and the recursion crate's instance generator.

In the pin's wrapper layout a bit transposition whose inputs are all public wires is computed
by the builder (the field's transposition); its outputs are `degree` derived wires, and no
hint, product or assertion is emitted. A transposition with a private input runs the gadget.

| Wallet leaf, zero knowledge, rate 1/8, pin's row | Before | After (M) |
|---|---|---|
| Wrapper multiplication constraints | 524,288 (2^19) | **131,072 (2^17)** |
| Wrapper public segment; derived wires in it | 2^20; 594,439 | **2^11; 134** |
| Precommit; private wires | 503; 98,354 | 503; 98,354 |
| Proof | 283,216 B | **283,152 B** |
| Peak footprint of the whole process (builder, setup, one proof, verify) | 1,274 MB | **807 MB** |
| The same with vendored changes 20 to 23 merged (`leafbench prove 3 zkpub 1`, builder in the process) | | **656 MB** |
| Verify | 136 to 158 ms, one thread | 29 ms in one run on all threads at load 126: not a measurement; to be measured |
| Prove | 0.370 / 0.215 / 0.172 s on 1 / 4 / 10 threads | not measured |

| Leaf-verifier slot (C, `recbench census 3 pub`, gates before compiler passes) | Before | After |
|---|---|---|
| AND-row gates | 4.32 M | **3,121,316** |
| BMUL-row gates | 1.08 M | **516,389** |
| Fold arities; log length of the opening | `[4, 4, 3, 3]` | `[4, 4, 3]`; 22 |
| Footprint of recording | 3.66 GB resident | 1,733 MB footprint |
| Compiled rows | 4,234,518 AND, 791,872 BMUL | **not compiled** (heavy slot refused: load) |

**B-9 follows from W-1 at the census level.** Compiled AND rows were 0.98 of the census before
the change; the same ratio gives about 3.06 M, 27% under 2^22. Acceptance of B-9 (a K = 8 node
with a 2^25-row AND domain, prove time measured) is open until the slot is compiled: step 3 of
the script. The compile's footprint (13.8 GB before, 0.77 GB a million gates) is expected at
about 8 GB for the 10.5 M gates recorded now (E), inside the heavy slot.

Tests (run): `a_public_transposition_is_computed_directly` (new, `spartan-prover`: one public
and one private transposition in one circuit; no constraint and no private wire for the public
one; the witness generator satisfies the system; the instance generator reproduces the witness's
public segment; a wrong value is refused); upstream's `test_square_transpose_wires` now feeds
private wires (on public wires the gadget it tests no longer runs: the test was failing for
that reason, and its assertions are unchanged); vendored `spartan-frontend` (27), `spartan-prover`
(5), recursion library (36) and `zk_recursion` (1), `prove_verify.rs` (17); this repository's
`wallet_prove`, `wallet_vectors`, `wallet_mode1_vectors`, `transcript_binding`, `zk_statistics`.
After the merge with the wallet-memory branch (vendored changes 20 to 23) the same sets ran
again with `spartan-verifier` (19) and `verifier` (11) library tests, `wallet_key` and
`wallet_witness_gen`: `bench/results/tests-20261119-w1.txt`, `tests-20261119-w1-merge.txt`.
Not run: `zk_pad_rank`, the `cat1` build (the document expects at most 2^19 constraints
there), and the wallet leaf through the compiled slot circuit (`zk_recursion_leaf`, heavy slot).

The statement identifier's layout byte is 3 for this wrapper (`src/prove.rs`); 1 is retired,
so a proof made before the change is under another identifier. Every stored proof, slot and
node file under `target/slot` and `target/nodes` predates the change and is not valid input.

### 7.2 C-4: the batching prover reads one slot's terms (`batch::Stamped`, `stamp::Layout::family`)

Provenance: Original (the Ycash developers, 2026), on the stamped systems of section 3.6.1.

The wiring vector of a stamped system repeats one slot's set bits `K` times: copy `c` of index
`i` is `i | c << f` for the word-block field and the row-block field of its operation. A
`Family` now carries such groups. For a group the prover's pass over the terms uses eq tensors
with the copy bits left out; the copies enter as a factor that does not depend on the term
(`sum over c < K` of the eq factors of the bits of `c`, at the bound challenges or at the
claim's point), and where the current chunk holds copy bits the marginal is spread over them
after the pass. Cost per chunk: one slot's terms, whatever `K`; before, `K` times that.
`Family::evaluate` has the same form. `K` need not be a power of two.

Test (`tests/stamp.rs`, `the_stamped_batching_family_is_the_wiring_of_the_whole`): for
`K` = 1, 2, 3, 4, 7, 16 the family equals the pinned evaluator on random and hypercube points;
1 and 3 claims reduce to a claim that holds on the expanded family and under the pinned
evaluator; the same transcript with the expanded family's prover returns the same claim; a
false claim is refused. Result: section 7.6. **Not measured:** core-seconds per child at
level 1 (acceptance: under one); `recbench node1` uses the stamped family and, with
`expanded`, the old one, for the comparison.

Note on section 3.6.5: its 6.8 core-seconds a child was measured over a K = 1 child. The
expanded family of a K = 8 child has eight times the terms, so the "1,400" of that table was
low by up to that factor; with C-4 the cost is one slot's terms for any K.

### 7.3 Mode 1 and wallet memory

- **Mode 1** (L-7): `docs/mode1.md`. `wallet/mode1` is its own circuit (`src/statement1.rs`):
  91,966 AND rows, 93,044 committed words, within 2^17; every mode-1 vector, negatives, 18
  mutation groups, mixed modes unsatisfiable in the node statements (`tests/node_mode1.rs`).
  Times and memory not measured (task M-0 there).
- **Wallet memory** (L-2, L-3, L-6, D-7): `docs/wallet-memory.md` (merged). A stored prover key bound to the statement identifier, one shared
  constraint system, witness generation from a stored evaluation form: 554 MB in process after
  two proofs before W-1, against 512 MB. W-1 removes a further part (the wrapper's public
  segment and three quarters of its constraints); the figure after both is not measured.

### 7.4 D-6, the query as a slot: design (not built)

Provenance: Original (the Ycash developers, 2026). Nothing below is built or measured.

1. **Shape.** A verifier slot becomes `residue + q` copies of one *query* circuit (the Merkle
   openings and folds of one FRI query), itself stamped `K` times in a node: two levels of
   `src/stamp.rs`. After W-1 a query is about 25,600 AND-row gates (C: 3.12 M less the
   terminal codeword and the rest, over 116), under 2^15, so a slot is
   `116 x 2^15 + residue` = about 3.95 M AND rows, under 2^22: D-6 does not undo B-9.
2. **Shared words.** A query reads words every query shares (the Merkle cap layers, the fold
   challenges, the terminal codeword, about 4,200 words). `stamp::Layout` gets a third kind of
   slot word beside private and constant: *shared*, at one address of main's block for every
   copy. Its terms are a third table per operation with factor
   `G_t = sum over k of eq(r_x high, k)`, as constants have now.
3. **Nested evaluation.** `StampedWiring` takes a slot evaluator in place of two `TermTable`s:
   the slot's own stamped form. A level then costs one query's terms and the residue's (about
   0.3 M rows) in place of 3 M rows.
4. **Recording.** The FRI query phase verifies oracle by oracle over all queries
   (`iop/src/fri/verify.rs`, `FRIQueryVerifier::verify`). Recording one query needs a second
   `FRIQueryVerifier` over a fresh builder whose commitments, challenges and index are inout
   wires, run with one query; the residue's channel allocates each query's claim as a linked
   word in place of opening it. The witness replay fills `q` query fillers.
5. **Proof order.** With the pin's order (per oracle, then per query) the replay must route
   item `i` of each batched opening to filler `i`; ordering the proof per query (all cap
   layers first) makes each query a contiguous stretch of the tape and is the simpler build.
   It changes prover and verifier together, not the proof's size or any challenge.
6. **Compile memory.** The compile holds the residue and one query, not the slot: the 8 to 14
   GB compile of every level becomes a few hundred MB, which also removes the heavy slot from
   levels 2 and 3.
7. Done when a level-3 final proof verifies under 100 ms wall on four cores, measured.

After W-1 the estimate of section 3.6.3 changes without D-6: own wiring scales with the slot
(3.06 M against 4.23 M AND rows) and the leaf's wrapper claims are over 2^17 constraints, not
2^19. By the law of 3.6.3 (E): level 0 about 26 ms, each level about 18 ms more, **level 3
about 85 ms on four threads**. To be measured (steps 4 and 6 of the script give levels 0 and 1).

### 7.5 The N = 1,500 model at the pin's row

Items 3 and 4 of this agent's list (level-1 nodes of two slots, levels 2 and 3, mixed depths;
B-9 and C-4 timings) did not run, so there is **no restatement from measured values**. From
section 3.6.5's measured inputs and this section's counts (E): level 0 scales with the slot's
rows, `4,100 x 3.06 / 4.23` = about 3,000 core-seconds; replay and level-0 batching about 400;
levels 1 and 2 unchanged at 470 (their slots verify node proofs, which W-1 does not change);
batching at levels 1 and 2 at one slot's terms a child, 208 children at under 7 core-seconds
each without the factor K: at most 1,400, and about 200 if C-4 meets its acceptance. **About
5,300 (4,100 if C-4 meets it) against the 6,500 (5,300) of section 3.6.5; against E2's 7,680:
0.69 (0.53).** K = 8 nodes have a 2^25-row AND domain where they had 2^26 (not in the estimate:
the prover's cost of the padded domain was not separated). Worker memory: about `1.0 + 3.1 K`
GB a leaf slot (E, by rows).

For category 1 (the lead architect's question): the slot is hashing, and W-1 removes the part
that was not (27% of the pin's slot: the public vector and its trees). What remains a query is
two salted round-oracle paths and three fold paths; D-6 does not reduce proving cost. The
measurements here suggest two levers that are not in the mixed-form document: (i) the level-0
slot's cost per leaf falls if a level-0 node verifies leaves at a lower-rate, fewer-query row
than the node rows above it only where the calculator allows, which it does not at unique
decoding; (ii) a wider Merkle cap for the two zero-knowledge round oracles of a leaf (their
depth is 20 to 23 with a 2-element leaf: each query pays about 13 to 16 compressions a path
above the cap of 7) traded against cap bytes in the 633 KB leaf, which the row-objective
search of section 3.2 never ran. Neither is measured.

### 7.6 Stop note (kept current; last update by the twentieth agent, 2026-11-20, section 20)

**Twenty-first agent (section 21), read first:** P1 to P4 specified (21.1) and tested on the
statement parts (`src/bvirt.rs`, `tests/bvirt.rs`, 6 of 6). **An arity-2 node closes on one shape
at 2^24 (1/8) and 2^23 (1/4); it fits 12 GiB only at 1/4 (12.35 GiB peak), at 1/8 it peaks 14.3 GB**
(21.2; chain to a verified level-2 root in `wt/s045/target/v4`, untimed). Option (c) needs no
re-certification (limit +22,850 k_q a node; 21.3) but is not built. Critical path about 60 to 72 s
(E, 21.4). Next: (1) a timed `v4` run at low load; (2) Internal/Top in `NodeMain`; (3) (c) as one
more sumcheck on one shape; (4) the 0.4 leaf move. Work in `wt/s045` branch `agg`. Nothing left running.


**Twentieth agent (section 20), read first:** suites at `ed14384` all pass (20.1). The wallet
circuit at 0.4.5 is built beside the 0.3.2 one (`statement04`, T1, 44 public words) and passes
0.4.5's statement and precheck vectors; its leaf is 2^18 AND but not doubled (763,120 B, 0.49 s,
1.45 GB; 20.2). N = 1,500 restated at 14,210 to 15,270 core-seconds with **669** claims (659 was an
error, 20.3 c). **Capacity above 1 does not close on the one merge shape at either rate, and
capacity 4 with arity-4 merges does not fit 12 GiB in any shape (20.3)**: the S 4 / M 4 tree is
not buildable here; capacity 6 and fan-in 6 or 7 neither. Programmed transcript in (VENDOR.md
change 48, 20.4); SB-1, SB-2 not built. Next: (1) move the node and bundle circuits to the 0.4
leaf (44 words) and measure the 0.4 leaf slot; (2) SB-1, SB-2 on the hook; (3) T1b; (4) a tree
shape that fits (capacity 1, or two shapes with arity 2). D-6 at load 4.76: level 3 **100.8 ms**, depth 5 about 146 ms (E; 20.5). Nothing of this agent is left running.


**Nineteenth agent (section 19), read first:** the timed chain ran at load 5 to 8 (19.1): N =
1,500 is **14,200 to 15,240 core-seconds** at capacity 1, rate 1/8 (measured); D-6 at 151.6 ms
is load-confounded and open. SB-3 met, SB-5 in part, SB-1 and SB-2 not built (19.2). The vendored
root test is traced and fixed (19.3, change 47). Fan-in 8 does not fit (19.4) after a fix to
`stamp::with_pad` that made capacity above 1 plannable at all. 0.4.4's list is 19.5. Cargo
writes to `~/.cargo/shared-target` (global config): copy binaries from there, not `target/`.
Next: (1) SB-1, SB-2 (a programmed-transcript hook in the vendored ZK prover); (2) D-6 at load
under 5; (3) capacity 2 to 4 on the one merge shape, now plannable (K0 = A = 4: the merge whole
against the level-0 whole), for the 8,750 configuration; (4) the default-build and `cat1t,blake3`
suites after this section's commit. Nothing of this agent is left running.


**Eighteenth agent (section 18), read first:** 18.1 explains the N = 1,500 jump; the P-sh code
referee's MINOR-1 to MINOR-3, NOTE-1, NOTE-2 are met (`710f63e`: features `differential` and
`test-switches`, enabled for tests and examples by the package's self dev-dependency); RT-B2
to RT-B4, RT-B8, RT-B9 and the full slot run are under `tests/` (18.3); the timed chain at low
load and the rate-1/4 chain (`target/u4`) are 18.2 and 18.4. Background runs of this agent:
`target/logs/timed-low-load.sh` (log `target/logs/timed-low-load.log`, results
`bench/results/u-timed-20261120-q.txt`), the chain `bench/u-chain-20261120-p.sh` with
`DIR=target/u4 RATE=2` (log `target/logs/u4-chain.log`), the suites into
`bench/results/tests-20261120-q.txt`; stop any with `pkill -f <script name>`. Their state at
hand-over is in 18.2. **Next, in order:** (1) HVZK referee H-3: SB-1 `simulate_b_leaf`, SB-2,
SB-3's `alpha_i` and control, SB-5 (`yugen-proofs/docs/zk-composition.md` 5.2; SB-4 and SB-3's
(H-DC) and `n_x` are done, 18.6, 18.8); (2) the timed chain at a load under 5 on `target/u7`
(18.2), then N = 1,500 restated from it; (3) the default-build suite after `4deb2d2`
(`wallet_key` was fixed after the run of 18.9 began); (4) capacity or fan-in 8 within 12 GiB.
`target/u2`, `u1`, `q7`, `u4`, `u5`, `u6` are framing version 2 and verify only under
`recbench-c1-framing2` / `recbench-j` (built before `fea8c91`). The text below is the sixteenth and seventeenth agents'.


Done by the sixteenth agent (section 17): merge slots in groups of five (the level-3 whole of
the four-shape chain is 3,743,067 AND, inside 2^22); the nine test binaries take the build's
rates; **the one merge shape built: one merge circuit and key for levels 1 to 3, a level-3
root proven and verified by a final verifier that reads two shapes** (`target/u2`);
**parallel-round batching (P-sh) is the node's step** (`src/pbatch.rs`; C-1 to C-8 met with
the reading of C-7 stated in 17.3; RT-1 to RT-6 and PB-T1 to PB-T8 pass); **task T-1
reported** (`docs/t1-hash-queries.md`; no measured `k_q` above the calculator's); **D-6
measured at 107.6 ms** for a level-3 root (47.7 ms for a level-0 root); the chain timed
(17.6); proof bytes (17.7). Earlier state: sections 16, 15, 14, 13. Next, in order:

0. **Lead decisions of 17.8** (C-7's reading; D-6 restated; `k_q` in `params.rs` at the
   calculator's revision 10.1; the identifier's hash-suite text and key-digest prefixes).
1. **`src/pbatch.rs` is to be refereed** (new code; the verdict so far covers the design).
   The conditions are named in comments where they are enforced; the tests are
   `tests/pbatch.rs` and `tests/pbatch_toy.rs`.
2. The node at rate 1/4 (235 queries) and the candidate rows on the one merge shape
   (`bench/u-chain-20261120-p.sh` with `RATE=2`, a new `DIR`: `leaf plan node0 .. final3`),
   their proof bytes and timings; a merge node with children of both kinds in one node
   (capacity above 1); capacity or fan-in 8 within 12 GiB (not started; 16.11 has the
   footprints to capacity 3).
3. The chain timed again at a load under 5 for the N = 1,500 model (17.6 was taken at a load
   of 6 to 8 and is not comparable with 13.6): `bench/u-timed-20261120-p.sh`.
4. Findings of 17.4 for the calculator's maintainers; the wrapper in the Frobenius form with the
   wallet circuit's move (planned, lead decision); wallet memory d to f. Not this team's.
5. Housekeeping: `target/release/examples/recbench-c1` is a copy of the `cat1t,blake3` build
   at `d56a05e` plus the final verifier's leaf shape (a `cargo test` with other features
   replaces `recbench` itself). `target/u2` holds the chain of section 17 (parallel batching;
   its `ug1` to `ug3` are the proofs of the timed run), `target/u1` the same chain with the
   sequential step (its file `sequential` marks it; `recbench ucross` needs it), `target/q7`
   the four-shape chain in groups of five. `target/q6`, `q4` are the fifteenth agent's (four
   shapes, groups of two) and verify under the binary of `449cd85` only. `target/cj8` and
   `target/cj16` are stray symbolic links, left as found.
6. Suites at hand-over: the table of 17.9.
7. Seventeenth agent (2026-11-20, 17.9 and 17.10): the suites read (all pass); referee R-2,
   R-3 done; review G-1 in part and G-2 done (`src/uroot.rs`, `tests/uroot.rs`); G-3 justified,
   not built. Next for a successor: RT-B2 to RT-B4, RT-B8, RT-B9 under `tests/` (they need a
   recorded merge slot at a small shape: a `stamp::Pad` for a toy node system); the timed run
   of item 3 at a load under 5 (the machine stayed at 8 to 15 through this agent's run, so
   17.6 stands); then items 2 and 4.
7. No process of this run is left running (checked with `ps`).

## 8. Seventh agent (2026-11-19): measurements after W-1, the audit's corrections, form T

Raw results: `bench/results/w1-20261119.txt`, `formt-20261119.txt`, `tests-20261119-formt.txt`.
Marks: **M** measured here (through the heavy slot or under the guard, 1-minute load 5 to 9),
**C** counted, **E** estimate.

### 8.1 W-1 measured at the pin's row (script `bench/w1-20261119.sh`, all six steps ran)

| Wallet leaf, zero knowledge, rate 1/8, pin's row, after changes 24 to 27 (M) | |
|---|---|
| Prove, 1 / 4 / 10 threads (median of 5) | 0.262 / 0.115 / 0.093 s (before W-1: 0.370 / 0.215 / 0.172) |
| Verify | 24 ms (before: 136 to 158 ms) |
| Proof | 283,152 B |
| Peak memory footprint of the whole process | 651 to 660 MB |

| Recursion at the pin's row (M) | |
|---|---|
| Leaf-verifier slot, compiled | **3,106,402 AND, 516,355 BMUL, 9,269,075 ZERO rows** (before: 4,234,518 AND, 791,872 BMUL); compile footprint 3.86 GB (before 13.8 GB) |
| Level-0 node, 1 slot: prove | 3.24 / 3.75 / 4.88 core-seconds on 1 / 4 / 10 threads (3.66 / 1.48 / 1.11 s wall); proof 300,768 B; footprint 7.0 to 7.5 GB |
| Level-0 node, 2 slots: prove | 9.67 core-seconds on 10 threads (2.09 s wall); proof 323,568 B; **footprint 12.4 GB** (resident peak 8.5 GB) |
| Witness and the four batching sumchecks, level 0 | 0.22 to 0.33 core-seconds |
| Level-0 final proof, verify, 4 threads (1 thread) | 30.3 ms = own wiring 23.6 + four leaf claims 5.9 + rest 0.8 (105 ms) |
| Level-1 slot, compiled | 3,168,366 AND, 473,071 BMUL rows; footprint 4.73 GB |
| Level-1 node, 1 child: batching; prove | 4.81 core-seconds (stamped family), 4.89 (expanded); 5.13 core-seconds, 0.97 s wall |
| Level-1 node, 2 children: batching; prove (merge / lift) | 6.93 to 7.03 core-seconds; 12.79 / 9.68 core-seconds; **footprint 14.9 GB** |
| Level-1 final proof, verify, 4 threads (1 thread) | 56 to 62 ms (191 to 193 ms): own wiring 25 to 27, level-0 wiring claim 24 to 27, four leaf claims 6 to 7 |

B-9 is met at the compiled level: 3.11 M AND rows, 26% under 2^22. The two-slot nodes exceed
the 12 GB footprint limit (they were not killed: the guard samples resident size); they are
recorded and not to be repeated at that size on this machine. Final-proof verification by the
law of 3.6.3 with these inputs: about 30 ms a level beyond the first, so **level 3 about 120 ms
on four threads (E from M)**, not the 85 ms of 7.4: D-6 is still required for the 100 ms limit.

**The N = 1,500 model at the pin's row, restated from these values** (K = 8, arity 16 as 3.6.5:
1,504 leaf slots, 208 slots at levels 1 and 2; per-slot figures measured at one and two slots a
node, on 1 to 4 threads):

| Part | Slots | Core-seconds |
|---|---|---|
| Level 0, proving | 1,504 | 4,900 to 5,600 (3.24 to 3.75 a slot) |
| Witness and level-0 batching | 1,504 | about 350 |
| Levels 1 and 2, proving | 208 | 800 to 1,100 (3.9 to 5.1 a slot) |
| Batching at levels 1 and 2 | 208 | 700 to 1,000 (3.5 to 4.8 a child) |
| **System B** | | **6,800 to 8,000; against E2's 7,680: 0.89 to 1.05** |

This is above section 7.5's estimate (5,300): that estimate scaled 3.6.5's 2.73 core-seconds a
slot by rows, and the one-slot node measured here costs 3.24 on one thread. Whether a K = 8 node
costs less a slot than a K = 1 node (shared main circuit and padding) is not measured: the
K = 8 node needs more than 12 GB.

### 8.2 Form T as built (VENDOR.md change 27; cargo feature `cat1t`)

Tasks T-1, T-3, T-4 and T-5 of `binius-extension-challenges.md` are built; T-2, Z-1, Z-2 are not,
for the reason below; Z-3 is `docs/zero-knowledge.md` section 8.1; T-6 is stop-note item 1.

- **T-1.** `binius_field::arch::{CELL_WORDS, LOG_CELL_BITS, cell_from_words}`: with
  `challenge256` and `cell128`, a cell is two words in an element of the 256-bit field whose
  upper half is zero. The witness and the public words are packed that way (`pack_witness`,
  `pack_words_concrete`).
- **T-3.** The ring switch (trace and public input): message of `2^7` elements, point split at
  7, `r''` of 8 coordinates, `eval_rs_eq` unchanged. Tests (`tests/formt.rs`, ports of
  `ext-challenge/test_ring_switch.py`): completeness on random instances; the message is 128
  elements of 32 bytes; a false claim is refused; a message changed so that the partial
  evaluation check still passes leaves a claim the trace does not open to, both for a change
  inside the subfield and for one in a `Y beta_i` column.
- **T-4.** `gadgets::transpose_leading_rows`: the wrapper hints a 128 x 256 bit matrix for a
  message. With W-1: **2^18 constraints, 196,658 private wires (2^18)**, as section 5.1 of that
  document predicted (model: 196,608).
- **T-5.** `Row::cell_bits` (in the statement identifier, `row/v2`); `Row::cat1_mixed`. A proof
  of the all-256-bit row is under another identifier and another constraint-system layout.

**Why the first oracle's alphabet stays `K` (finding; Published statement, new observation
here).** Form T as built is exactly Construction 3.1 of Diamond and Posen, ePrint 2024/504, for
`GF(2) < K`: the committed packed polynomial is over `K`, the claim's point has its eighth
packing coordinate equal to 0, and the prover's message has its upper 128 entries equal to 0
(not sent). Theorem 3.5 there holds for whatever message the prover sends, so in particular for
one constrained to that form: soundness `8 / |K|` needs **no** `L`-valued oracle, no descent
lemma (Lemma 4 of the mixed-field document) and no 16-byte symbols. A committed word whose cells
have a nonzero upper half cannot be opened (its upper columns would have to evaluate to 0 at
the claim's random point); the claim proved is the one about the lower 128 bit planes. With the
alphabet `K` everywhere, every mask is sampled in `K` and rule Z holds with no code (Z-1, Z-2
not needed). What an `L`-alphabet first oracle would add: 16 bytes less in each opened leaf of
round oracle 0 (184 x 16 = 2.9 KB of a 584 KB leaf), no change in hash blocks a leaf (96 and 80
bytes are both two SHA-256 blocks), and half the prover's memory for round oracle 0. Label:
Original as far as checked (the Ycash developers, 2026; sources consulted: ePrint 2024/504
Construction 3.1 and Theorem 3.5, ePrint 2024/1571 Section 6.3); unreviewed; to be added to
review item R-1.

### 8.3 The category 1 leaf under form T (M), and the slot (E)

`bench/formt-20261119.sh`, each run through the heavy slot, load 6 to 9, median of 5, instance
`valid-shape-1`, zero knowledge, pin's wrapper layout, rate 1/8, 184 queries.

| Wallet leaf, category 1 | All 256-bit, before W-1 (2a.5) | All 256-bit with W-1 (`cat1`) | **Form T with W-1 (`cat1t`)** | Pin's row |
|---|---|---|---|---|
| Wrapper constraints; private wires | 2^21; 393,008 | 2^19; 393,008 | **2^18; 196,658** | 2^17; 98,354 |
| Proof | 633,280 B | 633,152 B | **583,680 B** | 283,152 B |
| Prove, 1 / 4 / 10 threads | 1.388 / 0.799 / 0.631 s | 1.121 / 0.528 / 0.436 s | **0.794 / 0.360 / 0.280 s** | 0.262 / 0.115 / 0.093 s |
| Verify | 649 to 733 ms | 93 to 96 ms | **72 to 77 ms** | 24 ms |
| Peak memory footprint | 3,829 MB | 1,756 to 1,764 MB | **1,095 to 1,106 MB** | 651 to 660 MB |
| Verifier challenges `k` | 182 | 178 | **176** | 171 |
| Transparent leaf, 4 threads: proof; prove; verify | 276,960 B; 0.041 s; 41.8 ms | not run | 304,224 B; 0.057 s; 41.6 ms | |

`k = 176` is the count section 4.2 of the mixed-field document predicted. The transparent
form-T leaf is larger than the all-256-bit one (twice the cells): form T is for the
zero-knowledge leaf; **node proofs should keep the all-256-bit packing** (no wrapper to shrink,
half the cells to commit), which is a per-row choice of `cell_bits` once the recursion compiles.

Tests in the `cat1t` build (run, all pass; `tests-20261119-formt.txt`): every mode-0 and mode-1
statement vector proves and verifies and every negative is refused (`wallet_vectors` 3,
`wallet_mode1_vectors` 4), `wallet_mutation`, `wallet_prove`, `transcript_binding` (every field
of the identifier, with the new cell, salt and proximity fields), `zk_statistics`, `wallet_key`,
`wallet_witness_gen`, `field256` (8), `formt` (3), `params` (6). Not run there: `zk_pad_rank`.

**Leaf-verifier slot under form T: counts are estimates until T-6** (the recursion crate does
not compile over the 256-bit field). Method: the measured pin slot after W-1 (3,106,402 AND
rows at 116 queries, hashing), times the queries, times SHA-256 blocks a query (calculator
`binius64.hash_blocks`: 120 under form T against 103 at the pin; a zero-knowledge leaf is two
blocks at both, fold cosets carry 32-byte symbols). Core-seconds: rows times the measured field
factor 1.45 (2a.5) times 3.24 to 3.75 core-seconds per 3.11 M rows (8.1).

| Row (E) | Leaf slot AND rows | Level 0, 1,504 slots | Levels 1 and 2 with batching, 208 slots | System B, N = 1,500 | Against E2 (7,680) |
|---|---|---|---|---|---|
| 184 queries (certified row) | 5.7 M | 13,000 to 15,100 | about 5,200 | **19,000 to 21,000** | 2.5 to 2.7 |
| 107 queries (candidate) | 3.3 M | 7,600 to 8,800 | about 3,000 | **11,000 to 12,400** | 1.4 to 1.6 |

BMUL rows are not estimated (four rows a field product; the product count of the form-T
verifier is not counted). The mixed-field document's 7.82 M and 4.55 M were scaled from the
slot before W-1.

### 8.4 Rows as data: salt length, cells, the candidate Johnson row

`Row` (statement identifier `row/v2`) gains `cell_bits`, `salt_bits` and `proximity_m`.

- **Salt.** 256 (default), 384, 512, 576 bits; rounded up to whole field elements. Bytes per
  opened leaf of a zero-knowledge round, and the leaf proof's growth over 256 bits
  (`2 x q x` the difference; exact, tested at the pin's field by
  `the_salt_length_is_a_parameter_of_the_layout`):

  | Salt | Pin's field: bytes a leaf; proof delta at q = 116 | 256-bit field: bytes a leaf; delta at q = 184; at q = 107 |
  |---|---|---|
  | 256 | 32; 0 | 32; 0; 0 |
  | 384 | 48; +3,712 B | 64; +11,776 B; +6,848 B |
  | 512 | 64; +7,424 B | 64; +11,776 B; +6,848 B |
  | 576 | 80; +11,136 B | 96; +23,552 B; +13,696 B |

  A leaf of a zero-knowledge round under form T is 64 bytes of symbols; with a 512-bit salt it
  is 128 bytes, which with SHA-256 padding is three blocks in place of two (C): the slot's leaf
  hashing for the two round oracles grows by half. No leaf proof was produced at a salt other
  than 256 bits (the row field is tested at the layout level and in the identifier).
- **The Johnson row: candidate, under review, not adopted.** `Level::Cat1Johnson`: 107 queries
  at rate 1/8, `m = 10`, list size 29.70, 1.4296 bits a query, selected by the cargo feature
  `johnson` on top of `cat1` or `cat1t`; `check_build` uses the regime's own bits per query and
  refuses a proximity parameter on a unique-decoding level
  (`the_johnson_row_is_107_queries_at_m_10`). Per the referee's verdict it rests on the DKT26
  route only; **184 stays the certified row**. Leaf proof at 107 queries under form T:
  **371,488 B** (M, size only: the heavy slot refused the timed run at load 12; against 583,680 B at 184 queries); wrapper 2^18 constraints as at 184.
- Category 3 is a row of data too (261 queries, unique decoding) once a 384-bit digest exists
  in the code; `check_build` refuses other digests today.

### 8.5 Build properties the list-regime lemmas assume (H7, H8, H8'), checked in the code

- **H7 (each oracle's lift level is fixed by the shape): holds.** `log_lift` is computed once,
  in `FRIParams::optimal_for_batch` (`iop/src/fri/common.rs`, "`let log_lift = reduced_log_dim -
  oracle_log_dim`"), from the round layouts, which `layout_rounds` derives from the oracle
  schedule; the schedule is produced at setup from the constraint system alone
  (`Verifier::setup_with_queries`, `ZKVerifier::setup_with_queries_and_salt`: a dry run of the
  verifier over an `OracleSetupChannel`). Nothing in a proof can change it; the verifier's
  commitment depth is asserted against it (`BaseFoldVerifierChannel::recv_round_commitment`).
- **H8 (one level per commitment): holds.** One `FRIParams` per verifier object; each commitment
  becomes one `BrakedownOracle::new(.., spec.log_lift)` (`iop/src/fri/verify.rs`,
  `FRIQueryVerifier::new_batch`). No commitment is carried from one proof to another: the
  precommit segment is committed afresh in every proof
  (`spartan-prover/src/wrapper/zk_wrapped_prover_channel.rs`, construction of the channel).
- **H8' (one batched opening per commitment): holds for every commitment of a leaf proof and of
  a node proof.** A proof has one opening: `BaseFoldVerifierChannel::finish` consumes the
  channel and calls `verify_batch_zk_basefold` once, with every relation queued by
  `verify_oracle_relation` batched by powers of `mu` into one claim and all round oracles in one
  FRI (`iop/src/basefold/channel.rs`; prover: `prove_batch_zk_basefold`).

  | Commitment | Proof | Relations queued on it | Openings |
  |---|---|---|---|
  | Round oracle 0 (precommit segment, trace) | leaf | the trace's ring-switched claim, the padded query target, the precommit segment's wrapper relation | one, batched |
  | Round oracle 1 (wrapper's private segment, mask table) | leaf | the wrapper's relations | one, batched (the same opening) |
  | Fold-round commitments | leaf, node | none (queried by the FRI) | one query phase |
  | Trace oracle (one round oracle) | node | the ring-switched claim (and the pushforward relation if IntMul rows exist: none here) | one, batched |

  No commitment is opened twice separately, so no change is needed. A node circuit verifies its
  children's openings in circuit and carries their wiring claims as public words; those are
  claims about fixed public polynomials, not openings of a commitment.

## 9. Eighth agent (2026-11-19): where the recursion cost goes, and what was taken off it

Raw results: `bench/results/anatomy-20261119.txt` (prover profile and node runs),
`merklecount-20261119.txt` (counts), `tests-20261119-blake3.txt`. Tools: `examples/csbench.rs`
with `CSBENCH_SPANS=1` (processor seconds by prover phase), `examples/merklecount.rs` (rows of
the Merkle openings of any shape, by building the gadgets), `leafbench shape`. Marks as before:
**M** measured, **C** counted, **E** estimate. **Every timing of this section was taken at a
1-minute load of 14 to 24** (other teams' builds; the heavy slot refused every run): they were
run under the 6 GB guard, which their footprints allow, and are upper values, not measurements
at rest. Ratios between two runs made minutes apart, row counts, sizes and footprints do not
depend on load. Recursion over the 256-bit field still does not compile (A-6): every category 1
figure below is a count of the Merkle part plus an estimate of the rest, or a scaling of a
pin-row measurement, and is marked so.

### 9.1 Finding: the seventh agent's node figures were taken on an unfused circuit

`recbench` sets `ZKREC_PASSES=fusion,cse` (both passes **off**) unless the variable is set, and
`bench/w1-20261119.sh` did not set it. The slot of section 8.1 (3,106,402 AND, 516,355 BMUL,
**9,269,075 ZERO rows, 12.9 M words**) is therefore the unfused circuit that section 3.2 calls
"not a circuit to prove": its ZERO domain and its committed trace are padded to 2^24 where the
fused circuit needs 2^20 to 2^23. The 3.24 to 3.75 core-seconds a slot, the 12.4 and 14.9 GB
footprints and the 6,800 to 8,000 core-seconds of section 8.1 are that circuit's. Every run of
this section sets `ZKREC_PASSES=none` (all passes on). The fused SHA-256 slot's compile is
expected at about 8 GB (E, 7.1) and needs the heavy slot: **not run**; the fused BLAKE3 slot
compiles in 4.4 GB (M).

### 9.2 Cost anatomy

**(a) Rows of the leaf-verifier slot at the pin's row (C: gate census, `recbench census 3 pub`
with `ZKREC_TRACE_MERKLE=1`; 116 queries, five trees: two salted round oracles of depth 20, fold
trees of depth 16, 12, 9; cap layer at depth 7).**

| Component | AND-row gates, SHA-256 | Share | AND-row gates, BLAKE3 |
|---|---|---|---|
| Merkle path hashing (one node a level a query, above the leaf and below the cap) | 1,836,744 | 58.8% | 818,496 (C: 168 a node) |
| Leaf hashing (salted 64-byte leaves of the round oracles; fold cosets of 256 and 128 bytes) | 776,968 | 24.9% | 233,856 |
| Cap layers (127 nodes a tree, once) | 241,300 | 7.7% | 106,800 |
| Terminal codeword (512 elements, rebuilt) | 56,260 | 1.8% | 22,704 |
| Everything else: the transcript (SHA-256 challenger), 60 bit transpositions (768 each), statement identifier, sumcheck and zerocheck verification, ring switch, fold arithmetic, the wrapper's checks, the batching inputs | 210,044 | 6.7% | 209,948 (unchanged) |
| **Slot** | **3,121,316** | | **1,391,804** |

Field arithmetic of every kind (fold arithmetic a round, sumcheck and zerocheck verification,
ring switch, the wrapper's masked check and operand claims, the public-segment sumcheck) is
**23,389 carry-less products** (0.7% of the rows, BMUL). The other BMUL-row gates are 493,000
selects: 294,640 pick the cap entry (`4 (2^L - 1)` a query a tree), 38,976 order the path
pairs, the rest serve the transcript and the transposes. The split of "everything else" between
transcript hashing and the wrapper's checks was not instrumented.

**(b) Processor seconds of the node prover by phase (M at load 16 to 19, one slot as one
transparent proof at rate 1/8, one thread; `csbench`).**

| Phase | SHA-256 slot, unfused (8.1's): 3.11 M AND, ZERO 2^24, 12.9 M words | BLAKE3 slot, fused: 1.38 M AND, ZERO 2^20, 2.65 M words |
|---|---|---|
| Commit the trace: Reed-Solomon encoding; Merkle tree | 1.52 s (51%): 0.84; 0.65 | 0.31 s (33%): 0.15; 0.15 |
| Shift reduction (every operand term of every row) | 0.90 s (30%) | 0.34 s (36%) |
| BitAnd reduction | 0.21 s (7%) | 0.15 s (16%) |
| BinMul reduction | 0.07 s (2%) | 0.06 s (6%) |
| Ring switch and opening (BaseFold sumcheck, folds, queries) | 0.30 s (10%) | 0.09 s (9%) |
| **One slot** (4 threads) | **3.00 (3.47) core-seconds; footprint 7.4 GB** | **0.94 (1.06) core-seconds; footprint 3.5 GB** |

Two thirds to four fifths of a node proof is **commitment and shift reduction, which follow the
padded number of committed words and operand terms, not the AND rows**. The cost of a slot is a
step function: it doubles when the slot's words or its AND rows cross a power of two, and a
node of `K` slots stamped at power-of-two offsets pays `K` times the padded slot. The native
Merkle hash of the node proof itself does not matter on this machine: the same fused slot
proven by a BLAKE3 build costs 1.02 to 1.03 core-seconds (SHA-256 has hardware instructions).

**(c) The category 1 slot (form T, 184 queries, six trees: round oracles of depth 20 and 21,
fold trees of depth 18, 15, 12, 10; C by `merklecount` for the Merkle part, which is 93% of the
pin's slot; E for the rest).** With the spBCS transcript and route S as specified
(`qrom-compilation.md` section 2: tagged leaves, 64-byte leaf salts, the four fold trees
salted, SHAKE256 streams):

| Component | SHA-256 (as specified) | BLAKE3 (9.3 (d)) |
|---|---|---|
| Two salted round oracles (129-byte leaves) | 2,346,940 | 1,030,848 |
| Four salted fold trees (321- and 193-byte leaves) | 3,549,584 | 1,552,016 |
| Terminal codeword (1,024 elements of 32 bytes) | 213,043 | 91,608 |
| **Merkle openings (C)** | **6,109,567 AND, 1,196,736 BMUL** | **2,674,472 AND, 1,196,736 BMUL** |
| The same without route S (32-byte salts on the round oracles only, as built today) | 5,627,555 | 2,368,296 |
| Transcript and the rest (E): the pin's 210,044; transposes at 128 x 256 (+46,000); absorption of 32-byte elements (+60,000); one SHAKE256 stream a verifier message, 176 messages at 600 AND rows a Keccak-f (+106,000), or SHA-256 counter mode, two compressions a 32-byte block (+190,000) | about 0.42 M (0.51 M) | the same |
| **Slot (E)** | **about 6.5 M AND: padded 2^23** | **about 3.1 M AND: padded 2^22** |

Route S costs the slot 0.48 M AND rows with SHA-256 (8.6%) and 0.31 M with BLAKE3; the tag byte
crosses no block boundary in any of these leaves and costs nothing. Keccak-f at 600 AND rows is
its 24 rounds of 25 products (C by structure; the gadget is `binius_circuits::keccak`, not yet
called from the recursion crate). The SHAKE256 default is cheaper in circuit than counter-mode
SHA-256 by about 84,000 AND rows a verified proof (E). **A merge slot** (verifier of a
transparent node proof: one trace tree and its fold trees, no salts) has the leaf slot's size:
1,221,485 AND fused with BLAKE3 against 1,378,147 at the pin's row (M); at 184 queries about
5.4 M (SHA-256) and 2.3 M (BLAKE3) for an assumed 2^23-cell trace (C on an assumed shape).

### 9.3 Reductions

Soundness accounting common to all: none of (b) to (i) changes a round of the protocol or a
term of the calculator. (a) changes the query row. (d) changes the hash behind the digest term
(collision and preimage of a 256-bit digest: the calculator's hash row, with BLAKE3 in place of
SHA-256 as the function modelled).

| # | Reduction | State | Gain (slot rows or core-seconds) | Proof size | Provenance |
|---|---|---|---|---|---|
| 0 | **Fusion and common-subexpression passes on for node circuits** (9.1) | measured with (d): the fused BLAKE3 slot | with (d): 3.00 to 0.94 core-seconds a slot (M, load); words 12.9 M to 2.65 M; footprint of a two-slot level-0 node 12.4 to 5.5 GB | none | the pin's passes; finding 9.1 is ours |
| d | **BLAKE3 as the proof-internal Merkle hash**, cargo feature `blake3` (VENDOR.md change 28): native suite alias, in-circuit gadgets, `Row::merkle_hash` in the identifier (`row/v3`) | **built, tested, measured at the pin's row** | 364 to 168 AND rows a compression (two nodes share a core: 336 a pair, M by test); slot 3,121,316 to 1,391,804 AND-row gates (C), 1,378,147 compiled (M); category 1: 6.1 M to 2.7 M (C) | none (32-byte digests) | Adapted: the pin's `binius_circuits::blake3` gadgets and `Blake3HashSuite`, used as the Merkle rules of the recursion gadgets (new here). BLAKE3: O'Connor, Aumasson, Neves, Wilcox-O'Hearn, BLAKE3 specification (2020), not in the reference directory; the compression function is used through the `blake3` crate and the pin's gadget, both checked against each other by test |
| a | Lower rate for the leaf proof only | counted (table below) | unique decoding: none (1/16: -0.2% with SHA-256) | 1/16: about +1% (2a.5) | the count formula is 2a.2's |
| b | Shared path prefixes | counted, not built | at most 113 of 2,208 path nodes a tree at 184 queries (5.1%), 75 of 1,391 at 107 (5.4%) in expectation, and only with a circuit whose shape depends on the indices | smaller (the native proof could share siblings) | counted here (birthday expectation `2^d (1 - (1 - 2^-d)^q)` a level) |
| b' | **Cap layer one level lower than the native rule** at 184 queries (L = 7 for 8) | counted, not built (the layer depth is `optimal_verify_layer`, one rule for prover and verifier; it becomes a row field) | BMUL 1,196,736 to 640,320 (2^21 to 2^20 padded) for +2.1% AND (SHA-256: 6.11 M to 6.24 M) | -32 bytes x 128 a tree, +32 a query a tree: +4.7 KB a tree at 184 queries | the pin's cost arithmetic (`recursion/src/merkle.rs` module text), applied to the BMUL column here |
| c | Fold arity | counted | the built arities ([3, 3, 3, 2] at 184) are within 6% of any other choice in rows: a coset element costs a quarter compression (half with 32-byte symbols), a level one | | section 3.2's finding, recounted |
| e | Batching children's query openings | not possible as stated; C-4 measured | Merkle openings of different trees share nothing. What is batched is the wiring claim (C-1, C-2). **C-4's acceptance is still not met and is now the largest single term above level 0**: 4.21 core-seconds for one child, 6.11 for two (M, fused BLAKE3 child of 39.9 M terms), against 1.24 to proving the slot | | 7.2 |
| f | The wrapper in circuit | counted | after W-1 the wrapper's own verification is inside the 6.7% residue; what it costs is the **second salted round oracle** (22.7% of the pin's slot, 19% at category 1). The circuit verifies exactly: both round commitments' openings at every query, the fold trees, the wrapper's masked check and operand claims as field arithmetic, and defers three evaluations (3.1). A leaf that exposed "a smaller transparent verification" would have to drop the wrapper's private oracle, i.e. zero knowledge. Not available | | |
| g | Node proofs without zero knowledge and in the cheaper packing | already so | node proofs are transparent, unsalted (route S asks salts of leaf proofs only) and all-256-bit (8.3) | | |
| h | Memory | measured | fused BLAKE3 nodes, footprint (M): level 0, one slot 3.43 GB, two slots **5.53 GB** (was 12.4); level 1, one child 4.83 GB, two **6.69 GB** (was 14.9); slot compiles 4.4 GB. Law (two points): about 1.3 + 2.1 K GB at level 0 | | |
| i | Slots a node | counted | a node of `2^j` slots and its main circuit overflows to the next power of two: K = 2 at 2^21 a slot has 3,616,609 AND rows in a 2^23 domain (M: 1.58 core-seconds a slot against 1.46 at K = 1). **K = 7 or 15**, main in the last block | | B-9's note, measured here |

**(a) Leaf rate (C, form T, route S, Merkle part of the slot; the leaf prover's encoding work
doubles a halving of the rate).**

| Leaf row | Queries | Status | SHA-256: AND; BMUL | BLAKE3: AND; BMUL |
|---|---|---|---|---|
| Rate 1/8, unique decoding | 184 | **certified** (2a.2) | 6,109,567; 1,196,736 | 2,674,472; 1,196,736 |
| Rate 1/16, unique decoding | 168 | certified count (2a.2: 153.31 bits) | 6,096,727; 1,099,392 | 2,667,864; 1,099,392 |
| Rate 1/32, unique decoding | 160 by the formula (0.9556 bits a query); no row in the calculator | not certified | not counted: one more level a tree offsets the 5% | |
| Rate 1/8, Johnson `m = 10` | 107 | candidate (`binius-johnson-row.md`, conditional on DKT26) | 3,773,963; 371,504 | 1,652,740; 371,504 |
| Rate 1/16, Johnson `m = 10` | 80 | candidate (the same document, section 0.4: 154.37 bits, weakest algebraic round 209.41) | 3,208,407; 281,600 | 1,403,720; 281,600 (fold arities assumed those of the 168-query shape) |

At unique decoding a lower leaf rate buys nothing (a query is worth under one bit at any rate
and each halving adds a level to every tree). The list-decoding rows are where the queries go.

### 9.4 Recursion measured with the reductions that passed (pin's row; BLAKE3, fused)

Real proofs: wallet leaf (zero knowledge, BLAKE3 trees) to level 0 to level 1, every refusal of
`recbench node0` and `node1` as before (a false carried claim, a changed proof-count cell, a
changed depth cell, a false wiring claim, a changed child proof). All under the 6 GB guard.

| Run (M, load 20 to 24, 10 threads) | Fused BLAKE3 | Section 8.1 (unfused SHA-256) |
|---|---|---|
| Leaf-verifier slot | 1,378,147 AND, 515,850 BMUL, 704,566 ZERO, 2.65 M words; compile 4.42 GB | 3,106,402; 516,355; 9,269,075; 12.9 M |
| Level-0 node, 1 slot: prove; footprint | 1.46 core-seconds; 3.43 GB | 4.88; 7.0 to 7.5 GB |
| Level-0 node, 2 slots | 3.16 core-seconds; 5.53 GB | 9.67; 12.4 GB |
| Witness and the four batching sumchecks, level 0 | 0.23 to 0.36 core-seconds; slot witness 0.02 s | 0.22 to 0.33 |
| Level-1 slot | 1,221,485 AND, 451,068 BMUL; compile 4.40 GB | 3,168,366; 473,071 |
| Level-1 node, 1 child: batching; prove; footprint | 4.21; 1.24 core-seconds; 4.83 GB | 4.81; 5.13 |
| Level-1 node, 2 children | 6.11; 2.52 core-seconds; 6.69 GB | 6.93 to 7.03; 12.79; 14.9 GB |
| Final verification, 4 threads: level 0; level 1 | 41 to 47 ms; 80 to 89 ms (at load 20: not a measurement; own wiring is 39.4 M terms against 62.8 M) | 30.3; 56 to 62 at load 6 |
| Proofs | 252,304 B (1 slot), 275,488 B (2) | 300,768; 323,568 |

**N = 1,500 at the pin's row from these values** (K = 8, arity 16; a slot at 1.0 to 1.5
core-seconds: `csbench` on 1 to 4 threads and the 10-thread node run under load):

| Part | Slots | Core-seconds |
|---|---|---|
| Level 0, proving | 1,504 | 1,500 to 2,300 |
| Witness and level-0 batching | 1,504 | about 300 |
| Levels 1 and 2, proving | 208 | about 260 |
| Batching at levels 1 and 2 (1.9 to 4.2 a child) | 208 | 400 to 870 |
| **System B, pin's row** | | **2,500 to 3,700** (section 8.1: 6,800 to 8,000) |

**Category 1 (E from the above: the slot's padded size against the pin's fused BLAKE3 slot, 2^21
AND rows and 2^22 words, times the measured field factor 1.45 of 2a.5; batching 2 to 3
core-seconds a child at the pin, scaled likewise).** Budget: E2's 7,680 less system A's 4,100 =
**3,580**.

| Row and hash | Slot, padded | Core-seconds a slot | System B, N = 1,500 | Against 3,580 |
|---|---|---|---|---|
| 184, SHA-256, spBCS and route S as specified | 2^23 AND, 2^24 words | 5.8 to 8.7 | **13,000 to 18,600** | 3.6 to 5.2 |
| 184, BLAKE3 | 2^22, 2^23 | 2.9 to 4.4 | **6,700 to 9,500** | 1.9 to 2.7 |
| 107 (candidate), SHA-256 | 2^23 (4.2 to 4.3 M AND: 1% to 3% over 2^22) | as 184 with SHA-256 unless trimmed under 2^22: then 2.9 to 4.4 | 13,000 to 18,600, or 6,700 to 9,500 | 1.9 to 5.2 |
| 107 (candidate), BLAKE3 | 2.1 M AND: at 2^21 to within 3%; cap layer at 7 and a trimmed residue put it under | 1.45 to 2.2 if under 2^21 | **3,600 to 5,000** (3,200 to 4,300 once C-4 is met) | 1.0 to 1.4 (0.9 to 1.2) |
| 80 at rate 1/16 (candidate), BLAKE3 | 1.85 M AND: under 2^21 | 1.45 to 2.2 | **3,600 to 5,000** (3,200 to 4,300 once C-4 is met) | 1.0 to 1.4 (0.9 to 1.2) |

Each total is level 0 (1,504 slots), witness and level-0 batching (about 435), levels 1 and 2
(208 slots of the row's merge slot) and their batching (5.8 to 8.7 core-seconds a child at 184
queries, half at the candidate rows; 1.45 once C-4 is met).

Earlier estimate (8.3): 19,000 to 21,000 at 184 and 11,000 to 12,400 at 107, on the unfused
SHA-256 slot. **Not measured**: any of these rows in circuit (A-6).

**What closes the rest at the certified 184-query row** (each is a build task, none is done):
(1) D-6 with query groups as the stamped unit, so that a node's domain follows the slot's real
rows and not its next power of two (3.1 M of 4.19 M: times 0.75, and the same nesting takes the
batching family from a slot's terms to a query's, which is C-4); (2) K = 7 or 15; (3) the cap
layer at 7. Together (E): about 4,600 to 6,200, still 1.3 to 1.7 times 3,580. The certified row
with either hash does not reach the budget by these means; the 107-query or the 80-query row
with BLAKE3 reaches it at the low end of the range (0.9 to 1.2 with C-4 met). That is a decision for the lead architect (9.7).

Memory at category 1 (E: twice the words, 32-byte elements): about 1.5 + 4.5 K GB a level-0
worker with BLAKE3 at 184 queries, K = 7 in about 33 GB, 2.1 GB a core on a 16-core host; half
that at the 107- and 80-query rows.

**D-6 (final verification under 100 ms at level 3): not built.** By terms (E): the pin's level 3
is about 75 ms on four threads with the fused BLAKE3 slots (39.4 M terms a level against 62.8 M
in 8.1's 120 ms); at category 1 the field factor 2.8 (2a.5) puts every depth above one level
over 100 ms without D-6.

### 9.5 The transcript options (spBCS)

`qrom-compilation.md` section 2 became available during this run. **Not built**: the four tasks
T-1 to T-4 there. Counted here for the circuit (9.2 (c)): route S +0.48 M AND rows (SHA-256) or
+0.31 M (BLAKE3) a leaf slot; SHAKE256 streams about +106,000 AND rows a verified proof against
about +190,000 for SHA-256 counter mode (E: 176 verifier messages); the 64-byte proof salt is one
more absorbed block (364 AND rows) a proof; the leaf tag byte 0; position de-duplication changes
the native proof only (a circuit has a fixed number of openings and verifies a repeated position
twice). Proof size: +64 bytes; route S +46 KiB a leaf (the specification's figure, not
re-measured). The specification names SHA-256 for B's leaves and the compression function from
`IV'` for its nodes: BLAKE3 for both is outside it as written and needs the node part modelled
as BLAKE3's one-block compression with the root flags in place of modelling assumption MA-2
(9.7).

### 9.6 Build requirements BR-1 to BR-5 (`binius-johnson-row.md` section 5.3)

`tests/opening_once.rs` (run, 3 pass; VENDOR.md change 29: `opening_census`): **BR-1** one
batched opening a proof, over every commitment received, for the transparent leaf (1
commitment) and the zero-knowledge leaf (2); **BR-2 (b)** every commitment's round is an operand
of a batched relation; **BR-3** a proof whose first root is replaced by another valid proof's is
refused, transparent and zero knowledge; **BR-4** the oracles' lift levels, the fold arities and
the terminal dimension are equal for two set-ups of one circuit and unchanged by verifying
proofs of two witnesses. **Not built:** BR-1 on a node proof (the node verifier is the same
`Verifier::verify`; the census is thread-local and the node runs live in `recbench`); BR-2 (a),
the code search, recorded here: `verify_batch_zk_basefold` is private to
`iop/src/basefold/channel.rs` and called only from `finish`; **BR-5** as a test (evidence in
hand: the gate trace of 9.2 shows each tree of a slot opened once, five trees a leaf slot).

### 9.7 For the lead architect

1. **The certified 184-query row does not fit 3,580 core-seconds** with any reduction counted
   here (1.3 to 1.7 times after every build task; 1.9 to 2.7 with what is built). The 107-query
   row and the 80-query rate-1/16 row with BLAKE3 are at 1.0 to 1.4, and 0.9 to 1.2 once C-4 is met. Decide: adopt a candidate
   row for the leaf, or raise system B's share.
2. **BLAKE3 for B's trees** (a factor 2.2 to 2.3 in slot rows) against the spBCS specification's
   SHA-256 leaves and `IV'` compression nodes: decide whether B's tree hash may be BLAKE3
   (leaves `BLAKE3(0x21 || ..)`, nodes one BLAKE3 compression), and the modelling assumption that
   replaces MA-2.
3. The cap layer depth as a row field (9.3 b').
4. Section 8.1's node figures are superseded (9.1).

## 10. Ninth agent (2026-11-19): recursion at category 1, the spBCS transcript, the Merkle framing

Marks as before: **M** measured, **C** counted by building the circuit or gadget, **E** estimate.
Raw results: `bench/results/tests-20261119-i.txt` (script `bench/vt-20261119-i.sh`). **The
1-minute load was 9 to 30 for the whole of this run and the heavy slot refused every request**:
nothing in this section is a timing, and the two runs that need the heavy slot (compiling the
category 1 slot, proving levels 0 and 1) are **not run**. They are the first items of the stop
note (7.6).

### 10.1 A-6: recursion over the 256-bit field under form T (VENDOR.md change 30)

Built: an element in circuit is `CHALLENGE_WORDS` wires (`SymbolicElem::Wires { w }`); product and
inverse check are change 19's gates at four wires; the bit transposition takes its rows 64 at a
time and skips a band of constant zeros, so a form-T ring-switch message (128 elements, padded by
`TensorAlgebra::new` to 256) costs 8 blocks of 192 AND rows (1,536 C) against 16 blocks for a full
256 x 256 matrix; a 32-byte element of an opened leaf is two of the Merkle gadgets' sixteen-byte
units; the wrapper's instance generator decomposes and transposes at degree 256; claim elements
on public wires are `node::EW` words. Provenance: Original (the Ycash developers, 2026) as far as
checked (REFERENCES.md part 2).

| What | State |
|---|---|
| Vendored `recursion_end_to_end.rs` (12 tests) and `zk_recursion.rs` with `challenge256` and `cell128`: a transparent and a zero-knowledge inner proof verified in circuit, the outer proof made and verified, every refusal | **pass (M)**, peak 4.8 GB |
| The recursion crate's library tests, pin's field and 256-bit field | pass |
| `tests/node_main.rs`, `bundle_statement.rs`, `batch.rs`, `stamp.rs` in the `cat1t,blake3` build | pass |
| `recbench slotmeta 3` at category 1: the leaf slot's claim layout | inner inputs 57, `r_x` 18, points [11, 10, 18] (M) |
| `recbench census 3 pub` at category 1 (184 queries, form T, BLAKE3 trees, fold arities [3, 3, 3, 2], six trees), **before** the spBCS transcript and the framing: gates recorded, not compiled | 2,834,124 AND-row gates, 2,165,640 BMUL-row gates (Select 2,024,368; Bmul 141,272) (C) |
| The same after the spBCS transcript and the `derive_key` framing | see 10.3 |
| Compiling the category 1 slot (`recbench slot 3`), level 0 with K = 7 and 15, level 1 | **not run**: the compile is expected above 6 GB (the pin's fused BLAKE3 slot compiles in 4.4 GB at half the rows and half the element width) and the heavy slot refused at load 20 |

**Finding (C): the terminal codeword lookup is the largest BMUL term at category 1.** Of the
2.02 M selects, 1.13 M pick the cap entry (`4 (2^8 - 1)` a query a tree, the term L3 halves) and
about 0.75 M pick the queried element of the terminal codeword: 1,023 selects a wire, four wires
an element, 184 queries. At the pin's row it is 0.12 M. Buildable reduction, not built: the
verifier holds the terminal codeword's message (128 coefficients), so the queried value can be
recomputed as an evaluation, 128 products of four BMUL rows a query (0.09 M) in place of 4,092
selects; it removes the term from the BMUL domain (2^22 padded as recorded, 2^21 without it and
with L3). Provenance: Original (the Ycash developers, 2026); unreviewed.

`recbench` now runs the fused circuit by default and exits with an error when `ZKREC_PASSES`
switches fusion or common-subexpression elimination off, unless `RECBENCH_ALLOW_UNFUSED=1`.

### 10.2 The spBCS transcript as built (VENDOR.md change 31; tasks T-2, T-3 first half, T-4)

Specification: `yugen-proofs/docs/qrom-compilation.md` section 2 (Adapted there from Sharp and
Grubbs, ePrint 2026/2615, Protocol 6.5; the paper was not read by this agent). Built in the
native prover and verifier (`binius_transcript::fiat_shamir::spbcs`) and in the recursion
gadget (`binius_recursion::challenger::SpbcsGadget`), byte for byte:

```
running input   0x20 || "Yugen/spBCS/B/v1" || s (64 bytes) || BE32(len) || StatementId::bytes() || items
key             u_i = SHA-256(running input before verifier message i)          (state cloned, finalised)
stream          y_i = SHAKE256(0x23 || u_i || s)        default
                y_i = SHA-256(0x23 || u_i || s || ctr_be32), ctr = 0, 1, ..     cargo feature stream-ctr
write-back      y_i[0 .. 32) is absorbed as the item of message i when the stream is opened
challenges      read from y_i from byte 0: a field element as its serialised bytes (32 at category 1),
                an index as four bytes little-endian cut to its width
```

A proof is `s || tape`: the salt is read first and never observed as an item (it is in the
prefix and in every stream point). A verifier message is a maximal run of samples between two
observations. Every byte a prover message puts on the tape, and every observed word, is an item
byte; openings are not items. Node proofs carry a salt as leaf proofs do.

**Where the build differs from the specification's text (for the maths team):**

1. **`pre(x)`.** The 4-byte length covers the statement identifier only (`StatementId::bytes()`:
   circuit name, constraint-system digest, mode, row `row/v4`). The public words follow as the
   first item, observed by the pin's verifier before any commitment or challenge; their number
   is fixed by the constraint system the identifier's digest names. The encoding of
   (identifier, public words) is injective and prefix-free; the length field does not span the
   public words. Changing this to the specification's text needs the public-word count at the
   point where the transcript is opened (`SpbcsChallenger::new(.., head, n_tail)` already takes
   it; the callers pass 0).
2. **Index sampler.** An index is four stream bytes masked to `n` bits (the pin's
   `sample_bits_reader`), not consecutive `n`-bit fields. Every index has `2^(32 - n)` preimages:
   uniform, no rejection, `eps_ov = 0`; the stream of a query message is `4 q` bytes (the
   longest stream of a wallet proof is 944 bytes at 232 queries and 1,504 at category 1's 368
   queries of rate 1/2, M from the vectors).
3. **Positions are not de-duplicated** (second half of T-3, not built): the proof carries one
   leaf and one path a query, repeated positions included, natively and in circuit.

Also to be stated in the specification: BLAKE3 leaves carry no `0x21` tag (10.4).

#### 10.2.1 Deviations for the maths document to adopt or refuse (tenth agent, 2026-11-19; lead decision P3)

Item 3 above is closed: **positions are de-duplicated** in the prover, the verifier and the
in-circuit verifier (section 11.1). Items 1 and 2 are kept as built; their exact byte layouts
and the reason for each follow. Provenance of both: Adapted (the Ycash developers, 2026) from the
specification's `pre(x)` and index sampler (`qrom-compilation.md` section 2, itself adapted
there from Sharp and Grubbs, ePrint 2026/2615, Protocol 6.5; the paper was not read by this
agent either). Review status: to be refereed.

**Deviation D-pre: the length in `pre(x)` covers the statement identifier only.**

```
running input = 0x20                                   1 byte    tag of the challenge-input hash
             || "Yugen/spBCS/B/v1"                     16 bytes  label, ASCII
             || s                                      64 bytes  proof salt
             || BE32(len(id))                          4 bytes   big-endian length of id, and of id only
             || id                                     len(id) bytes
             || items ...                              the public words are the first item
id = LE32(28) || "YugenProofB2/statement-id/v2"        4 + 28
  || "e0eca3f60a70afff7d131a6668e987195fb37e93"        40   the Binius64 pin, ASCII hex
  || "hash-suite:sha256;"                              18   a fixed label (the Merkle hash is in the row)
  || LE32(len(circuit)) || circuit                     4 + n   for example "wallet/mode0"
  || cs_digest                                         32   digest of the serialized constraint system (a stamped key's digest for a node)
  || mode                                              1    0 transparent, 2 or 3 zero knowledge (wrapper layout)
  || row                                               "row/v5" || merkle_hash || stream || framing version || level
                                                       || LE16(round centibits) || log_inv_rate || LE16(queries) || grinding bits
                                                       || LE16(digest bits) || field id || LE16(field bits) || LE32(len(name)) || name
                                                       || LE32(tree proofs) || LE16(cell bits) || LE16(salt bits) || LE16(proximity m) || cap layer
public words (first item) = each 64-bit word as 8 little-endian bytes, in order; their number is the
                            constraint system's public segment length, fixed by cs_digest
```

The specification's text has the length span the whole statement `x` (identifier and public
input). Reason for the build's form: the pin's verifier observes the public words itself as its
first act (`Verifier::verify` observes them before any commitment is read), and the in-circuit
verifier takes them as wires; the identifier is a constant of the circuit and is absorbed as
constant blocks. With the length over the identifier only, the prefix `0x20 .. id` is one
constant for a circuit and the public words follow as ordinary observed words, in circuit and
natively alike. The encoding of the pair (identifier, public words) stays injective and
prefix-free: the identifier is length-prefixed, and the number of public words is a function
of `cs_digest`, which the identifier contains; no challenge is sampled before the public words
are absorbed (a sample before them panics natively when the caller declares a tail, and the
verifier's order is fixed). What the maths document must accept or refuse: that `pre(x)` may be
any injective prefix-free encoding of `x` fixed before the first challenge, in place of the one
length-prefixed string. If refused, the change is the argument `n_tail` of
`SpbcsChallenger::new` (already present, callers pass 0) and the same four length bytes in the
gadget's `with_statement`.

**Deviation D-idx: an index is four masked bytes.**

```
index of n bits (n <= 32) = LE32(y[c .. c + 4)) AND (2^n - 1);   c advances by 4
```

`y` is the stream of the verifier message, read from byte 0; the query indices of a proof are
drawn in one verifier message, so query `j` uses stream bytes `4j .. 4j + 4`. The specification's text draws
consecutive `n`-bit fields. Reason: it is the pin's sampler (`sample_bits_reader`), and the
in-circuit sampler is then one 32-bit lane extraction and one mask with no cross-lane bit
arithmetic. The distribution is exactly uniform on `[0, 2^n)` (each index has `2^(32 - n)`
preimages; no rejection; the specification's overlap term `eps_ov` is 0 as with the bit-field
sampler). The cost is stream length: `4 q` bytes against `ceil(n q / 8)` (736 against 414
bytes at 184 queries of 18 bits), which is two more Keccak-f permutations a proof in
circuit (a query message of 184 indices reads 6 rate blocks of 136 bytes against 4; arithmetic,
not a gate count). What the maths
document must accept or refuse: that the index map is any fixed function of the stream that is
exactly uniform, not the bit-field map by name.


**Route S as built:** the proof salt (above) and the leaf-salt length as a row field
(`Row::with_salt_bits(512)`, change 26) on the hiding round oracles. **Not built** (when this
was written): salts on the four fold trees of a leaf proof; the default salt length is still 256
bits. *Corrected 2026-11-20 (zero-knowledge referee, R-2): the fold-tree salts were built later,
VENDOR.md change 35 at `7de8da0` (section 11.2); since then every fold-round tree of a hiding
opening is salted and the terminal codeword is not, checked leaf by leaf by
`every_fold_round_tree_of_a_zk_opening_is_salted_and_the_terminal_is_not` (R-3).*

**Test vectors** (the specification asks the builder for them): `vectors/spbcs-b-128-sha256-shake256.json`
and `vectors/spbcs-b-256-blake3-shake256.json`, written by `tests/spbcs_vectors.rs`
(`YUGEN_WRITE_VECTORS=1`): the salt, the statement bytes, and in order every absorbed byte, every
key and every consumed stream of one transparent wallet proof (statement vector `valid-shape-1`,
rate 1/2) as its verifier computes them: 101 verifier messages; 12,443 and 21,018 bytes absorbed.
`python3 vectors/check_spbcs.py` recomputes every key and stream from the absorbed bytes with
Python's `hashlib` (an independent SHA-256 and SHAKE256) and checks each write-back: both files
pass (M). The same script checks the BLAKE3 known answers of 10.4 with a compression function
written from the specification. Other tests: a change of any byte of the salt, the statement or
an item changes every later key and no earlier one; the write-back is the stream's first 32
bytes; a sample before the statement is complete is refused; the gadget equals the native
transcript on mixed scripts (odd byte offsets, streams of several permutations, statements of
every length modulo 8), with a changed challenge refused.

### 10.3 T-4: the stream function, measured in circuit

| | SHAKE256 streams | Counter-mode SHA-256 |
|---|---|---|
| One verifier message of one 32-byte challenge: key, stream, write-back (M, test `the_cost_of_a_verifier_message`, both builds) | **1,337 AND rows** | 1,478 |
| The same with a 32-byte item observed before it | 1,719 | 1,868 |
| One Keccak-f[1600] alone (C, `examples/hashcount.rs`) | 600 | |

SHAKE256 is the cheaper and stays the default (the published theorem as is; the counter mode is
not adopted). Section 9.2 (c)'s estimate of 600 AND rows a verifier message counted the
permutation only: the key's finalisation (one or two SHA-256 compressions on a copy of the
running state) and the write-back are the other 740. **A verified leaf proof spends about
1,340 to 1,720 AND rows a verifier message on its transcript**; with 101 messages in a
transparent wallet proof and about 180 in a zero-knowledge one (2a.4), 0.14 M to 0.31 M rows a
slot (E from M), against the pin's 0.21 M for everything outside the Merkle part.

**The category 1 leaf slot with the spBCS transcript and the `derive_key` framing (C, gates
recorded by `recbench census 3 pub`, `cat1t,blake3`, 184 queries; not compiled, so before fusion
and common-subexpression elimination):** Band 287,840, Iadd32 2,568,816, Fax 91,200 (152
Keccak-f of 600), Select 2,024,368, Bmul 141,272: **2,947,856 AND-row gates and 2,165,640
BMUL-row gates**, against 2,834,124 and 2,165,640 with the pin's transcript (10.1). The tool's
printed "AND-row gates" line counts Band and Iadd32 only and omits the Keccak rows (Fax); the
figure here adds them. Both domains pad to 2^22. Still without fold-tree salts (route S adds
0.31 M AND rows, 9.2 (c)).

### 10.4 The Merkle framing as built (VENDOR.md change 32), for `decision-b-merkle-hash.md`

**Definition (another implementer can reproduce it from this text and the known answers).**

BLAKE3 build (cargo feature `blake3`; BLAKE3 as specified, 7 rounds, 32-byte output):

- `C_leaf = "Yugen 2026-11-19 spBCS system B Merkle leaf v1"`,
  `C_node = "Yugen 2026-11-19 spBCS system B Merkle node v1"` (46 ASCII bytes each).
- **Leaf:** `derive_key(C_leaf, ser(values) || salt)`: BLAKE3's key-derivation mode with the
  context `C_leaf` and the leaf's bytes as key material. `ser(values)` is each field element as
  its little-endian bytes (32 at category 1, 16 in the pin's field), in order; the salt's
  elements follow in the same encoding (64 bytes at 512 bits). No tag byte, no length. Every
  leaf is at most 1,024 bytes (one chunk). In compressions: the chaining value starts at the
  context key `K_leaf` (stage 1 of `derive_key`: one compression of `C_leaf` from the IV with
  flags `CHUNK_START | CHUNK_END | ROOT | DERIVE_KEY_CONTEXT`, a constant); every block carries
  `DERIVE_KEY_MATERIAL`, the first `CHUNK_START`, the last `CHUNK_END | ROOT`; counter 0.
- **Node:** `derive_key(C_node, left || right)` on the 64 bytes of the two child digests: **one
  compression**, chaining value `K_node`, counter 0, block length 64, flags
  `CHUNK_START | CHUNK_END | ROOT | DERIVE_KEY_MATERIAL = 0x4b`. A node is a whole call of a
  mode the BLAKE3 specification defines. It is **not** a bare compression: the same digest
  comes out of the `blake3` crate's `derive_key(C_node, left || right)` (test).
- Level and position: none.

SHA-256 build (default): a leaf is `SHA-256(0x21 || ser(values) || salt)`; a node is the pin's
one compression of `left || right`, unpadded, from the initial state
`SHA-256("BINIUS SHA-256 COMPRESS")` (modelling assumption MA-2 stands for this build).

**Known answers** (`hash/src/blake3.rs` tests `known_answers`,
`a_node_and_a_leaf_are_the_reference_crates_derive_key`; `vectors/check_spbcs.py`):

| | Hex |
|---|---|
| `K_node` (32 bytes, words little-endian) | `02e6ff37444ae8befc9ddc0505d3bd40a1b3d9924b45d148905602e214e51cc8` |
| `K_leaf` | `f8f115b975526ca1c5cf5a1196ff0987c98a2f9ac6debfc3c0afc5aa96faf3dc` |
| node of `left = 00 01 .. 1f`, `right = 80 81 .. 9f` | `54d247a6533094b11cafe996e71904ea49820634746b74cac7c46a8a522002c6` |
| leaf of the 128 bytes `00 01 .. 7f` | `d3c682446c4bd9462df13593e1ee3b5ce9969839becda8ad0c54ac3ef75e9247` |

Three implementations agree on them: the `blake3` crate, the one-compression function of
`hash/src/blake3.rs` (which also computes the context keys, since the crate does not export
them), and the Python compression of `vectors/check_spbcs.py`. Acceptance of H-1.7: (i) native
digests equal the crate's `derive_key`: test, pass; (ii) the same 64 bytes as a leaf and as a
node give different digests, and neither is their plain hash: test, pass
(`a_leaf_encoding_never_collides_with_a_node_input`; for SHA-256
`a_tagged_leaf_is_not_a_node_on_the_same_bytes`); (iii) in-circuit digests equal native ones
and a node is 168 AND rows in a shared core, 192 alone: tests, pass (C); (iv) the salt is the
final block of every salted leaf **at category 1 with 512-bit salts without any padding**
(symbols are 32 bytes, so `ser(values)` is 64, 128 or 256 bytes); at 256-bit salts, the present
default, the salt is the first half of the last block, and in the pin's field leaves are not
block-aligned: zero padding of `ser(values)` is **not built**; (v) the identifier is `row/v4`
with the Merkle hash, the stream function and a framing-version byte, and
`tests/transcript_binding.rs` covers the Merkle hash and the stream.

**The defect this replaces:** in the BLAKE3 build of `af0f56d` leaves and nodes were both plain
`blake3::hash`, so a 64-byte leaf and a node were the same input. Found by the lead agent.

**Why no tag byte with BLAKE3 (C).** Every leaf of system B is a multiple of 64 bytes (128, 192,
320 with 64-byte salts), so `0x21 || ..` adds one compression to every leaf: 384 to 576, 576 to
768, 960 to 1,152 AND rows. SHA-256 pays nothing for its tag (its padding opens that block
anyway). The framed alternative for a node, `BLAKE3(0x22 || left || right)`, is two
compressions (336 to 384 AND rows against 168 to 192).

**Options counted, not built (C: `examples/hashcount.rs` builds the pin's gadgets; a call's
rows times the calls the function's block rule gives; leaves with a 64-byte salt and a tag byte
where the function has no keyed mode).**

| Hash | Digest | AND rows a call | Two-to-one node | Leaf of 128 / 192 / 320 bytes |
|---|---|---|---|---|
| SHA-256, node one compression from `IV'` (built) | 256 | 364 | 1 call: **364** | 3 / 4 / 6 calls: 1,092 / 1,456 / 2,184 |
| BLAKE3 `derive_key` (built) | 256 | 192 alone, 168 in a shared core | 1: **168 to 192** | 2 / 3 / 5: 384 / 576 / 960 |
| Keccak-256 (`0x22`-tagged node) | 256 | 600 | 1: **600** | 1 / 2 / 3: 600 / 1,200 / 1,800 |
| SHA-384 (SHA-512 truncated; 97-byte tagged node in one 128-byte block) | 384 | 920 | 1: **920** | 2 / 2 / 3: 1,840 / 1,840 / 2,760 |
| SHA-512 | 512 | 920 | 2: **1,840** | 2 / 2 / 3: 1,840 / 1,840 / 2,760 |
| SHA3-384 (rate 104) | 384 | 600 | 1: **600** | 2 / 2 / 4: 1,200 / 1,200 / 2,400 |
| SHAKE256, 384-bit output (rate 136) | 384 | 600 | 1: **600** | 1 / 2 / 3: 600 / 1,200 / 1,800 |
| SHAKE256, 512-bit output | 512 | 600 | 1 (129 bytes): **600** | 1 / 2 / 3: 600 / 1,200 / 1,800 |

A Keccak-f is 600 AND rows (the lead agent's estimate, confirmed). SHA-512's compression is 920
rows in 64-bit-word constraints, 2.5 times SHA-256's, for a block twice as long. For digests
above 256 bits the sponge is the cheapest node (600 against 920 or 1,840), and SHAKE256 serves
384 and 512 bits at one permutation a node. A path's rows also grow with the digest: 6 or 8
wires a digest in every cap-layer select (BMUL rows times 1.5 or 2).

**Where the digest length, the Merkle hash and the field are not yet row parameters.**

| Place | Today | What a row parameter needs |
|---|---|---|
| Native commitment, proof format, verifier | generic in `H: HashSuite` (`Output<H::LeafHash>`): a hash and its digest length are a type of the build (`StdHashSuite`), selected by a cargo feature and named in `row/v4` | nothing for a build-time choice; a run-time choice needs an enum suite |
| Recursion Merkle gadgets | `merkle::DIGEST_WORDS = 4` and `Digest = [Wire; 4]` are constants; the hash rules are two `cfg` modules | `DIGEST_WORDS` from the suite (6 or 8), a third rule module (Keccak-f is `binius_circuits::keccak`, SHA-512 `binius_circuits::sha512`); every `[Wire; 4]` of `channel.rs` and `filler.rs` (`digest_words`) follows the constant |
| spBCS transcript | key and write-back are 32 bytes (SHA-256); the stream is SHAKE256, whose capacity is 512 bits | a category 3 or 5 transcript needs a 48- or 64-byte key (SHA-384, SHA-512 or a SHAKE256 key) and the same lengths in `KEY_BYTES`, the gadget's `digest()` and the write-back; these are constants today |
| Statement identifier | `Row::digest_bits` (in the bytes since `row/v1`), `merkle_hash`, `stream`, framing version | present |
| Challenge field | `ChallengeField` is a type alias of the build (GHASH or `GhashSq256b`); `CHALLENGE_WORDS` drives element width natively and in circuit | a field above 256 bits needs (a) the field itself in the vendored field crate (the pin has no 384- or 512-bit binary field; `GhashSq256b` is its only extension of GHASH), (b) its in-circuit product (`symbolic/ext.rs` is written for the quadratic extension of GHASH: 4 BMUL rows; a cubic or quartic tower needs its own Karatsuba), (c) nothing else in `SymbolicElem`, the transposition or the channel, which are written over `ELEM_WIRES` |
| Leaf salts | row field (256, 384, 512, 576 bits) | present |
| BLAKE3 | 256-bit output only | cannot serve a longer digest (the lead agent's reading of the specification, `decision-b-merkle-hash.md` H-1.5; not re-read here) |

### 10.5 What this run did not reach

C-4's acceptance, D-6, levels 2 and 3 in `recbench`, K = 7 and 15, the cap layer depth as a row
field (L3), fold-tree salts (route S), position de-duplication, BR-1 on a node proof and BR-5,
wallet memory steps d to f, and every measurement of item 4 of the task (category 1 leaf prove
and verify with the new transcript; slot and node core-seconds and footprints; N = 1,500 from
measured values; hosts). **N = 1,500 and the host count are therefore still the estimates of
9.4**, to be corrected for two things counted here: the transcript's 0.14 M to 0.31 M rows a
slot in place of 0.106 M, and the 2.17 M BMUL-row gates of the category 1 slot (2^22 padded),
which 9.2 (c) had at 1.2 M. Neither is measured as core-seconds.

## 11. Tenth agent (2026-11-19): category 1 recursion compiled and proven; de-duplication, route S, cap layer, terminal evaluation

Marks as before: **M** measured, **C** counted by building the circuit or gadget, **E** estimate.
Raw results: `bench/results/c1-20261119-j.txt` (script `bench/c1-20261119-j.sh`),
`bench/results/tests-20261119-j.txt`. **Every heavy run of this section was UNTIMED**
(`HEAVY_UNTIMED=1`, three threads, 1-minute load 15 to 110): row counts, padded sizes, proof
bytes, physical footprints and pass or fail are results; **no timing of this section is a
result and none is used**. The N = 1,500 model is therefore not restated (11.6). Footprints are
the "peak memory footprint" of `/usr/bin/time -l`, in GiB (2^30 bytes); the heavy slot's limit is
12 GiB.

### 11.1 The vendored failures of stop-note item 0 (VENDOR.md change 33)

Diagnosed by building commit `af0f56d` (before change 30) in a separate worktree, removed
afterwards.

| File | State at `af0f56d` | Cause | Fix |
|---|---|---|---|
| `recursion/tests/basefold_opening.rs`, 3 of 9 | **already failing** | Change 25 (the mask fold in Diamond's orientation, ePrint 2025/1015, Construction 4.1) changed the library's fold to `omega + gamma pi`; this test computes the folded message itself and still used the pin's `(1 - gamma) pi + gamma omega`, so its claim did not match the committed codeword. The last passing record predates change 25 and the file was not run again until the ninth agent's pass | the test's fold follows the library's; no assertion changed |
| `recursion/tests/channel_builds.rs`, 1 of 2 | passing | Change 31: the spBCS prefix (85 bytes) and the three observed elements complete a SHA-256 block, so the circuit holds one compression's 221 ZERO constraints besides the 2 the test counts | the counts are differences against the same channel without the assertion; BMUL is still exactly 1 |

Neither was a defect of the library. After the fix and after changes 34 to 36: the vendored
suites of `binius-transcript`, `-hash`, `-iop`, `-iop-prover`, `-verifier`, `-prover`,
`-spartan-verifier`, `-spartan-prover` and `-recursion` (library and integration tests, pin's
field) pass (M).

### 11.2 What was built (lead decisions P2, P3; stop-note items 3, 4, 5)

| Item | Built | Tests | Provenance |
|---|---|---|---|
| **Position de-duplication** (P3 (a); VENDOR.md change 34) | prover, verifier and the witness filler of the in-circuit verifier: a leaf and a path at the first occurrence of an index in a tree's multi-opening only. The circuit keeps one opening a query (fixed shape); the filler repeats the first occurrence. A tape written one opening a query is refused | `a_repeated_position_is_opened_once` (native: exact tape length with two collisions, the old format refused, every seventh byte of the single opening bound, other positions refused); `colliding_queries_verify_in_circuit` (32 queries into 16 leaves: collisions certain; 32 corrupted offsets refused) | Published requirement (specification, from SG26 Protocol 6.5 as cited there); realisation ours |
| **512-bit leaf salts at category 1** (P2) | `CAT1_SALT_BITS = 512`; the salt stays a row field (256, 384, 512, 576, 768 allowed; 768 is the 96 bytes the profile may set) | `rows_differ_in_bytes_field_by_field`, `a_row_of_other_cells_or_another_salt_is_refused` | Parameter choice (lead decision) |
| **Route S on the fold trees** (change 35) | an opening with a hiding round oracle salts its fold-round trees at the round salt's length; the terminal codeword (sent in full) has none; node proofs are unchanged | the channel's round-trip tests and proptests (masked, unmasked, mixed) now run with salted fold trees; the end-to-end recursion tests verify such proofs in circuit | Published construction (BCS16 Section 3.2) applied as the specification asks |
| **Cap layer as a row field** (change 35; L3) | `Row::layer_cap` (0: the pin's rule), in the identifier (`row/v5`); depth `min(rule, cap, tree depth)` in prover, verifier, filler and circuit; category 1 rows take 7 | `the_layer_cap_is_shared_by_prover_and_verifier` (exact lengths under the rule and under a cap; mismatched caps refused) | Original (the Ycash developers, 2026): a parameter of the pin's rule |
| **Terminal check by evaluation** (change 36) | 11.3 | `the_first_coset_determines_every_symbol_of_a_codeword` (every position of six code shapes, among them dimension 2^7 at rate 1/8); every round-trip and recursion test | Original as far as checked (11.3) |
| Identifier | `row/v5`, framing version 2: no earlier proof verifies | `tests/transcript_binding.rs`, the vectors regenerated (11.5) | |

### 11.3 Deviation D-term, for the maths document to adopt or refuse: the terminal check by evaluation

**As the pin has it.** After the last fold the prover's terminal codeword `c` (length
`2^(n_f + r)`: `n_f` final challenges, rate `2^-r`; 1,024 symbols at category 1) is bound by its
Merkle root, sent in full, and (i) each fully reduced query claim is compared with the entry
`c[index]`, (ii) every coset of `2^n_f` symbols is folded with the final challenges and the
`2^r` results must be equal.

**As built.** (ii) is unchanged. (i) compares the claim with `P_0(x_index)`, where `P_0` is the
polynomial of the terminal code (dimension `2^n_f`) that the **first** coset of `c` interpolates.
`P_0(x_index)` costs one product a butterfly pair: with `w_l = t_l(index >> (l + 1)) + index_l`
(the twiddle of the position's block at layer `l` plus the position's bit; `F2`-linear in the
index bits) the first coset is reduced layer by layer by `(u, v) -> u + (t0 + w_l)(u + v)`, `t0`
the pair's own constant twiddle (`fri::verify::evaluate_first_coset`). The native verifier and
the circuit run the same code.

**Soundness.** If `c` is a codeword of the terminal code, `P_0(x_index) = c[index]` for every
index and the two verifiers accept the same proofs. If `c` is not a codeword, some coset `i`
interpolates `P_i != P_0`; the folds of cosets `i` and 0 are the multilinear polynomials with the
coefficient vectors of `P_i` and `P_0` at the final challenges, which are sampled after the root
of `c` is fixed; they agree with probability at most `n_f / |F|` (Schwartz and Zippel, each
variable of degree 1). So the built verifier accepts a proof the pin's refuses with probability
at most `n_f (2^r - 1) / |F|` over the final challenges: **49 / 2^256 at category 1, 49 / 2^128
in the pin's field** (2^-250.4 and 2^-122.4), against a round target of 2^-152.52. In a
round-by-round account the term is `(2^r - 1) / |F|` at each of the `n_f` final-challenge rounds.
The maths document must add the term (or show the pin's analysis already charges the same event)
and say so; until then the row's certification is for the pin's check. Provenance: Original as
far as checked (the Ycash developers, 2026). Sources consulted: Diamond and Posen, ePrint
2024/504 (text search of the whole paper: its FRI ends in a constant oracle; it has no early
termination); the pin's code. Evaluating a final polynomial sent in the clear at the queried
points is common in FRI implementations (from memory; no source in the reference directory),
and what is new here is doing it from the committed codeword's first coset with no change of the
proof. Review status: unreviewed.

**Effect (C, `recbench census 3 pub`, category 1 leaf slot, gates before fusion).**

| | Before (10.3) | After changes 34 to 36, 512-bit salts on six trees, cap layer 7 |
|---|---|---|
| Select | 2,024,368 | 731,768 |
| Bmul | 141,272 | 234,744 |
| **BMUL-row gates** | **2,165,640** (2^22 padded) | **966,512** (2^20 padded) |
| Band + Iadd32 + Fax (AND rows) | 2,947,856 | 3,145,616 |

The evaluation's products are 93,472 of the Bmul gates (184 queries x 127 pairs x 4 rows).
The cap layer and the evaluation take 1.2 M rows off the BMUL domain; route S, the longer salts
and the cap add 0.2 M AND rows (the 9.2 (c) estimate was +0.31 M for route S and +2.1% for the
cap).

### 11.4 Category 1 recursion, compiled and proven (M; UNTIMED: no timing is reported)

Row: `cat1t,blake3` build, form T, 184 queries at rate 1/8, BLAKE3 trees, spBCS transcript,
512-bit salts on the six trees of the leaf proof, cap layer 7, terminal check by evaluation.
The wallet leaf is zero knowledge; node proofs are transparent. Chain of the general mode
(`recbench lslot`, `lnode`, `lverify`): a sub-bundle of one leaf, then a merge of one child at
each of levels 1, 2 and 3 (capacity 1 everywhere: the largest that the memory limit admits,
11.5). **Every proof was verified natively**; the refusals of each step ran.

| Object | AND; BMUL; ZERO rows (compiled, fused) | Committed words | Padded AND / BMUL / words | Proof bytes | Footprint (GiB) | Result |
|---|---|---|---|---|---|---|
| Wallet leaf proof (rate 1/8) | | | | **648,384** (583,744 before route S on the fold trees and 512-bit salts) | 1.1 (resident, two proofs) | verified |
| Leaf slot before changes 34 to 36 (commit `b8871ff`) | 2,919,198; 2,161,151; 1,495,146 | 6,780,800 | 2^22 / 2^22 / 2^23 | | 8.71 compile | compiled |
| **Leaf slot** | **3,116,286; 938,473; 1,636,689** | 5,975,379 | 2^22 / 2^20 / 2^23 | | 8.38 compile | compiled; two leaf proofs fill it; deferred claims hold |
| Level-0 node, K = 1, before the changes | 3,186,415; 2,163,016; 1,558,101 (whole) | | | 577,472 | 8.94 (prove and final verification) | verified |
| **Level-0 node, K = 1** | 3,383,503; 940,338; 1,699,644 (whole; main 267,217; 1,865; 62,955) | | 2^23 / 2^21 (slot block and main) | **582,784** | 7.29 (prove and final verification) | verified as a final proof; a false claim and a changed claim word refused |
| Level-1 slot (verifier of a level-0 node proof) | 2,855,641; 874,420; 1,442,174 | 5,498,289 | 2^22 / 2^20 / 2^23 | | 9.35 compile | compiled; BR-5: one opening over one commitment; a changed claim and a changed proof refused |
| **Level-1 node, a = 1** | 3,248,648; 877,113; 1,536,579 (main 393,007; 2,693; 94,405) | | | **581,856** | 8.88 | verified as a final proof (five carried claims); BR-1: one batched opening |
| Level-2 slot | 2,881,409; 877,998; 1,451,042 | 5,541,375 | 2^22 / 2^20 / 2^23 | | 10.76 compile | compiled; BR-5 holds |
| **Level-2 node, a = 1** | 3,394,855; 881,507; 1,574,496 (main 513,446; 3,509; 123,454) | | | **580,864** | 7.97 prove; 7.53 verify | verified as a final proof (six carried claims); BR-1 holds |
| Level-3 slot | 2,895,253; 878,004; 1,455,864 | 5,562,312 | 2^22 / 2^20 / 2^23 | | 10.31 compile | compiled; BR-5 holds |
| **Level-3 node, a = 1** | 3,529,502; 882,329; 1,608,487 (main 634,249; 4,325; 152,623) | | | **580,544** | 11.18 prove; 8.85 verify | verified as a final proof (seven carried claims); BR-1 holds; a changed claim word and a changed proof byte refused |

Notes. (1) The first level-2 node run held the prover's families and the final verifier's tables
in one process and reached 12.75 GiB, over the limit; `recbench` was changed (verification in
its own process `lverify`, the lower levels' families dropped before the outer prover, the
families' variable counts cached) and the run repeated at 7.97 GiB. (2) A node proof is about
0.58 MB at every level; the leaf proof is 0.65 MB. (3) The batching families of levels 1 to 3
hold 93.4 M, 87.5 M and 90.5 M terms (one slot and main each; 1.5 GiB a family): they are what
takes the level-3 prover to 11.2 GiB, and they are what task C-4's query-group unit removes
(11.7). (4) Main grows by about 0.12 M AND rows a level (one more batching sumcheck in circuit).
(5) BR-1 on a node proof and BR-5 on a merge slot are asserted by `lverify` and `lslot`; BR-5 on
the leaf slot is `tests/opening_once.rs::the_recorded_leaf_verifier_opens_once`.

### 11.5 K = 7 and 15, and the tests the 5.8 GB guard killed

**K = 7 and 15 do not fit this machine at category 1 (M and E).** A level-0 node of K slots
stamps K blocks of the slot's padded size and main: K = 1 is a 2^23-row AND domain and
measures 7.29 GiB with its final verification (5.8 GB resident after the proof). **K = 3**
(four blocks: whole system 11,822,829 AND, 3,038,828 BMUL, 5,910,510 ZERO rows; main 317,935
AND) was tried once in the untimed slot and **killed by the guard at 17.4 GiB during the outer
proof** (9.7 GB resident after the prover's set-up). K = 7 is twice K = 3's domain and K = 15
four times: by the padded-size law of 9.2 (b) about 35 and 70 GiB (E). On this machine the
capacity is 1 a node; the row's K is a property of hosts with 3 GiB a core or more (9.4), or of
the query-group unit (stop-note item 3), which shrinks the stamped block. `stamp::Layout` built
and laid out K = 3 with main in the fourth block (the whole system above was produced and its
witness filled); nothing above K = 1 was proven at category 1.

**Tests** (`bench/results/tests-20261119-j.txt`, `c1-20261119-j.txt`; M).

| Suite | Result |
|---|---|
| Vendored: transcript, hash, iop, iop-prover, verifier, prover, spartan-verifier, spartan-prover, recursion (library and integration tests), pin's field, after changes 33 to 36 | pass (the size and replay expectations that de-duplication and fold salts move are listed in VENDOR.md rows 34 and 35) |
| This repository, default build (pin's field, SHA-256 trees), every test | pass. Two expectations changed with de-duplication, since a proof's length now depends on its query positions: `zk_statistics` and `wallet_key` measure **expanded tapes** (one opening a query; `binius_iop_prover::merkle_channel::measurement`, a switch that writes a tape the verifier refuses, with the same transcript and indices as the proof). The statistic on 2 x 96 expanded tapes of 423,984 bytes: mean z^2 1.00454 against 1.0052 expected, largest 27.1 (limit 60); the stored-key proof's expanded length is 283,152 + 64 + 3 x 116 x 32 bytes (three salted fold trees) |
| This repository, `cat1t,blake3`, every test but three | pass (19 test binaries and the library; `transcript_binding` now varies the cap layer too) |
| `zk_recursion_leaf` (`cat1t,blake3`, through the untimed slot) | pass; 4.5 GiB |
| `zk_statistics` (the same) | pass; 1.0 GiB |
| `zk_pad_rank` (the same) | pass (2 tests), **but its footprint was 12.67 GiB: over the heavy slot's limit** (the guard samples once a second and did not see the peak). It is not to be run again on this machine at this size; `pad_is_independent_at_leaf_size_rate_half` needs a smaller instance or a larger host |
| Transcript vectors | regenerated for `row/v5` in both builds; `vectors/check_spbcs.py` recomputes every key and stream: ok (101 verifier messages; 12,444 and 21,019 bytes absorbed) |

A trap met in this run: `cargo test` with default features rebuilds `target/release/examples/recbench`
for the pin's field; a category 1 run after it must rebuild the example with `cat1t,blake3`
first (a mismatched binary stops at "the slot of level 0 has the kind's public words").

### 11.6 What is timed and what is not

Nothing of this run is timed: the 1-minute load was 11 to 110 throughout and no plain heavy slot
opened. **N = 1,500, core-seconds and 16-core hosts for system B are not restated**; section
9.4's estimates stand, with these corrections to their inputs, all measured or counted here:
the category 1 leaf slot is 3.12 M AND rows (2^22 padded, as 9.4 assumed for BLAKE3 at 184
queries), its BMUL domain is 2^20 (9.4 assumed the pin's ratio; 10.5 feared 2^22), its committed
words are 5.98 M (2^23, as assumed), and the merge slots are 2.86 M to 2.90 M AND rows (2^22;
9.2 (c) estimated 2.3 M on an assumed shape). The timed measurements to make when a plain slot
opens are stop-note item 1.

### 11.7 Where 32-byte statement digests are fixed (lead decision P1: report, do not build)

Proof-internal digests, the transcript key and the field stay as they are (category 1 row);
the named constants are `merkle::DIGEST_WORDS` (recursion gadgets), `KEY_BYTES` and `SALT_BYTES`
(`transcript/src/fiat_shamir/spbcs.rs`), `CHALLENGE_WORDS` (field crate) and `Row::digest_bits`.
The next specification's 48-byte statement digests touch these places, none of which is a
named length today:

| Place | What is fixed at 32 bytes |
|---|---|
| `src/statement.rs:13` `W4 = [Wire; 4]` (18 uses), `src/statement1.rs` (14 uses) | every digest wire group of the wallet circuits: note commitments, nullifiers, nullifier-key commitments, tree nodes, registry values |
| `src/statement.rs:38` `N_PUBLIC = 36`, `src/bundle.rs:32-34` `PI_BYTES = 281`, `N_PUBLIC_WORDS = 36`, the `auth_mode` word position, `bundle::native::pi_bytes` / `pi_words`, `node::pi_of_words` | the leaf's public input: 36 words and 281 bytes follow from eight-and-a-fraction 32-byte fields; 48-byte digests change the count, the byte layout and the position of every later word |
| `src/sponge.rs:106` `digest`, `:111` `framed` (return `[Wire; 4]`: `SHAKE256(..)[0..32]`) | the squeeze length of every framed hash in circuit; 48 bytes are six lanes of the same block, no extra permutation |
| `src/native.rs:31` `H32 = [u8; 32]` (8 uses; 16 in `witness.rs`, 15 in `witness1.rs`), `:39` `framed`, `:48` tree node `SHA3-256(c0 c1 c2 c3 ..)` | the native side; **the tree node is SHA3-256, which has no 48-byte output: 0.4 needs SHA3-384 or a SHAKE256 node there**, and a four-child node's input grows from 128 to 192 bytes, which is two rate blocks of SHA3-384 (104 bytes) against one of SHA3-256 (136); with a SHAKE256 node of 48-byte output it is two blocks of 136 as well (arithmetic on block sizes; no circuit was built) |
| `src/witness.rs:145` (`path_bytes[32 * (3 l + k)..][..32]`) | the authentication path's serialisation |
| `src/bundle.rs:126-143` `digest_of_words`, `words_of_digest`, `leaf_pi_digest`; `:241-340` `list_digest`, node and merge digests (`[Wire; 4]`); `:451-479` `digest`, `host_rec` wires; `bundle::native` (`H32`) | the bundle statement: leaf public-input digest, list digests, bundle digests |
| `src/node.rs:187-222` (`host_rec: [Wire; 4]`, `Cells::content`, `attr: [u8; 32]`, `digest: [Wire; 4]`), `:295`, `:321`, `:388`; `node::Statement` public layout (the digest is the first four public words: `value_vec.inout()[..4]` in `examples/recbench.rs` and `tests/node_main.rs`) | the node statement and every node's public input; six words at 48 bytes move every claim word after them |
| `src/prove.rs:33` `cs_digest: [u8; 32]`, `stamp::key_digest` | verifying-key digests inside the identifier: proof-internal, **not** part of the statement change |

Size of the change (E, not built): the wallet circuit's 112,710 AND rows become about 136,710
(the lead agent's figure), which crosses 2^17 and pads to 2^18; the leaf slot is affected only
through the 36 statement words (more public words to absorb and link), a few hundred rows.

### 11.8 What this run did not reach

C-4 with query groups as the stamped unit and D-6 (not built; the level-3 final verification is
therefore far above 100 ms: one table of 91 M terms a level, by terms as in 9.4), every timed
measurement, N = 1,500 restated from measured values, wallet memory steps d to f. `pre(x)` and the
index sampler are kept as built and written as deviations (10.2.1); the terminal evaluation is a
third deviation (11.3).

## 12. Eleventh agent (2026-11-19): memory per slot, capacity above 1, the cap layer by rate, F-2 counted

Marks as before: **M** measured, **C** counted by building the circuit or gadget, **E** estimate.
Raw results: `bench/results/mem-20261119-k.txt` (script `bench/mem-20261119-k.sh`; every run
UNTIMED, three threads, through the heavy slot: footprints, sizes, counts and pass or fail are
results, timings are not), `tests-20261119-k.txt`, `timed-20261119-k.txt` (section 12.8).
Footprints are the process's peak physical footprint (`/usr/bin/time -l` and
`proc_pid_rusage`, which agree) in GiB (2^30 bytes). Build: `cat1t,blake3`, form T, 184 queries
at rate 1/8, BLAKE3 trees, spBCS. A *block* is one slot's padded share of a node's trace:
2^23 committed words, 2^22 cells of 32 bytes, 2^22 AND rows.

### 12.1 Memory anatomy of the node prover (M, by instrumentation)

Instrument: `src/memprof.rs` (Original, the Ycash developers, 2026; a measuring tool): a global
allocator that counts live heap bytes, the exact heap peak inside every prover phase (the
prover's tracing spans) and every allocation of 16 MiB or more with its caller and the phase
that freed it; the physical footprint read at every phase boundary and sampled every 10 ms.
`csbench` with `CSBENCH_MEM=1`, `recbench` with `RECBENCH_MEM=1`.

**One slot proven alone** (`csbench` on `target/c1/slot.cs`: 3,116,286 AND, 938,473 BMUL,
1,636,689 ZERO rows, 5.97 M words; one block), as the tenth agent's prover ran it: **peak 5.59
GiB** (5.00 GiB of live heap).

| What is held | GiB | Lives |
|---|---|---|
| The constraint system in memory (16.6 M operand vectors, 90 M terms; the 1.23 GiB file is read whole beside it while it is parsed: 2.68 GiB transient) | 1.47 | set-up to the end, although its last reader is the column assembly |
| Shift keys (`KeyCollection`: 659 + 219 + 46 MiB) and the NTT domain (64 MiB); a 668 MiB scatter array while they are built | 0.97 | set-up to the end, although their last reader is the shift reduction |
| The trace: packed witness 128 MiB, the channel's copy of it 128 MiB, **the codeword at rate 1/8, 1,024 MiB**, the Merkle tree 128 MiB (leaves are cosets of 16 symbols) | 1.41 | commit to the end |
| Sumcheck tables: BinMul 96 MiB, BitAnd 3 x 128 + 96 MiB, shift reduction 128 + 256 + 256 MiB (phase 2 and the monster segments), the first fold 64 + 16 MiB | 1.30 | each made in its phase and **never returned**: the pin's buffer pool keeps every block |
| Witness words | 0.05 | |
| Freed blocks the system allocator keeps with their pages dirty (footprint above live heap) | 0.6 to 1.1 | |

The trace is 25% of the peak; three quarters is the constraint system, the keys, tables of
finished phases, and allocator residue. None of the wiring polynomials is materialised (the
wiring claim is deferred); the "transparent polynomial" of the opening is the ring-switch
equality indicator, inside the 128 MiB class of the opening's first fold.

**A node** is one proof of the stamped system (`stamp::Layout::system`): the slot's constraint
system is **copied K times** and the keys are built over the copy, so the two largest rows of
the table are paid K times, and `recbench` held the slot's own system, main's circuit and the
leaf families beside them: 7.76 GiB at K = 1 (M, this run, without the final verification),
17.4 GiB killed at K = 3 (11.5).

### 12.2 Reductions (each built, each measured)

| # | Reduction | Where | One slot (GiB) | Level-0 node, K = 1 |
|---|---|---|---|---|
| | As found | | 5.59 | 7.76 |
| R-1 | Releasing pool: a returned block is freed (VENDOR.md change 37) | `BufferPool::set_release` | 5.45 (heap peak 4.98 to 4.29, but see R-3) | |
| R-2 | The consuming prover (change 38): columns first, the constraint system dropped before the commitment, the multiplications' columns after BitAnd, the keys after the shift reduction | `Prover::prove_once` | 4.02 | 5.05 |
| R-3 | Large blocks (1 MiB and more) mapped and unmapped directly; stored constraint systems mapped, not read. The system allocator keeps freed large blocks dirty, so R-1 and R-2 alone leave the footprint 0.6 to 1.1 GiB above the live heap | `memprof::direct_large`, `MappedFile` | **3.31** (with R-2) | 4.58 |
| | `recbench node0` frees what the outer prover does not read (the slot's own system, main's circuit, the leaf families) | `examples/recbench.rs` | | **3.49** |
| R-4 | Small blocks of the key builder and of the constraint systems cut from an arena whose chunks leave the footprint when empty (0.75 GiB a slot of residue otherwise) | `memprof::arena`, `arena_all` | | 3.45 (K = 3: 12.73 to 11.30) |
| R-5 | Keys built after the columns from the consumed constraint system (change 39): the system and the finished keys are never held together; the builder's peak (13.1 GiB at K = 4) leaves the proving process | `Prover::setup_without_keys`, `prove_once_with`, `KeyCollection::build_consuming` | | 3.45 (K = 4 at rate 1/4: 13.14 to 9.98) |
| R-6 | Rate 1/4 for NODE proofs (the row exists: 225 queries): codeword and tree halve | `recbench node0 <k> <dir> 2` | | K = 4: 9.98 (12.6 at rate 1/8, by the law below) |

Every proof named in this section was verified natively in a process of its own
(`node0 .. verifyonly`): K = 1 and K = 3 at rate 1/8, K = 4 at rate 1/4, each with the refusal
of a changed claim word. The consuming provers write the transcript `prove` writes, byte for
byte (test `the_consuming_provers_write_the_same_proof`, three circuits, both fields).

Not built: streaming witness generation (the witness words are 0.05 GiB a slot: not a term);
the codeword and tree computed in blocks (12.4).

### 12.3 Largest capacity proven, and the footprint law

| Level-0 node (M) | Rate | Whole system (AND; BMUL rows) | Proof bytes | Peak footprint | Peak phase |
|---|---|---|---|---|---|
| K = 1 | 1/8 | 3,383,503; 940,338 | 582,144 | **3.45** (was 7.76) | building the stamped system; shift reduction 3.19 |
| K = 1, one thread | 1/8 | | | 3.45 | the same: **the footprint does not depend on the thread count** (1 and 3 threads) |
| K = 2 | 1/8 | 7,603,352; 1,989,575 | 626,912 | **6.68** | shift reduction 6.24 |
| K = 3 | 1/8 | 11,822,829; 3,038,828 | 676,704 | **11.30** (was killed at 17.4) | shift reduction, phase 2 |
| **K = 4** | 1/4 | 16,043,274; 4,088,081 | 744,256 | **9.98** | shift reduction, phase 2 |

**K = 4 is the largest capacity proven on this machine** (at rate 1/4; K = 3 at rate 1/8).
Main fits in the last slot's block at every capacity tried (slot 3.12 M AND rows and 5.97 M
words of 2^22 and 2^23; main 0.27 M to 0.34 M rows), so **K slots are K blocks and the
capacities that waste no padding are 1, 2, 4, 8**, not 3, 7, 15 as at the pin's row (9.3 i).

**Footprint law** (M at K = 1 to 4, heap by phase; `B` the blocks, `K` rounded up to a power of
two; GiB; threads do not enter):

```
proving peak (shift reduction, phase 2)  =  0.2 + 1.05 K + t(rate) B
    1.05 K : shift keys (1.03 a slot; freed after the shift reduction)
    t(1/8) = 2.06 : codeword 1.00, tree 0.125, packed witness and the channel's copy 0.25,
                    shift tables 0.625, witness words 0.06
    t(1/4) = 1.50 : codeword 0.50, tree 0.06, the rest the same
set-up peak (keys built in the proof, R-5) =  0.5 + 2.0 K      (below the proving peak)
```

| K | Rate 1/8 | Rate 1/4 | Parallel node provers a 64 GB host holds (rate 1/8; 1/4) |
|---|---|---|---|
| 1 | 3.3 (M 3.45) | 2.8 | 18; 22 |
| 2 | 6.4 (M 6.68) | 5.3 | 9; 12 |
| 3 | 11.6 (M 11.30) | 9.4 | 5; 6 |
| 4 | 12.6 | 10.4 (M 9.98) | 5; 6 |
| 8 | 25.1 | 20.6 | 2; 3 |

Per slot the law is **3.2 GiB at rate 1/8 and 2.6 GiB at rate 1/4** (before: 7.8 at K = 1). A
16-core, 64 GB host holds 20 slots in flight at rate 1/8 and 24 at rate 1/4, whatever the
capacity; whether its 16 cores or its memory bind depends on the core-seconds a slot (12.8).
**The target of K = 7 (or 8) within 12 GiB is not met**: 25 GiB at rate 1/8, 21 at rate 1/4.

### 12.4 What takes capacity 8 under 12 GiB (designed and sized from the anatomy; not built)

1. **Keys shared between the slots (1.05 K to about 1.1 once).** The keys of block k are the
   slot's keys with the word index offset by `k 2^23` and the row index by `k 2^log_rows[op]`;
   main's keys are a small collection of their own. The shift reduction's two readers of the keys
   (phase 1's `build_g`, phase 2's `build_monster_segments`) iterate words in order: they take
   a view "slot keys, K times, with offsets, then main's". The whole constraint system is then
   never built either (columns are assembled per block from the slot's system).
2. **The first oracle stored in the subfield (codeword 1.00 to 0.50 a block at rate 1/8, 0.25
   at rate 1/4).** Under form T every cell is in the 128-bit subfield `L`, and the Reed-Solomon
   code's evaluation domain lies in `L` too (`BinarySubspace::with_dim` takes the field's
   first basis elements, which are GHASH coordinates: read in the code, not yet tested), so every codeword symbol of the trace oracle has a
   zero upper half (8.2 already notes the oracle's alphabet may be `L`). Stored as 16 bytes and
   hashed as the 32 bytes the proof format has, nothing changes for the verifier; the packed
   witness and the channel's copy halve as well.
3. The shift reduction's two 256 MiB tables a block (0.5 B) are then the largest term.

With 1, 2 and rate 1/4 (E from the table of 12.1): `1.6 + 0.2 K + 1.0 B`, K = 8 in **about 11
GiB**; with rate 1/8, 13 GiB.

### 12.5 The cap layer by rate (C), and the slot that verifies a rate-1/4 node (M)

The shapes of a node proof's opening by rate (`recbench friinfo`; a node of 2^25 committed
words, four blocks): rate 1/2, 368 queries, trees of depth 22, 19, 16, 13, 11; rate 1/4, 225,
depths 22, 19, 16, 13, 10; rate 1/8, 184, depths 23, 20, 17, 14, 11, 9; rate 1/16, 168, depths
24, 20, 17, 14, 11, 9. Rows of the Merkle part of a circuit that verifies such a proof, by cap
layer `L` (C: `merklecount`, BLAKE3 gadgets built; script `target/logs/merklecap.sh`):

| Rate, queries | L = 5 | L = 6 | L = 7 | L = 8 | L = 9 |
|---|---|---|---|---|---|
| 1/2, 368: AND; BMUL | 4,559,640; 393,024 | 4,280,760; 613,824 | 4,028,440; 1,070,144 | 3,829,240; 1,997,504 | 3,736,280; 3,866,944 |
| 1/4, 225 | 2,988,760; 238,500 | 2,828,440; 373,500 | 2,694,680; 652,500 | 2,614,040; 1,219,500 | 2,639,640; 2,362,500 |
| 1/8, 184 | 2,789,584; 231,104 | 2,638,192; 363,584 | 2,518,672; 637,376 | 2,462,896; 1,193,792 | 2,534,608; 2,315,456 |
| 1/16, 168 | 2,690,496; 212,352 | 2,555,040; 333,312 | 2,451,456; 583,296 | 2,411,616; 1,091,328 | 2,499,264; 2,115,456 |

The AND rows are flat near the pin's rule (`ceil(log2 q)` = 8 or 9: within 2% to 7% of the
minimum from L = 6 up) and the BMUL rows double a level. A slot's cost is set by its padded
sizes (9.2 b): 2^22 AND rows and a 2^20 BMUL domain. So **the best depth is the deepest layer
that keeps the slot's BMUL rows within 2^20**, and one level lower costs 5% of the AND rows.
A slot has about 0.24 M to 0.51 M BMUL rows outside the Merkle part (transcript, transposes,
the terminal evaluation: measured slots less the counted Merkle part).

| Rate | Cap layer the row now carries | Evidence |
|---|---|---|
| 1/8 | 7 (unchanged) | M: 874,420 to 938,473 BMUL rows a slot (K = 1 children, 11.4). E: a slot that verifies a four-block child has one more tree and comes to about 1.04 M, within 1% of 2^20: **compile it before the capacity is fixed, and take 6 if it passes 2^20** |
| 1/4 | **6** (was 7) | M at 7: the level-1 slot of a K = 4 child is 3,563,176 AND (2^22, 85.0%), **1,164,280 BMUL (pads to 2^21)**, 7,045,438 words (2^23, 84.0%). C at 6: 279,000 fewer BMUL rows (about 885,000: 2^20) for 133,760 more AND rows (3.70 M, 88%). The slot at 6 was not compiled: the compile at 7 peaked at 11.97 GiB |
| 1/16 | 7 | C: Merkle part 583,296 |
| 1/2 | 5 | C only; and the Merkle part alone is 4.56 M AND rows: **a slot that verifies a rate-1/2 node does not fit 2^22**. Rate 1/2 is not a node rate |

`Row::layer_cap` was already a field of the row and of the identifier (change 35); the
category 1 rows now take it from a table by rate (`params::CAT1_LAYER_CAPS`; test
`the_cap_layer_is_a_field_of_the_row_by_rate`). A rate-1/4 proof made before this change (the
K = 4 proof of 12.3, cap 7) is under another identifier. Provenance: Original (the Ycash
developers, 2026): a parameter choice on the pin's rule (`optimal_verify_layer`, whose
balance, layer width equal to the query count, is the pin's); no soundness term moves (the cap
layer is sent in full and hashed to the root at any depth).

**Rate 1/4 for node proofs** therefore keeps the slot's padded sizes (2^22, 2^20 at cap 6,
2^23) and halves the codeword. Its price: 15% of the slot's free rows. With main's 0.39 M to
0.63 M rows of levels 1 to 3 (11.4) a rate-1/4 merge slot (3.56 M to 3.70 M) leaves 0.49 M to
0.63 M: main fits in the last block at level 1 and not at level 3, where main takes a block of
its own (capacities 3 and 7 there). Not certified beyond the row's query count (2a.2's formula:
225 queries at rate 1/4).

### 12.6 F-2 for system B: the wallet circuit at specification 0.4, T1 against T1b (C; not built)

Specification read: `yugen-spec` `main` at tag `spec-0.4` (`0579f26`), `spec/CHANGELOG.md`, the
table for the circuit teams and its rows added by the review (no layout changed in the fixes;
re-read after the merge). Method (`examples/f2count.rs`): everything of the mode-0 statement
outside Falcon and `H_sig` is built with the circuit's own gadgets three times (0.3.4's layout as
`src/statement.rs` has it, 0.4 with T1, 0.4 with T1b) and the difference is added to the
measured circuit. Every equality and packing covers all six lanes of a 48-byte value
(SPEC-146); selectors are derived from the digits of `pos` (the form SPEC-147 allows); T1's
children are witness words bound by conditional equalities as today (4 + 24 AND rows a level);
T1b swaps the pair by one mask (6 AND rows a level, no selector or child is a witness).

| Mode-0 wallet circuit | AND rows | Committed words | Keccak-f | Public words |
|---|---|---|---|---|
| 0.3.4 (measured) | 112,710 (2^17: 18,362 to spare) | 130,684 (2^17: 388 to spare) | 78 | 36 |
| **0.4, T1** | **137,134: over 2^17 by 6,062; 2^18, 125,010 to spare (52.3%)** | **155,112: over by 24,040; 2^18, 107,032 to spare (59.2%)** | 118 | 42 counted (the specification's `E_B` is 44 words) |
| **0.4, T1b** | **135,734: over by 4,662; 2^18, 126,410 to spare (51.8%)** | **154,192: over by 23,120; 2^18, 107,952 to spare (58.8%)** | 118 | the same |

**Both shapes take the circuit to 2^18, and T1b is smaller by 1,400 AND rows and 920 words
(1.0% and 0.6%).** The tree costs the same 80 Keccak-f a transfer in both shapes; what differs
is the selection (560 against 240 AND rows a spend) and the path witness. Neither shape can
return to 2^17: 24,000 committed words would have to go, and the 40 added permutations alone
are about 24,000. The choice between T1 and T1b is therefore free for system B's leaf size;
the leaf doubles either way (prover time and footprint about twice 8.3's, E; the slot that
verifies it gains one level a tree, E about +3%, inside 2^22). The statement's other 48-byte
digests (`cm`, `nkc`, `rho`, `anchor_root`, the leaf digest) are in the counts above: they add
no permutation (`H_cm` 176 bytes and `PRF_nf` 132 stay at two and one), 2 lanes a value. Mode 1
(E from the same deltas): 91,966 + 24,400 AND rows and 93,044 + 24,400 words, about 116,400 and
117,500: **mode 1 stays within 2^17** before its registry path's 48-byte lanes (40 levels a
spend, +2 lanes: about +500 rows), so the two modes would have different sizes unless mode 1
is padded. Not counted: the stack size and the prover's peak at 2^18 (the circuit is not
built); the bundle side (`pi` 345 bytes, `H_leaf-pi` 349 bytes in, three permutations as now).
Places that change: the list of 11.7 stands; add `src/statement.rs:168-183` (the path loop:
level count, children a node, the node's byte layout with the frame first and the zero
padding), `native::TREE_DEPTH`, `id::NODE` 0x21 or the new 0x2c, `SHA3_PAD` no longer used by
any call, and `witness.rs`'s path serialisation (60 or 40 siblings of 48 bytes).

### 12.7 Query groups, D-6, C-4: not built in this run

Order of work was memory first; query groups were not started. State by counts (M, this run):
the final verifier's own wiring table of a level-0 node is 92.2 M terms at any capacity (one
slot and main), the four carried claims 3.8 M terms; C-4's family of one child is unchanged
(87 M to 93 M terms, 1.5 GiB a family, 11.4). D-6 and C-4 are open as 7.4 and stop-note item 3
describe them. With query groups the stamped block becomes a query's rows and the key sharing
of 12.4 item 1 is the same mechanism (one group's keys, repeated): build them together.

### 12.8 What is timed (M; plain heavy slot, admitted at a 1-minute load of 5.6 to 8.4)

`bench/timed-20261119-k.sh`, results `bench/results/timed-20261119-k.txt`; every step ran. The
first timings of any category 1 circuit. One run each (the leaf: median of five). Node rows:
four threads, the consuming prover with direct mapping.

| Object | Core-seconds (wall) | Size, footprint |
|---|---|---|
| Wallet leaf, zero knowledge, rate 1/8: prove | 0.78 on one thread; 0.38 s wall on four, 0.31 s on ten | 644,736 to 649,824 bytes; 1.15 GiB |
| Wallet leaf: verify | 67 to 80 ms | |
| One slot proven alone (`csbench`), one thread | **3.50**: commitment 1.43 (41%), shift reduction 1.18 (34%), BitAnd 0.31, opening 0.24, BinMul 0.13; keys 1.00 at set-up | 579,104 bytes |
| The same, four threads | 4.49 (1.26 s) | |
| Level-0 node, K = 1 | prove 4.42 (1.20 s) + keys 1.05 + main witness and batching 0.45 = **5.9 a slot** | 3.42 GiB |
| Level-0 node, K = 2 | 9.03 + 2.07 + 0.73 = 11.8: **5.9 a slot** | 6.75 GiB |
| Level-0 node, K = 3 (four blocks for three slots) | 17.53 + 3.97 + 0.89 = 22.4: 7.5 a slot | 11.19 GiB |
| Level-0 node, K = 4 at rate 1/4, keys built in the proof | 18.66 + 0.85 + 1.17 = 20.7: **5.2 a slot** | 9.88 GiB |
| Level-1 node, one child | prove 4.82 + keys 1.02; **batching 20.8** (five families) | |
| Level-2 node, one child | prove 5.04 + keys 1.06; **batching 40.5** (six families) | |
| Level-3 node, one child | prove 4.86 + keys 1.12; **batching 59.3** (seven families) | |

Final verification was not timed as D-6 asks (query groups are not built); the verifier of one
slot's proof with its 85 M-term wiring table takes 470 ms on one thread and 138 ms on four.

**N = 1,500 from these values** (system B alone, the certified 184-query row, fan-in 4 at every
level: 1,500 leaf slots and 375 + 94 + 24 + 6 + 2 + 1 = 502 child slots):

| Part | Core-seconds |
|---|---|
| Level 0: 1,500 slots at 5.9 (rate 1/8, K = 2 or 4) or 5.2 (rate 1/4, K = 4) | 8,850 (7,800) |
| Levels 1 and up, proving: 502 slots at 5.9 | 2,960 |
| Batching as built: 375 children at 20.8, 94 at 40.5, 24 at 59.3, 9 at about 80 (E) | 13,750 |
| **Total as built** | **25,600** (24,500): **27 hosts of 16 cores for 60 seconds** |
| Total once C-4 is met (batching at 1.5 a child, the acceptance of stop-note item 2) | 12,600 (11,500): 14 hosts (12) |
| Of which keys (1.05 a slot; stored once a circuit they are read, not built) | 2,100 |

Against section 9.4's budget of 3,580 this is 7.2 times as built and 3.5 times with C-4 met;
9.4 estimated 6,700 to 9,500. **Memory against cores on a 16-core, 64 GB host:** a slot in
flight holds 3.2 GiB (rate 1/8) and takes about one core for 5.9 seconds, so sixteen cores hold
51 GiB of slots: the cores bind first, with 80% of the memory in use (before this run: 7.8 GiB a
slot, eight slots, half the cores idle). The batching prover's families (1.5 GiB a level,
7.25e9 bytes at level 3) are on top and are what C-4's query groups remove. The largest single
cost is now the batching of carried wiring claims, then the commitment and the shift reduction
of the slot's padded 2^22 rows.

### 12.9 Tests of this run (M; `bench/results/tests-20261119-k.txt`, `mem-20261119-k.txt`)

| Suite | Result |
|---|---|
| Vendored `binius-compute`, `binius-prover`, `binius-verifier` (library and integration tests, pin's field) after changes 37 to 39 | pass (13 + 92 + 19 + 1 + 11, among them the three new tests) |
| Vendored `binius-prover` `prove_verify` in the 256-bit field (through the untimed slot: 6.38 GiB) | pass, 19 of 19 |
| `tests/memprof.rs` (large and small blocks keep their contents and leave the footprint) | pass |
| This repository's library tests, both builds; `transcript_binding`, `stamp`, `memprof` in `cat1t,blake3` after the cap-layer table | pass |
| Native verification of every node proof of 12.3 (`node0 .. verifyonly`, a process of its own) | accepted; a changed claim word refused |
| **Not rerun**: the other integration tests of this repository in either build, the vendored `binius-iop`, `-iop-prover` and `-recursion` suites (none of their sources changed; `IOPProver::prove` is now a call of `prove_staged`, which the prover's own suites cover), the three heavy `zk_*` tests | not run |

## 13. Twelfth agent (2026-11-19): the batching cost (C-4), one slot's shift keys for every copy, the timed chain

Marks as before: **M** measured, **C** counted, **E** estimate. Raw results:
`bench/results/batch-20261119-l.txt` (script `bench/batch-20261119-l.sh`; every record is a
TIMED run through the plain heavy slot, four threads, with the 1-minute load printed in its
header: 6.8 to 7.8 for the anatomy and the first comparison, 3.9 to 4.7 for the chain of 13.5,
6.0 to 6.8 for the K = 2 and K = 4 rows at rate 1/8). Build: `cat1t,blake3`, 184 queries at rate
1/8 unless a row says rate 1/4 (225 queries).

### 13.1 Anatomy of the batching prover as found (M, by instrumentation)

Instrument: `batch::profile` (spans of wall and processor seconds by label; off unless
enabled), `recbench lnode` with `RECBENCH_BATCH_PROFILE=1`, `RECBENCH_BATCH_ONLY=1`,
`RECBENCH_BATCH_OLD=1`. A level-`d` node of one child (K = 1 everywhere), the prover of
`src/batch.rs` on the stamped families of section 7.2:

| What | Level 1 | Level 2 | Level 3 |
|---|---|---|---|
| Batching, core-seconds (this run; section 12.8 had 20.8, 40.5, 59.3) | 23.1 | 42.9 | 60.9 |
| Wiring families batched (one per level below), terms each | 1: 93.4 M | 2: 93.4 M, 87.5 M | 3: 93.4 M, 87.5 M, 90.5 M |
| Per wiring family: six passes over every term, one per 12-bit chunk of the 68-variable point | 17.7 (2.7 to 3.2 a pass) | 17.6, 15.6 | 16.2, 15.7, 15.8 |
| Per wiring family: the final evaluation `S~(r)` (a seventh pass, with every table lookup of the index) | 4.8 | 4.6, 4.2 | 4.0, 4.5, 4.1 |
| The four leaf families together (2.9 M, 0.33 M, 995 and 0.59 M terms) | 0.6 | 0.7 | 0.6 |
| Round messages and folds; main's witness population | under 0.01; 0.006 | the same | the same |

1. **Everything is passes over the terms of one slot's wiring**: 78% is the six chunk passes
   and 21% a final evaluation that recomputes what the last table already determines. Nothing
   is committed and nothing is re-proved; the in-circuit part is 0.006 core-seconds.
2. **A pass costs 30 ns a term** (five table lookups and four products in the 256-bit field on
   a 128-bit index) where the grouped evaluator of `src/wiring.rs` spends 5 ns: the prover did
   not use the structure of the address (segment, low address, word, row).
3. **What grows with the level is the number of wiring shapes carried**: a level-`d` node
   batches, for each of the `d` levels below, its children's claims on that level's wiring. Each
   costs the same 22 core-seconds, so the cost a child is `22 d`. The growth is in the protocol
   (one claim a shape a node, C-2), not in the size of anything.
4. **Per claim, not per reduction**: with four children (M: 53.5 core-seconds, 13.4 a child)
   the passes cost 12.6 falling to 4.9 core-seconds as the chunks advance: a term's
   products above the chunk are repeated for every claim.
5. Outside the reduction, once a process and not a child's cost: reading a slot's constraint
   system and building main, 2.5 core-seconds a level; building a family, 0.6. A host does
   both once per slot shape.

### 13.2 The phased batching prover (`src/phased.rs`; built, tested, measured)

The protocol is `batch::reduce` unchanged: the same rounds in the same order, the same
messages. What changed is how the prover computes them. The index of a term is
`segment | low address | word | row`; the rounds bind those fields in that order, and for each
field one pass over the terms gives a table over that field alone:

| Phase | Table | Passes | Core-seconds (M, 91 M terms) |
|---|---|---|---|
| A: segment and low address (21 rounds) | per claim, a list over the few hundred distinct low addresses: `sum of eq(z_i.y, word) eq(z_i.x, row)` | one a claim | 0.55 to 0.72 a claim |
| B: words (24 rounds) | per claim, over the words: `sum of eq(r.low, key) eq(z_i.x, row)`, read from the terms grouped by word | one a claim | 1.0 to 1.35 a claim |
| C: rows (23 rounds) | once, over the rows: `sum of eq(r.low, key) eq(r.y, word)` | one in all | 0.8 |
| Rounds: a dense table against each claim's eq tensor; folds | | | 0.26 a claim |
| The value `S~(r)` handed to the verifier | what phase C's table folds to | none | 0 |

A stamped system is held as *parts* (`phased::Shape`, built by `stamp::Layout::shape`): a
slot's terms once per operation and segment, with the list of copies `(word block, row
block)`; main's terms as parts of one copy. In a phase a part is a table over its local bits
times a short list over the block bits, so a phase reads one slot's terms whatever the
capacity. Building a shape (the terms sorted by row, and grouped by word a second time: 12
bytes a term, 1.1 GiB a slot shape) takes 3.9 to 4.7 core-seconds once per slot shape and host
(a family took 0.6). Tables hold only the rows and words that carry a term, and tables that share their
block list are added as they are made (four claims: 3.7 GiB peak footprint; before that
change 12.4).

Tests (`tests/stamp.rs`, both builds):
`the_phased_prover_sends_the_messages_of_the_chunked_prover`: at capacities 1, 2, 3, 4, 7 and
for 1, 2, 3, 4 claims (one at a hypercube point) the phased prover, on the stamped shape and
on the whole system as a plain shape, returns from the same transcript the same reduced claim
as the chunked prover of `batch.rs` (so every message agrees), the claim holds under the
pinned evaluator, the shape's evaluation equals the pinned evaluator on random and hypercube
points, and a false claim is refused. On the real circuits the reductions of 13.5 are checked
by main's circuit (the witness is satisfied) and by the native verification of every node
proof and every carried claim (`lverify`).

**Soundness accounting.** No round, challenge or message of the batching step changes, so its
accounting is section 3.6.2's: `(K - 1 + 2 n + 1) / |F|` a reduction with `n <= 77` in the
256-bit field (2^-248), the calculator's `batching_rounds` row (`binius64.py`). There is no new
error term. **Provenance: Adapted.** The phase structure is the linear-time sumcheck for GKR
functions of Xie, Zhang, Zhang, Papamanthou and Song, "Libra: Succinct Zero-Knowledge Proofs
with Optimal Prover Computation", ePrint 2019/317, section 3.3 (phase one and Algorithm 4,
phase two and Algorithm 5, Algorithm 6, Theorem 2; read in the supplied copy). Changed here
(the Ycash developers, 2026): three phases over the address fields of a Binius64 wiring vector
in place of two over a gate's inputs; several claims at different points; parts with copies
for stamped systems; tables over the occupied rows and words only.

### 13.3 Batching cost a child, before and after (M)

| Node (one child unless said) | Before (13.1) | After, load 6.8 to 7.8 | After, load 3.9 to 4.7 (13.5) |
|---|---|---|---|
| Level 1 | 23.1 (20.8 in 12.8) | 3.5 | **2.66** |
| Level 2 | 42.9 (40.5) | 6.8 | **5.22** |
| Level 3 | 60.9 (59.3) | 9.6 | **7.88** |
| Level 1, four children: total; a child | 53.5; 13.4 | 10.3; **2.6** | not rerun |

A wiring family costs 2.6 core-seconds a claim (was 22): a factor 7.6 to 8.7 at one child, 5.2
at four. Against proving the child: a child here is one slot, 4.8 core-seconds (13.5), so
batching it is 55% of proving it at level 1 and 1.6 times at level 3; a child of four slots is
15.8 to 19 core-seconds, so batching it is 14% to 16% at level 1, 28% to 33% at level 2 and
41% to 50% at level 3. **C-4's acceptance ("well under proving it") is met at level 1 for
children of four or more slots and is not met at level 3.** The two per-claim passes are the
floor of this protocol (each claim's point must meet every term in the first phase, and its
other coordinates in the second); what is left is the number of terms and the number of
claims:

1. **Terms: query groups** (section 7.4). A slot is a residue and 184 (or 225) copies of one
   query's rows; as parts with copies the shape holds one query's terms and the residue's,
   about a ninth of the slot's (E from 9.2: the Merkle part is 81% of the rows). The prover of
   13.2 reads such a shape as it is: nothing in `src/phased.rs` changes. Batching then costs
   about 0.3 core-seconds a claim (E). Not built: it needs the verifier circuit recorded per
   query (7.4 items 2, 4, 5).
2. **Claims: capacity 8 and one merge shape.** A node proof gives one claim whatever its
   capacity, so a tree of fan-in 8 has 245 claims at N = 1,500 where fan-in 4 has 669 (13.6).
   One merge circuit for every level above 0 (the child's key digest a public input, unused
   claim places switched off by a flag) caps the claims a child at three for any depth and
   leaves the final verifier two shapes to evaluate instead of `d + 1` (13.7). Not built; a
   statement-level change for the lead architect.
3. Tried and dropped: a full eq tensor over the words in phase A in place of two half tensors
   (2.32 against 2.15 core-seconds for four claims: no gain).

### 13.4 One slot's shift keys for every copy (VENDOR.md change 40; built, tested, measured)

Step 1 of 12.4. `KeyCollection::stamped(slot, main, k, log_block, log_rows)`: the collection
holds the keys of ONE slot (built from `stamp::Layout::slot_only`: the slot's constraints as
the first copy) and main's keys; the two readers of the shift reduction
(`g_segments`, phase 1; `build_monster_segments`, phase 2) read copy `c` of the slot with its
words at `c << log_block` and the constraint table at `c << log_rows[operand column]`
(`Key::accumulate_wide_at`). Nothing else in the prover changes and nothing in the proof.

| | Before | After (M) |
|---|---|---|
| Shift keys in a node prover's footprint | 1.05 GiB a slot | 1.05 GiB once, plus main's (0.1 to 0.3) |
| Keys built per node proof | 1.05 core-seconds a slot | main's only: 0.19 (K = 1), 0.5 (K = 2), 0.7 to 0.9 (K = 4); the slot's keys once per slot shape and host (0.9 to 1.2 core-seconds) |
| K = 2, rate 1/8: largest footprint | 6.68 GiB | 5.66 |
| **K = 4, rate 1/8** | 12.6 by the law of 12.3: not run | **9.65 GiB, proven and verified** |
| K = 4, rate 1/4 | 9.98 | **8.08, proven and verified** |

Tests: `the_keys_of_one_slot_prove_the_whole` (`tests/stamp.rs`, both builds): at capacities 1,
2, 3, 4, 7 the prover with stamped keys writes, byte for byte, the proof it writes with the keys
of the whole system, and the proof verifies. On the real circuits: level-0 nodes of 1, 2 and 4
slots at rate 1/8, of 4 at rate 1/4, and the level-1 to level-3 nodes of 13.5, each verified
natively in a process of its own with the refusal of a changed claim word. The processes of
13.5 also build the slot's keys (their footprints include that build and its copy of the
slot's system); a host holds them built.

**Footprint law after this change** (replaces 12.3's first line): proving peak
`0.2 + 1.1 + m + t(rate) B`, `m` = 0.1 to 0.3 for main's keys. K = 8 at rate 1/4 is then 13.5
GiB (was 20.6). **Capacity 8 is not proven on this machine**, for two reasons that are both
sized and neither built: (a) the whole constraint system is still built for the operand
columns (1.47 GiB a slot until the commitment: a set-up peak of 0.5 + 2.0 K, 16.5 GiB at
K = 8), to be replaced by columns assembled a block at a time from the slot's system; (b) the
first oracle stored in the subfield (12.4 step 2) takes the proving peak to about 11.5 GiB.
On a 64 GB host K = 8 at rate 1/4 runs as built (16.5 GiB at set-up, three provers a host by
memory, the sixteen cores bind first).

### 13.5 The chain, timed (M; load 3.9 to 4.7, four threads, one run each)

Phased batching, the slot's keys held, the consuming prover with direct mapping; every proof
verified natively afterwards (`lverify`, `node0 .. verifyonly`).

| Node | Prove | Main's keys | Batching and main's witness | Core-seconds a node | Before (12.8) |
|---|---|---|---|---|---|
| Level 0, K = 1, rate 1/8 | 4.14 | 0.19 | 0.44 | **4.77 a slot** | 5.9 |
| Level 0, K = 4, rate 1/4 (225 queries) | 14.10 | 0.69 | 0.98 | 15.8: **3.94 a slot** | 5.2 |
| Level 0, K = 2, rate 1/8 (load 6.0: an upper value) | 11.85 | 0.52 | 0.92 | 13.3: 6.6 a slot | 5.9 |
| Level 0, K = 4, rate 1/8 (load 6.4: an upper value) | 23.11 | 0.82 | 1.33 | 25.3: 6.3 a slot | not run |
| Level 1, one child | 4.38 | 0.22 | 2.66 | **7.3** | 26.6 |
| Level 2, one child | 4.73 | 0.26 | 5.22 | **10.2** | 46.6 |
| Level 3, one child | 4.84 | 0.36 | 7.88 | **13.1** | 65.3 |

The two rows taken at load 6 are slower a slot than K = 1 at load 4.6; section 12.8 measured
K = 2 at twice K = 1. Timings on this machine move by a quarter with the load: only the rows
at load under 5 are used below.

### 13.6 N = 1,500 restated (system B alone; from 13.5's rows at load 3.9 to 4.7)

Fan-in 4 at every level: 1,500 leaf slots, 502 child slots in 127 nodes above level 0, 669
wiring claims batched (375 at level 1, 2 x 94, 3 x 24, 4 x 6, 5 x 2). Batching at 2.6
core-seconds a claim (13.3, four children; leaf shapes included).

| Part | Certified leaf row (184 at 1/8), node proofs at rate 1/8 (M) | Certified leaf row, node proofs at rate 1/4 (lead decision; level 0 M, levels above E from M: the rate-1/4 merge slot has the same padded sizes, 12.5) |
|---|---|---|
| Level 0: 1,500 slots | 4.77: 7,160 | 3.94: 5,910 |
| Levels above, proving and main's keys: 502 slots | 4.6 to 5.2: 2,460 | 3.7: 1,860 |
| Batching: 669 claims at 2.6 | 1,740 | 1,740 |
| **Total** | **11,360: 11.8 hosts of 16 cores for 60 s** | **9,510: 9.9 hosts** |
| Section 12.8 | 25,600: 27 hosts | 24,500 |

Memory on a 16-core, 64 GB host: a slot in flight holds 2.3 GiB (K = 4, rate 1/8: 9.65 / 4) or
2.0 GiB (rate 1/4), the slot's keys once; sixteen cores of slots hold under 40 GiB: the cores
bind. The batching prover's shapes are 1.1 GiB a level (12 bytes a term), read-only and shared
by every process of a host that maps them.

Counted for the other rows (E; none of these slots was compiled in this run):

| Row | Slot | Fan-in 4 | Fan-in 8 (1,728 slots, 245 claims) |
|---|---|---|---|
| Certified, nodes at rate 1/4 | 2^22, 3.94 | 9,510 | 7,450 (6,810 + 640) |
| Candidate 107 at rate 1/8 (Johnson `m = 10`, conditional) | 2^21 if trimmed under it (9.4): 2.0; batching 1.3 a claim | 4,870 | 3,770 |
| Candidate 80 at rate 1/16 | 2^21: 2.0; 1.3 | 4,870 | 3,770 |

### 13.7 D-6: final verification (M by parts; not met)

A final verifier evaluates its own wiring claim and one carried claim a level below. Measured
on four threads (load 4.3 to 6.8): a level-0 node, 154 to 214 ms (own wiring of 91 M to 93 M
terms 133 to 182 ms, the four leaf claims 18 to 27 ms, the rest 4 ms); the own proof of a
level-3 node, 178 ms. The three carried wiring claims of a level-3 node are three more
evaluations of 85 M to 91 M terms (each as the own wiring; `lverify` builds their tables one at
a time and does not time them together). **Level 3 by parts: about 4 x 150 + 20 = 620 ms on
four cores against 100 ms: not met, by a factor 6.** What meets it (E): query groups (a shape's
evaluation falls to the residue and one query, about 17 M terms: 28 ms) take it to about
4 x 28 + 20 = 130 ms; one merge shape with a last batching reduction in the clear (13.3 item 2)
leaves two evaluations: about 76 ms. Both are needed; neither is built.

### 13.8 The remaining gap to 3,580 core-seconds (certified row, node proofs at rate 1/4: 9,510)

| Item | Core-seconds | What removes it | State |
|---|---|---|---|
| Fan-in 4 where 8 would do: 274 slots and 424 claims more | 2,060 | capacity 8: columns assembled a block at a time, the first oracle in the subfield (13.4) | sized, not built; runs on a 64 GB host as built |
| Batching at fan-in 8: 245 claims at 2.6 | 640 | query groups (to about 70); one merge shape | designed (7.4), not built |
| Of the slot's 6,100 below, padding: 3.1 M to 3.7 M real rows in a 2^22 domain, 6 M to 7 M words in 2^23 | about 1,500 (E: 25% of 6,100) | query groups as the stamped unit: a node's domain follows the real rows (9.4) | not built |
| Main's witness, main's keys, the leaf shapes' batching: 0.4 a slot | 700 | main's keys stored per node shape (0.17 a slot); the rest is hashing the claims | not built |
| The slot itself at the certified row: 3.5 core-seconds of proving for 2^22 rows (commitment 41%, shift reduction 34%, 12.8) | 6,100 at fan-in 8 | **a candidate row** (107 at rate 1/8 or 80 at rate 1/16): the slot under 2^21, 2.0 a slot, total 3,770 at fan-in 8 | a decision of the lead architect (9.7 item 1); nothing in this run changes that finding |

With every build item above and the certified row: about 5,100 to 5,400 (E), 1.4 to 1.5 times
3,580. With a candidate row and fan-in 8: 3,770 before query groups, about 3,000 after (E).

### 13.9 Node proofs at rate 1/4: the query count (lead decision; `soundness/node_rate4.py`)

The calculator (revision 7, `yugen-soundness --rev7 --category 1`) prints system B node rows
at rates 1/8 (184 queries, +0.21 bits) and 1/16 (168, +0.79) only. Computed with its own
functions (`tree_target(CAT1, proofs = 20,000)`, 600 challenges a proof, `queries_for`, the
Binius64 round model): **rate 1/4, 225 queries; the query round reaches 152.566 bits against
152.519: a margin of +0.047 bits** (224 queries: -0.631); the weakest algebraic round of a node
of 2^23 to 2^27 elements is the first fold, 231 to 227 bits. It is the count `src/params.rs`
already carries. **For the calculator's maintainers: add the system B node row at rate 1/4**; the
margin is a twentieth of a bit, so any growth of the tree bound or of the challenge budget
(2a.2) moves it to 226.

### 13.10 Tests of this run (M; `bench/results/tests-20261119-l.txt`, script `bench/vt-20261119-l.sh`)

The suites section 12.9 lists as not rerun are in this table.

| Suite | Result |
|---|---|
| Vendored `binius-compute`, `binius-prover`, `binius-verifier`, `binius-iop`, `binius-iop-prover`, `binius-recursion`: library and integration tests, pin's field, after change 40 | pass (15 test binaries, among them `prove_verify` 19, the recursion end-to-end 12 and zero-knowledge recursion) |
| Vendored `binius-prover` `prove_verify` in the 256-bit field (untimed heavy slot, 6.93 GiB) | pass, 19 of 19 |
| This repository, default build: library and every integration test (24 binaries; `zk_recursion_leaf` is ignored there by its own attribute) | pass |
| This repository, `cat1t,blake3`: library and the integration tests up to `wallet_witness_gen` (21 binaries) | pass, after one stored vector was regenerated (below) |
| `zk_recursion_leaf`, `zk_statistics` in `cat1t,blake3` (untimed heavy slot: 4.74 and 1.07 GiB) | pass |
| `zk_pad_rank` in `cat1t,blake3` | **not run**: 12.67 GiB (11.5); the light run reached it and the guard stopped it at 6.1 GiB |
| `tests/stamp.rs` in both builds (the two new tests) | pass |
| Native verification of every node proof of 13.4 and 13.5 in a process of its own, with a changed claim word refused (and a changed proof byte, levels 1 to 3) | accepted; refusals as stated |

Found by the rerun: `vectors/spbcs-b-256-blake3-shake256.json` no longer matched
(`the_transcript_of_a_wallet_proof_is_the_recorded_vector`, category 1 build). Its `statement`
field is the identifier of a rate-1/2 proof, and section 12.5 moved the cap layer of the
rate-1/2 category 1 row from 7 to 5 (commit `3eb07f0`) without rerunning this suite. The
vector is regenerated: the identifier and the bytes that follow from it differ, the number of
events does not (101 keys, 101 streams, 202 absorptions); the pin-field vector is unchanged
and passes, so nothing of this run moved a transcript. Two test helpers
(`tests/node_main.rs`, `tests/node_mode1.rs`) name the new field of `batch::Family`.

## 14. Thirteenth agent (2026-11-19): query groups built; the residue; the referee's conditions

Marks as before: **M** measured, **C** counted by building the circuit, **E** estimate. Every
run of this section went through the UNTIMED heavy slot or outside it at a 1-minute load of 13
to 40: **no timing of this section is a result**; counts, sizes, footprints and pass or fail
are. Raw results: `bench/results/qg-20261119-m.txt` (script `bench/qg-20261119-m.sh`),
`bench/results/qcount-20261119-m.txt`, `bench/results/johnson-20261119-m.txt`. Build:
`cat1t,blake3` (and `cat1t,blake3,johnson` for the candidate rows).

### 14.1 What is built (stop-note items 2 and, in part, 4)

Provenance of the construction: **Original (the Ycash developers, 2026)**; it carries out the
design of section 7.4. Sources consulted: the five papers of the reference directory contain
no stamped or grouped verifier circuit; the relation is to `src/stamp.rs` (one level up).

1. **The FRI query phase as a residue and groups** (VENDOR.md change 41). A channel that asks
   for it (`MerkleIPVerifierChannel::query_groups`) receives every tree's cap layer and the
   terminal codeword as before and is handed the per-query work once
   (`defer_queries`: indices, fold challenges, the first coset of the terminal vector). The
   builder channel records that work as a second circuit of `unit` queries
   (`binius_recursion::QueryGroups`; the same `FRIQueryVerifier` code, `verify_queries`).
   A native verifier is unchanged, operation for operation.
2. **Shared words and nested stamping** (`stamp::Layout::with_shared`, `Piece`, `pieces`,
   `shape_of`). A slot's last public words can be, for every copy, private words of main (cap
   layers, challenges, the first coset); a block can open with the slot's private words
   (`private_first`), so that a slot which is itself a stamped system keeps its blocks aligned
   in a node's block. The terms of any such system are *pieces with copies*, and a node's
   wiring shape (`phased::Shape`, which the batching prover and `Shape::evaluate` already
   read) is built from one group, one residue and main.
3. **The grouped slot** (`src/groups.rs`): the residue with the group stamped
   `ceil(queries / unit)` times; its witness from the residue's replay and the openings the
   replay kept. It is an ordinary constraint system: the pinned prover and verifier, the
   stamped keys of change 40 and every level above read it as any slot.

Tests (`tests/query_groups.rs`, both category 1 builds):
`a_nested_system_holds_exactly_when_its_parts_do_on_the_shared_words` (group counts 1 to 8
under capacities 1 to 4; a group given another value of a shared word, and a changed private
word of the last group, are refused); `the_nested_shape_is_the_wiring_of_the_whole` (the shape
of one group, one residue and main equals the pinned evaluator of the whole system on random
and hypercube points; the phased prover sends on it what it sends on the whole; a false claim
is refused); `recorded::a_proof_verifies_as_a_residue_and_query_groups` (a real proof at 184
queries in groups of 2 and of 6, at 226 queries in groups of 2 and of 1: the slot's system
holds on the replay and not after a changed statement, a changed proof byte at three places or
a changed private word of a group). On the real circuit: 14.2.

**Soundness accounting (for the referee, in the style of 10.2.1). Deviation D-grp.** The
predicate the in-circuit verifier decides is unchanged: the residue and the groups together
perform the checks of `FRIQueryVerifier::verify` on the same values. What differs from the
single circuit: (i) a value the groups read is one committed word of the whole system, equal
by constraint to the residue's (indices and challenges through an asserted copy; cap layers
and the first coset are the residue's own input words); (ii) each cap layer is folded to its
root once, in the residue, and a group's climb ends at that layer (as before); (iii) **one
terminal vector a proof**: the residue receives it once, checks it against its root, folds
every coset, and its first `2^{n_f}` elements are the shared words every group evaluates
(referee condition C-6 (c)); (iv) when the query count is not a multiple of `unit` the last
query is verified again in the unused places, which accepts nothing more. No round, challenge
or message changes; the calculator's rows are untouched. **Error term added: none.** BR-1 and
BR-5 hold on this path (14.7).

### 14.2 The level-1 slot with query groups (M: recorded, compiled, replayed on the stored child proof)

`recbench qslot 1 target/c1 3 1 1`: the verifier of the K = 1 level-0 node proof of
`target/c1` (184 queries, rate 1/8, cap layer 7), groups of two queries.

| | Single circuit (11.4, 12.5) | Residue | One group (2 queries) | Slot (residue and 92 groups) |
|---|---|---|---|---|
| AND rows | 3.12 M to 3.56 M | **923,273** | 21,008 (block 2^15) | 3,926,169 (2^22) |
| BMUL rows | 0.87 M to 0.94 M | 138,970 | 8,122 (2^13) | 892,564 (2^20) |
| ZERO rows | 1.64 M | 337,293 | 12,027 (2^14) | 1,840,264 |
| Words | 5.97 M | 1.55 M | 43,149 (2^16) | 7,555,805 (2^23) |
| Wiring terms | 85.5 M with main | 19,870,211 | 643,523 | |
| Compile: resident, footprint of the whole run | 8.4 to 12 GB | | | 1.9 GB; 5.98 GiB for the run with the whole system built for the check |

The slot holds on the replayed proof (`ConstraintSystem::verify`); a changed carried claim, a
changed proof byte and a changed opening byte are refused; the nested shape equals the whole
system's wiring at a random point (28,200,211 terms read against 85,507,370).

**Finding: the residue is 0.92 M AND rows, three times the 0.3 M of section 7.4.** The node's
wiring shape is therefore read in 28.2 M terms (group 0.64 M, residue 19.87 M, main 8.57 M),
a third of the 85.5 M of the single circuit, not a ninth. The cap layers are a small part of
it (C: 6 trees of 127 compressions at 166 AND rows each, 126,000; moving the cap from 7 to 3
takes 100,000 rows off, 14.3). The rest (transcript stream function, sumcheck arithmetic in
the 256-bit field, the terminal tree, the public segment) was not separated in this run: a
gate census of the residue by subcircuit is the next step, and the cut it has to find is
about a half (14.5).

### 14.3 Group size, cap layer and the padded slot (C: recorded and compiled, not replayed)

A block is padded per operation to a power of two, so the slot's sizes are
`groups x pad(group) + residue`. `RECBENCH_QUERIES=<n>,<cap> RECBENCH_UNIT=<u> recbench qslot`.

| Row of the verified proof | Unit | Residue AND | Group AND; BMUL; words (pad) | Slot AND; BMUL; words | Fits 2^22, 2^20, 2^23 |
|---|---|---|---|---|---|
| 184 at 1/8, cap 7 | 2 | 923,273 | 21,008 (32,768); 8,122 (8,192); 43,149 (65,536) | 3,926,169; 892,564; 7.56 M | yes |
| 184 at 1/8, cap 7 | 6 | 923,273 | 63,016 (65,536); 24,110 (32,768); 128,911 (131,072) | 2,952,369; 1,146,120; 5.61 M | BMUL 2^21 |
| 184 at 1/8, cap 5 | 2 | 843,593 | 24,328; 4,442; 44,631 | 3,849,809; 888,884; 7.43 M | yes |
| 184 at 1/8, cap 3 | 2 | 823,673 | 27,648; 3,642 (4,096); 48,991 | 3,833,209; 515,348; 7.40 M | yes; BMUL 2^19 |
| **226 at 1/4, cap 6** | 2 | 870,653 | 21,324; 6,484; 42,839 | **4,561,993; 1,062,986; 8.85 M** | **no: 2^23, 2^21, 2^24** |
| 226 at 1/4, cap 6 | 6 | 870,653 | 63,964; 18,940 (32,768); 127,447 | 3,359,449; 1,370,354; 6.44 M | BMUL 2^21 |

1. At the certified row groups of two keep the slot in 2^22, 2^20, 2^23: the prover's padded
   sizes are those of the single circuit.
2. **The rate-1/4 node row (226 queries) does not fit 2^22 in groups of two** (113 blocks of
   2^15 rows), and in groups of six its BMUL rows pad to 2^21. The single circuit at rate 1/4
   was counted at 3.70 M AND rows and 885,000 BMUL (12.5). Open, with three ways sized here:
   groups of four (57 blocks: AND 1.87 M + 0.87 M, inside 2^22; BMUL about 12,700 a group,
   2^14, 934,000 + 139,000 = 1.07 M, 2% over 2^20: a cap layer of 5 brings it under, E); the
   residue cut of 14.5; or the single circuit for rate-1/4 slots.
3. A lower cap layer moves rows from the residue into the group at no padded cost while the
   group stays under its block: with groups a cap of 3 to 5 is better than 12.5's rule for
   every reader of the shape (17.2 M residue terms at cap 3 against 19.9 M at cap 7), and it
   halves the BMUL domain. Not adopted in this run: `CAT1_LAYER_CAPS` is a field of the
   identifier and the stored proofs are under cap 7.

### 14.4 The candidate rows (M in the `johnson` build; labelled candidate until C-1 to C-7 are recorded as met)

> **Note of 2026-11-20:** under calculator revision 9 the candidate rows are **111** queries
> at rate 1/8 and **82** at rate 1/16 (`params::JOHNSON_QUERIES_RATE_8`, `_16`); the columns
> below were measured at 107 and 80 and are the record of those builds. Section 16.1.

| | 107 queries at rate 1/8 | 80 queries at rate 1/16 |
|---|---|---|
| Leaf proof (zero knowledge, mode 0) | proven and verified (`recbench proofs`) | 342,048 bytes, proven and verified (`opening_once`, `recbench proofs`) |
| Leaf verifier slot, single circuit: AND; BMUL; ZERO | **2,106,406** (9,254 over 2^21); 566,077; 1,055,923 | **1,890,041** (inside 2^21); 483,929; 927,599 |
| Leaf slot compile footprint | 4.36 GiB | 4.16 GiB |
| Level-0 node, K = 1, proven at the row and verified (BR-1 asserted) | 364,960 bytes; whole 2,373,623 AND rows | 292,768 bytes; whole 2,157,258 AND rows |
| Level-1 slot with groups of two, replayed on that proof: residue; group; slot AND, BMUL, words | 880,810; 21,348; 54 groups: 2,638,862 (2^22), 572,182, 4.98 M | 40 groups: 2,162,536 (2^22), 453,072, 4.03 M |
| **The same in groups of six** (replayed, holds) | 18 groups of 64,036: **2,058,958 (2^21)**, 710,422 (2^20), 3.82 M (2^22) | 14 groups: **1,779,240 (2^21)**, 574,516, 3.26 M (2^22) |
| Terms a reader of the level-1 node's shape reads (group, residue, main) | 26.8 M (groups of two), 28.1 M (of six) | 26.5 M, 27.7 M |

**With groups of six the merge slot of both candidate rows fits 2^21 AND rows, 2^20 BMUL and
2^22 words** (M: recorded, compiled, replayed), half the certified row's slot in every padded
size: this is the "slot under 2^21" that 13.6 assumed for the candidates, now built for levels
above 0. The leaf slot at 107 queries is 0.44% over 2^21: section 13.6's "2^21 if trimmed under it" needs
9,300 rows off (a cap layer one lower moves about that many into BMUL, 12.5; or the leaf slot
recorded with groups once `ZkRecording` takes them). At 80 queries and rate 1/16 the leaf slot
is inside 2^21 as compiled.

### 14.5 D-6 by counts: not met

Final verification evaluates one wiring shape a level and the four leaf claims (13.7). The
rate of 13.7 (M at load 4.3 to 6.8, four threads): 133 to 182 ms for 91 M to 93 M terms, 1.45
to 1.95 ms a million terms.

| Final verifier of a level-3 root | Terms read | On four cores (E from the counts and 13.7's rate) |
|---|---|---|
| As at 13.7: four single-circuit shapes | 4 x 85 M to 93 M | 620 ms (M by parts) |
| Query groups at levels 1 to 3 (built), level 0 as today | 3 x 28 M to 34 M + 91 M | about 330 ms |
| Query groups at every level (level 0 needs `ZkRecording` to take groups: not built; its residue is not counted) | 4 x about 30 M | about 200 to 250 ms |
| The same with one merge shape and a last reduction in the clear (two evaluations) | 2 x about 30 M | **about 110 to 135 ms** |
| The same with the residue halved | 2 x about 20 M | about 80 to 95 ms |

**D-6 is not met, by counts, even with both items the plan named**: the residue (19.9 M terms)
and main (8.6 M at level 1, about 14 M at level 3, E) are what a shape costs once the queries
are grouped. What meets it: (a) the residue's cut (14.2: census first; candidates are the
stream function's permutations, the cap layer at 3, the terminal tree); (b) main's cut (its
161 sumcheck rounds in the 256-bit field are 125,000 of its rows, 3.6.2); (c) one merge
shape. Timed confirmation of any row of this table was not possible in this run (load 13 to
40 throughout).

**Batching.** A claim's cost follows the terms a pass reads (13.2): 28.2 M against 85.5 M at
level 1, so about 0.9 core-seconds a claim where 13.3 measured 2.6 (E from the count; the
untimed run printed its own figures, which are void). The acceptance of stop-note item 2
(under 0.5) is not met by this count either: the same residue.

### 14.6 One merge shape (lead decision (d)): not built; what it needs, found while reading the verifier

1. **The child's constants are part of the slot circuit.** The verifier's public segment is
   the child system's constants followed by its public words
   (`crates/verifier/src/verify.rs`, the public-input check: "the constants are already part
   of the ..."), and a recorded slot holds them as circuit constants. One slot that verifies
   both a level-0 node and a merge node needs the two systems to have the same constant table
   and the same public layout. Two ways: (i) one closed table for both systems, found by
   building the slot twice (a merge slot's constants include its child's, so the table is a
   fixed point; with groups a slot compiles in seconds); (ii) the constants as words bound to
   the key digest. (i) changes no protocol and is the smaller footprint.
2. The same sizes for both child shapes (rows by operation, words, rate, query count), so
   that one verifier circuit reads either: capacities and padding chosen together.
3. The statement identifier of the child on wires (today a constant of the slot's
   transcript), selected by a flag a child: the level-0 key (a constant) or the node's own key
   digest, which is a public input the final verifier compares with the real key.
4. Claim places with flags: `[D | key | 4 leaf claims | level-0 wiring (flag) | merge wiring
   (flag)]`, the batching coefficient of a place multiplied by its flag, the reduced claim's
   flag the OR. Soundness: a place with flag 0 asserts nothing; the entry of 3.6.2 stands with
   the number of places.
5. Acceptance: `tests/node_main.rs` with children of both kinds in one node; a root at level
   3 verified with two wiring evaluations.

### 14.7 The second referee's conditions that are this build's (`johnson-row-referee-2.md` section 7)

| Condition | State | Test or run |
|---|---|---|
| C-4: `tests/opening_once.rs` in the `johnson` build | **done**: 4 of 4 pass (BR-1, BR-2 (b), BR-3, BR-4, BR-5 on the leaf at 107 queries) | `cargo test --features cat1t,blake3,johnson --test opening_once` |
| C-4: BR-4 prints `log_terminal_dim >= 1` for the leaf shapes | **done**: 6 at rate 1/8 (107 queries, arities 3, 3, 3, 3), 4 at rate 1/16 (80 queries, arities 3, 3, 3, 3, 2); asserted | `lift_levels_are_fixed_by_the_circuit_shape` |
| C-4: the same for the node shape; BR-1 and BR-5 on one node level | **done** at 107 and at 80 queries: `log_terminal_dim` 6 and 5 (asserted), BR-1 `[(1, [0])]` on the level-0 node proof, BR-5 `[(1, [0])]` on the level-1 slot | `recbench node0 .. verifyonly`, `recbench qslot` (both assert the census; `qslot` asserts and prints the terminal dimension) |
| C-6 (a): a public-word vector one word longer or shorter is refused | **done** (an error, not a panic), both builds | `a_public_word_vector_of_another_length_is_refused` (`tests/referee_conditions.rs`) |
| C-6 (b): the first-coset evaluation in the 256-bit field, and on vectors that are no codeword | **done**: seven shapes up to dimension 2^7 at rates 1/2 to 1/16, every position; the value is the interpolating codeword's symbol, unchanged when the other cosets are altered, and not a lookup; the test asserts the field is 256 bits in a `cat1` build | `the_first_coset_of_a_vector_that_is_no_codeword_gives_the_interpolating_codeword` |
| C-6 (c): change 41 keeps one first coset a proof; BR-1 and BR-5 rerun | **done** for the build (14.1 (iii): one `recv_committed_vector`, its first coset the shared words of every group; a group given another value of a shared word is refused, `a_nested_system_holds_...`); BR-5 asserted by `qslot` at 184, 107 and 80 queries | `recbench qslot` |
| C-7: the index sampler at 32 bits | **done before this run**, cited: widths 1 to 33, among them 32 and the clamp above it | `a_sampled_index_is_the_native_one_and_fits_its_width` (`crates/recursion/src/channel.rs`) |
| C-7: an 80-query proof verified end to end; the leaf and node of the row built and verified | leaf **done** (above); a small circuit's proof at 80 queries verified natively and in circuit as a residue and groups (`recorded::a_proof_verifies_...`, `johnson` build); the node **done**: a level-0 node of one leaf proven at 80 queries and rate 1/16 (292,768 bytes), verified natively as a final proof with the refusal of a changed claim word, and verified in circuit by the level-1 slot (groups of two and of six) | `target/logs/johnson3.sh`, `johnson4.sh`; `bench/results/johnson-20261119-m.txt` |

Found while running the `johnson` build: `tests/transcript_binding.rs` asks for rows the build
does not have (it panics in `Row::new`, as it did before this run at any rate but 1/8): the
suite is not a `johnson` suite. (Note of 2026-11-20: since calculator revision 9 the node row at rate 1/4 is **235** queries, and 226 no longer meets the need; section 16.1.) The node row at rate 1/4 is built at **226** queries
(`params::CAT1_QUERIES`; the referee certifies 225 at +0.047 bits, 226 has +0.725).

The chain of the candidate rows (`johnson` build; `target/j8`, `target/j16`): leaf proofs,
the leaf slot compiled, `slotmeta`, `node0 1 <dir> <rate> 2` with `RECBENCH_KEYS=slot`,
`node0 .. verifyonly`, `qslot 1 <dir> <rate> 1 1` with and without `RECBENCH_UNIT=6`; at rate
1/16 with `RECBENCH_LEAF_RATE=4` (the leaf families were built at rate 1/8 whatever the
leaves' rate: found by the first run's refusal, now a switch). Every step passed. **For the
lead architect: C-4, C-6 (a) to (c) and C-7 are recorded as met by this build; C-1, C-2, C-3
and C-5 are not this repository's.**

### 14.8 Not reached in this run

Fan-in 8 (per-block column assembly, the subfield oracle; stop-note item 1); the rate-1/4
slots compiled and replayed (14.3 item 2 shows the grouped slot does not fit as it is); the
zero-knowledge leaf slot with groups; the merge shape (14.6); any timed measurement (load 10
to 40 for the whole run), so **N = 1,500 is not restated: 13.6 stands** (9,510 core-seconds at
the certified row with node proofs at rate 1/4, estimated above level 0; the candidates'
4,870 at fan-in 4 remain estimates, with their slot sizes now measured at 2^21 for merge
slots in groups of six and 2,106,406 / 1,890,041 AND rows for the leaf slots); wallet memory
steps d to f. Suites not rerun after change 41: the vendored `binius-iop`, `-iop-prover`,
`-recursion`, `-prover`, `-verifier` suites and this repository's full suites in either build
(run: `query_groups`, `stamp`, `referee_conditions`, `opening_once`; `transcript_binding`
fails in the `johnson` build for the reason in 14.7).

## 15. Fourteenth agent (2026-11-19): the residue's census and cut; the cap layer; groups for the leaf slot; the fit table at the expected query counts

Marks as before: **M** measured, **C** counted by building the circuit, **E** estimate. Every
run of this section but the two of 15.6 was made at a 1-minute load of 9 to 17 (light runs
under the 5.8 GB guard or through the UNTIMED heavy slot): **only 15.6's timings are results.** Raw results:
`bench/results/census-before-20261119-n.txt`, `census-after-20261119-n.txt`,
`qcount-20261119-n.txt`, `q5-chain-20261119-n.txt` (script `bench/q5-chain-20261119-n.sh`),
`tests-20261119-n.txt`, `tests-20261119-n2.txt`. Build: `cat1t,blake3`.

### 15.1 Census of the level-1 residue (C; `ZKREC_CENSUS=1`, VENDOR.md change 42)

The constraints of the surviving gates by the gate's path (184 queries, rate 1/8, cap 7; the
total equals the compiled circuit's 923,273 AND rows):

| Component (path) | AND rows | Share | What it is |
|---|---|---|---|
| Bit transpositions (`square_transpose`) | 319,054 | 34.6% | the ring-switching indicator evaluated in the tensor algebra, twice a verification (trace claim, public-input claim): two transpositions of a 256 x 256 bit matrix a coordinate, 3,072 AND rows each |
| Transcript, SHA-256 (`compress`) | 292,656 | 31.7% | the running hash of the spBCS transcript: about 800 compressions (every prover message, the 632 public words, 152 write-backs, 152 finalisations) |
| Cap layers (`layer.verify_layer`) | 105,544 | 11.4% | six trees of 127 compressions |
| Transcript, Keccak-f (`keccak_f`) | 91,275 | 9.9% | 152 stream permutations |
| Terminal codeword (`vector.verify_vector`) | 91,400 | 9.9% | 1,024 elements hashed to their root |
| Everything else (root path, `spbcs_message`) | 23,344 | 2.5% | selects of subset sums, index masks |

Field arithmetic is BMUL rows (138,970), of which the same indicator is about 100,000 (512
products a coordinate). Operand terms, which a reader of the wiring shape reads: 16 an AND row,
19 a BMUL row, 14 a ZERO row.

### 15.2 The ring-switching indicator in its Frobenius form (VENDOR.md change 42; built, tested)

**Statement and proof** are in the code (`eval_rs_eq_frobenius`,
`vendor/binius64/crates/verifier/src/ring_switch.rs`): with `d` the degree of the field `K`
over `GF(2)`, `e` the eq tensor of the row-batching challenges and `D_j` the trace-dual basis,

```
A(z, y) = sum over i < d of  lambda_i * eq_{<m}(z^(2^i), y) * prod_s (1 + z_s^(2^i)),   lambda_i = sum_j e_j D_j^(2^i)
```

because `a (x) b -> a^(2^i) b` are the `d` ring homomorphisms `K (x) K -> K` and the
row-batching functional is `GF(2)`-linear, hence a linearised polynomial. For the polynomial
basis of GHASH and its quadratic extension `lambda_i` has a closed form (seven products and
about fourteen products by constants). In circuit: no transposition; a coordinate costs 255
squarings (3 BMUL rows each) and 256 products; the squarings are shared by the two calls of a
verification. **The value is the same field element**, so no round, message or error term
moves: the native tests compare the two forms in the 128-bit and the 256-bit field on nine
shapes each (prefix lengths that are no power of two, surplus coordinates) and check the dual
basis against the trace; the recorded slot holds on the stored node proof (15.4). A field
element (every native prover and verifier) takes the pin's path unchanged.
**Provenance: Original (the Ycash developers, 2026), as far as checked** (sources consulted:
the five papers of the reference directory, none of which evaluates the indicator this way;
Diamond and Posen, ePrint 2024/504, Construction 3.1, is the indicator's source as the pin
cites it and was not read; the two finite-field facts are textbook and cited from memory in
the code).

| Level-1 residue, 184 queries at rate 1/8 (C) | AND | BMUL | Operand terms |
|---|---|---|---|
| Section 14 (cap 7) | 923,273 | 138,970 | 19,870,211 |
| Frobenius form (cap 7) | 607,291 | 159,150 | 16,682,256 |
| Frobenius form and cap 5 (15.3) | **527,611** | 163,246 | **14,560,938** |

**The residue is cut to 57.1% of section 14's in AND rows and 73% in terms; the target of a
half is not met.** What is left at cap 5: transcript 384,000 (73%), terminal codeword 91,400,
cap layers 26,000, the rest 26,000. Nothing more comes off without a decision (15.7 item 1):
the transcript's bytes and its two hash functions are fixed by the spBCS specification.

**Open (C): the wrapper's public values.** In a leaf slot 229,966 AND rows of transpositions
remain: the circuit derives the wrapper's public wires by replaying the wrapper circuit's own
operations (`SymbolicInstanceGenerator`), and that circuit computes the indicator in the
tensor algebra. Moving the wrapper to the Frobenius form changes the wrapper's constraint
system, hence the leaf proof and the wallet prover: not done here (the wallet circuit is not
this agent's).

### 15.3 The cap layer: depth 5 at every rate (lead decision 1; applied, `params::CAT1_LAYER_CAPS`)

| 184 queries, rate 1/8, groups of two (C) | Cap 7 | Cap 5 | Cap 4 | Cap 3 |
|---|---|---|---|---|
| Level-1 slot: residue AND | 607,291 | 527,611 | 514,331 | 507,691 |
| Level-1 slot: group AND (block 2^15) | 21,008 | 24,328 | 25,988 | 27,648 |
| Level-1 slot: terms read (group and residue) | 17.33 M | 15.26 M | 14.95 M | 14.81 M |
| Leaf slot: residue AND | 769,182 | 673,566 | 657,630 | 649,662 |
| Leaf slot: group AND (block 2^15) | 25,516 | 29,500 | 31,492 | **33,484: block 2^16, slot 2^23** |
| Node proof bytes against cap 7 (C from the layout: 32 bytes a query a tree a level, less the layer) | 0 | +52,000 (M: 581,888 to 620,512 at level 0) | +84,500 | +118,000 |

Depth 5 takes four fifths of the gain, keeps both groups inside a 2^15 block with 10% and 26%
to spare, and costs half the proof bytes of depth 3. Old identifiers: caps `[5, 6, 7, 7]` by
rate (12.5); new: `[5, 5, 5, 5]`. The proofs of `target/c1` (cap 7) are under the old
identifiers; the chain of this section is `target/q5`. Counted side effect: the leaf group's
ZERO rows (16,807) pass 2^14, so the leaf slot's ZERO domain is 2^22 where cap 7 had 2^21.

### 15.4 Groups for the zero-knowledge leaf slot, and the chain on grouped slots (VENDOR.md change 43; M: recorded, compiled, replayed, proven)

`ZkRecording::record_with(.., Some(unit))` and `ZkSlot::fill_groups`; `recbench qleaf`.
`RECBENCH_GROUPED=1` makes `node0`, `qslot` and the chain helpers lay a node out with the
slot's private words first (`stamp::Layout::with_shared(.., true)`, `key_digest_of(.., true)`).

| `target/q5`, 184 queries, rate 1/8, cap 5 | Result |
|---|---|
| Leaf slot with groups of two | residue 673,566 AND, group 29,500; slot 3,684,954 AND (2^22), 846,803 BMUL (2^20), 7.12 M words (2^23); holds on two stored leaf proofs; a changed statement word, proof byte and opening byte refused; 4.38 GB footprint (the single circuit compiled in 8.2 GB) |
| Level-0 node, K = 1, over that slot | proven at rate 1/8 (620,512 bytes), verified natively as a final proof, a changed claim word refused; BR-1 `[(1, [0])]` |
| Level-0 node shape as a reader reads it | **20,790,783 terms** = group 852,610 + residue 14,647,207 + main 5,898,792 (the single-circuit shape: 96,851,313) |
| Level-1 slot with groups of two, replayed on that node proof | residue 527,611, group 24,328; holds; three refusals; BR-5 `[(1, [0])]` |
| Level-1 node shape | **23,112,172 terms** = 716,173 + 14,560,938 + 8,565,381 (section 14: 28,200,211; single circuit 85.5 M) |

Not built: levels 2 and 3 on grouped slots (`qslot` records and replays a level but does not
write the slot's files for the level above; `lslot`/`lnode` read single-circuit slots).

### 15.5 The fit table (C at cap 5; old counts and the counts expected from the calculator's revision 9)

> **Note of 2026-11-20:** revision 9 has landed and confirms the expected counts: 192, 111,
> 82, and **235** at rate 1/4 (0.52 bits of margin; the rule below gives 235). The constants
> are changed (section 16.1); the sentence "The constants are not changed" below is the state
> of this section's run.

The query count is one constant a row (`params::CAT1_QUERIES`, `JOHNSON_QUERIES_RATE_8`,
`JOHNSON_QUERIES_RATE_16`); every command takes `RECBENCH_QUERIES=<n>,<cap>` and
`RECBENCH_UNIT`. **The constants are not changed**: they wait for
`yugen-proofs/docs/decision-qrom-counting.md`.

| Slot | Queries | Unit; groups | Slot AND rows | Padded AND; BMUL; words | Fits |
|---|---|---|---|---|---|
| Merge, certified, rate 1/8 | 184 / **192** | 2; 92 / 96 | 3,533,827 / 3,664,903 | 2^22 (87%); 2^20 (90%); 2^23 | yes, 2^22 |
| Leaf, certified, rate 1/8 | 184 / **192** | 2; 92 / 96 | 3,684,954 / 3,816,030 | 2^22 (91%); 2^20; 2^23 | yes, 2^22 |
| Merge, node rate 1/4 | 226 / **235** / **236** | 5; 46 / 47 / 48 | 3,536,011 / 3,602,135 / 3,667,671 | 2^22 (86% / 87%); 2^20 (89% / 90%); 2^23 | yes, 2^22. **Groups of four do not fit** (4,244,091 AND, 1,086,988 BMUL at 226); groups of five do |
| Merge, candidate, rate 1/8 | 107 / **111** | 5; 22 / 23 | 1,919,959 / **1,985,497** | 2^21 (91.6% / **94.7%: 5.3% to spare**); 2^19 / 2^20 (530,688); 2^22 | yes, 2^21 |
| Merge, candidate, rate 1/16 | 80 / **82** | 4; 20 / 21 | 82: 1,830,327 | 2^21 (87%); 2^19; 2^22 | yes, 2^21 (groups of five or six do not: 2.25 M to 2.63 M) |
| **Leaf, candidate, rate 1/8** | 107 / **111** | 2 or 4 | 2,392,874 / 2,455,480 | 2^22 | **no: not 2^21 at either count** |
| Leaf, candidate, rate 1/16 | 80 / 82 | | not counted in this run | | open |

Node rate 1/4: both 235 and 236 fit with 13% to spare; the circuit does not decide between
them. Build 235 if revision 9 gives it at least the 0.3 bits of margin that made 226 the
choice over 225 (13.9), otherwise 236: one more group, 65,536 rows.

**The candidate leaf slot does not fit 2^21, grouped or not, by count**: 111 queries cost
14,900 AND rows each (two salted round oracles) and the residue is 626,332, so its real rows
are 2.28 M. It fits when the residue is under about 262,000 with groups of four (28 blocks of
2^16): that needs the wrapper's public values in the Frobenius form (15.2: 626,000 to
396,000) and the transcript decision (15.7 item 1: to about 216,000). As a single circuit it
was 2,106,406 at 107 before this run; its count after change 42 was not taken (the compile is
over 6 GB and the heavy slot was held by another team).

### 15.6 D-6: measured on the two shapes built, not met

**Timed (M; plain heavy slot, 1-minute load 6.1 to 6.8, four threads, best of five;
`bench/d6-timed-20261119-n.sh`, `bench/results/d6-timed-20261119-n.txt`):**

| Shape as a reader reads it (`target/q5`) | Terms | Evaluation | Rate |
|---|---|---|---|
| Level-0 node (group, leaf residue, main) | 20,790,783 | **53.3 ms** (53 to 68) | 2.6 ms a million terms |
| Level-1 node (group, residue, main) | 23,112,172 | **102.8 ms** (103 to 107) | 4.4 ms a million terms |
| Batching on the level-1 shape | | 1.78 core-seconds for one claim, 1.47 a claim for four (13.3: 2.6) | |

**Finding: the nested shape is read at 2.6 to 4.4 ms a million terms, not at the 1.45 to
1.95 of a plain shape (13.7), and the two shapes differ by 1.7 a term.** Section 14.5's
estimates, and this section's first draft, applied the plain rate: they were too low by a
factor of two. The cause was not separated in this run (candidates: the copies' block tables
of a group with 92 copies; main's 8.6 M terms as a part of one copy; the evaluator's
per-part passes).

| Final verifier of a level-3 root | Four cores |
|---|---|
| Section 13.7, single circuits | 620 ms (M by parts) |
| Four grouped shapes: level 0 as measured, levels 1 to 3 at the level-1 figure or above (E from M), four leaf claims 20 ms | **about 390 to 420 ms** |
| One merge shape: the level-0 shape, one merge shape, the leaf claims (E from M) | **about 180 ms** |
| The same with the transcript decision of 15.7 item 1 (E: terms about 9 M and 11 M at the measured rates) | about 90 to 100 ms |
| The same with the evaluator at the plain shape's rate (E) | about 50 to 60 ms |

**D-6 (100 ms) is not met and is not within reach of counts alone.** The floor of the design
as built is about 180 ms with one merge shape. Under 100 ms needs both of: the transcript's
rows cut (15.7 item 1; a residue is 73% transcript and a main circuit nearly all of it) and
the nested evaluator brought to the plain rate; either alone leaves it at 90 to 120 ms (E).
The level-3 final verification as a whole was not timed (levels 2 and 3 are not built on
grouped slots), and `bench/qg-20261119-m.sh q1 q1p` was not run as such: the two commands
above replace its `q1`; the slot proven alone (`q1p`) was not timed.

### 15.7 Decisions needed

> **Note of 2026-11-20:** items 1 and 2 are decided or under way and item 1's BLAKE3 estimate
> is withdrawn: section 16.10 and 16.8.

1. **The transcript's hash functions** (the residue's floor, D-6, the candidate leaf slot).
   (a) keep SHA-256 and SHAKE256: residue 527,611, D-6 at about 180 ms with one merge shape,
   the 111-query leaf slot in 2^22; (b) BLAKE3 as the running hash (168 AND rows a
   compression against 364): residue about 370,000; (c) BLAKE3 for the running hash and the
   stream: residue about 305,000, main about 40% of today's, D-6 about 90 to 100 ms, and 50
   to 60 with the evaluator's rate repaired (E). (b)
   and (c) change the spBCS instantiation (`qrom-compilation.md` section 2) and need the
   maths team's reading of the theorem for another hash. **Recommended: (c), put to the maths
   team.**
2. **Batching sumchecks of a node in parallel rounds** (one verifier message a round for all
   claim groups, in place of one a round a group): main's transcript falls about fivefold at
   level 0. A change of our own batching step (`src/batch.rs`); the error is the union over
   the groups, a round. Recommended; needs the calculator's `batching_rounds` row restated.
3. **Rate-1/4 node slots: groups of five** in place of the four the lead named (15.5).
   Recommended.
4. **The wrapper in the Frobenius form** (15.2): changes the leaf proof and the wallet
   prover's wrapper. Recommended with the wallet circuit's move to specification 0.4.1.

### 15.8 Decision record (lead decisions 1 to 3 of 2026-11-19)

**1. Cap layer: depth 5, with groups.** Options: 7 (as built), 5, 4, 3. Trade-off: a lower
cap moves rows from the residue to the group and adds 32 bytes a query a tree a level to a
proof. Reason: 15.3's counts (four fifths of the gain; depth 3 breaks the leaf group's block;
depth 4 leaves it 4%). Reverses it: a group that outgrows its 2^15 block at depth 5 (the
leaf group has 3,268 rows to spare: fold-tree salts of route S, if they add more a query pair,
move the leaf rate to depth 6), or proof bytes of the root becoming the binding cost.

**2. Merge shape: one closed constant table shared by both child systems; constants bound
to the key digest rejected for now.** Options: (i) one table for the level-0 system and the
merge system, no protocol change; (ii) the child's constants as words bound to the key
digest. Trade-off: (i) costs a fixed-point construction at build time, (ii) a statement
change and rows to hash the table. **Not built in this run.** Found while preparing it: a
recorded verifier does not hold the child's constants as its own constants but as folded
combinations (the public segment is packed and folded with the sumcheck point, so the slot's
constants are sums of pairs of the child's), and the Frobenius form adds its tables (7,169
constants in a residue against 4,314). So the table closes only if the public segment's
constant part is evaluated as products of a constant word by a wire (then the slot's
constants are the child's words and its own base set, which depends on the child's table
only through its length), with `stamp::Layout` given an explicit ordered table. Then: build
the merge slot for the level-0 table, take the union, rebuild until the table is unchanged.
Reverses the rejection of (ii): the fixed point failing to close in a few rounds, or a table
so long that its packed evaluation outweighs hashing it.

**3. Rate-1/4 node slots.** Options: groups of four at cap 5, another group size, the single
circuit. By count groups of four do not fit 2^22 (15.5); groups of five do, with 13% to
spare, and are what this record proposes (15.7 item 3). The single circuit fits 2^22 as well
but is read whole by every reader of the shape (about 80 M terms). Reverses it: a query count
above 250 at rate 1/4 (51 blocks of 2^16 and the residue pass 2^22).

### 15.9 N = 1,500 (one term measured; the rest stands from 13.6)

No node proof of this run is timed, so **13.6's proving terms stand** (certified row, node
proofs at rate 1/4: level 0 5,910 M, levels above 1,860 E). Batching is measured on the
grouped shape (15.6): 1.47 core-seconds a claim at four claims in place of 2.6, so 669 claims
cost 980 in place of 1,740: **about 8,750 core-seconds, 9.1 hosts of 16 cores (M for level 0
and batching, E above level 0)**; the slots' padded sizes at the certified row are unchanged
(2^22, 2^20, 2^23), and 192 queries keep them (15.5). Candidate rows at fan-in 4 (E): the
merge slots are 2^21 (C) but the candidate leaf slot is 2^22 at 107 and at 111 queries
(15.5), so 1,500 leaf slots cost about the certified row's 3.94 each and not 2.0: **about
7,500 (E) in place of 13.6's 4,870**, until the leaf slot fits 2^21. Fan-in 8 and capacity 8
within 12 GiB: not started.

### 15.10 Tests of this run

| Suite | Result |
|---|---|
| After change 41 (`tests-20261119-n.txt`): this repository, `cat1t,blake3`, library and integration tests up to `wallet_witness_gen` | 22 binaries pass after one fix: `cat1_rows_are_minimal_for_their_target` asserted minimality for the rate-1/4 row, which carries one query above the smallest count by decision |
| After change 41: vendored `prove_verify` in the 256-bit field; `zk_recursion_leaf`; `zk_statistics` (untimed heavy slot) | pass (19; 1; 1) |
| After change 41: vendored suites, pin's field; this repository's default build | pass |
| `zk_pad_rank` in `cat1t,blake3` | **not run** (12.67 GiB, 11.5) |
| After changes 42, 43 and the cap at 5 (`tests-20261119-n2.txt`) | every suite of the list passes: the table in the stop note (section 7.6) |
| `tests/transcript_binding.rs` in the `johnson` build (lead decision 5) | the cases run at rates 1/8 and 1/16 there under `cfg(feature = "johnson")`; unchanged in the other builds (3 of 3 pass in `cat1t,blake3`). **Not run in the `johnson` build in this run** |

## 16. Fifteenth agent (2026-11-20): the rows of calculator revision 9; the grouped chain to level 3; D-6 measured; the constant table measured; counts for the candidate leaf slots

Marks as before: **M** measured, **C** counted by building the circuit, **E** estimate. Only
16.4's timings are results (plain heavy slot, 1-minute load 7.0 to 7.5); every other run was
made at a load of 9 to 18 through the UNTIMED heavy slot or under the 5.8 GB guard. Build:
`cat1t,blake3`. Raw results: `bench/results/q6-chain-20261120-o.txt`,
`q4-chain-20261120-o.txt`, `d6-final-20261120-o.txt`, `ecount-20261120-o.txt`,
`tests-20261119-o.txt`, `tests-20261120-o2.txt`; scripts `bench/q6-chain-20261120-o.sh`,
`d6-final-20261120-o.sh`, `e-count-20261120-o.sh`, `vt-20261119-o.sh`.

### 16.1 The rows (calculator revision 9, counting convention "every t")

Lead decision of 2026-11-19 (`yugen-proofs/docs/decision-qrom-counting.md`): the need of a
round is `129 + log2(20,000) + log2(1 + k_q)` at the row's own `k_q` (Sharp and Grubbs,
"Faster and Smaller Anonymous Credentials from Standardized Signatures", ePrint 2026/2615,
Theorem 6.6 (2) with Definitions H.3 and H.4, as that record reads them; **Published**,
applied through the calculator; this repository did not read the paper for it).

| Row (`params.rs`) | Queries | `k_q` | Need (bits; `round_centibits`) | Query round | Margin |
|---|---|---|---|---|---|
| Unique decoding, 1/2 | 385 (was 368) | 74,010 | 159.463 (15,947) | 159.789 | +0.33 |
| Unique decoding, 1/4 (node) | **235** (was 226) | 47,520 | 158.824 (15,883) | 159.347 | +0.52 |
| Unique decoding, 1/8 (certified) | **192** (was 184) | 40,416 | 158.590 (15,860) | 159.374 | +0.78 |
| Unique decoding, 1/16 | 174 (was 168) | 37,896 | 158.498 (15,850) | 158.781 | +0.28 |
| Candidate, `m = 10`, 1/8 | **111** (was 107) | 24,378 | 157.861 (15,787) | 158.687 | +0.83 |
| Candidate, `m = 10`, 1/16 | **82** (was 80) | 19,128 | 157.511 (15,752) | 158.228 | +0.72 |

`round_centibits` is a figure a row now (it was 15,252 for all); `CAT1_KQ` and `JOHNSON_KQ`
record the `k_q` the need was computed from, and the unit tests recompute the need from them.
`soundness/rev9_rows.py` runs the calculator's own functions (`category.b_fixed_point`,
`dkt26.row`) and compares count, `k_q` and need with the constants: **every row is the
calculator's row** (run 2026-11-20, output "SAME AS THE CALCULATOR'S REVISION 9").
`Row::list_size` is labelled conservative (finding R8-14: `(m + 1/2) / sqrt(rho)` gives 29.70
and 42; the calculator's rows print 19 and 31 from DKT26 (38)). Every statement identifier
made under the earlier rows is another identifier: `target/c1`, `q5`, `j8`, `j16` no longer
verify; the chains of this section are `target/q6` (rate 1/8) and `target/q4` (nodes at 1/4).

### 16.2 The `johnson` build's suites (task A)

| Suite, `cat1t,blake3,johnson` (rows of 111 and 82 queries) | Result |
|---|---|
| Library and integration tests (`vt-20261119-o.sh own-j`) | **16 binaries pass (58 tests); 9 binaries fail, every failure the same panic**: `Row::new` refuses rates 1/2 and 1/4 in this build (`params.rs`, "the candidate Johnson rows exist at rates 1/8 and 1/16") and the test asks for one: `batch` (1 of 2), `spbcs_vectors`, `stamp` (2 of 6), `wallet_key`, `wallet_mode1_mutation` (1 of 4), `wallet_mutation`, `wallet_prove`, `zk_pad_rank` (the rate-1/2 case; the rate-1/8 case passes), `zk_statistics`. None is a wrong result; they are not `johnson` tests until they take the build's rates as `transcript_binding` does |
| `transcript_binding` (after its `cfg` change) | **3 of 3** at rates 1/8 and 1/16 |
| `query_groups` (111 queries in groups of two and six; 82 at rate 1/16) | 3 of 3 |
| `zk_recursion_leaf` (untimed heavy slot, 4.0 GB) | 2 of 2 |
| `zk_statistics` | fails with the same panic (it proves at a rate the build has no row for) |

**`zk_pad_rank`** needed 12.67 GiB because it held all `q` codewords of a round at once, for
the relabelled and the unrelabelled pad, in two tests in parallel. It now encodes one pad
coordinate at a time and keeps the opened positions only: the same codewords, the same
position sets, the same assertions (nothing reduced). `cat1t,blake3`: **2 of 2, 0.38 GB**
(385 queries at rate 1/2, 192 at 1/8; rank `q` at `0..q` and at six random sets, the
unrelabelled rank 0 or 1). It runs in the light suite from now on.

### 16.3 The chain on grouped slots to level 3 (M: recorded, compiled, replayed, proven, verified; `target/q6`)

Built: `groups::Parts` (the residue's and the group's systems and the layout's words, kept
beside a slot as `<slot>.res.cs`, `.grp.cs`, `.lay`); `recbench qslot` writes the slot of its
level and its witness; `lnode`, `lverify` and the new `lfinal` read every level's wiring as
the nested shape (`outer.pieces(main, parts.pieces())`). 192 queries, rate 1/8, cap 5, groups
of two, capacity 1 a level.

| Level | Slot AND; BMUL; words | Whole AND | Proof bytes (M) | Shape a reader reads (terms) | Result |
|---|---|---|---|---|---|
| Leaf proof (zero-knowledge, 192 queries) | | | **726,016 and 726,176** | | two stored proofs |
| 0 | leaf slot 3,816,030 (2^22); 879,571; 7.38 M | 4,083,247 (2^22) | **645,504** | 20,790,963 | proven; final verification passes; refusals |
| 1 | 3,664,903; 945,928; 7.35 M | 4,057,910 (2^22) | **646,912** | 23,090,848 | slot holds on the level-0 proof, three refusals; node proven; verified as a final proof |
| 2 | 3,680,118; 959,244; 7.40 M | 4,193,564 (**740 rows under 2^22**) | **644,416** | 26,207,837 | the same |
| 3 | 3,693,598; 955,148; 7.40 M | **4,327,847: over 2^22, the AND domain is 2^23** | **647,104** | 28,912,505 | **the level-3 root is proven and verified** (`lverify 3`: accepted, two refusals; `lfinal 3`: three refusals) |

Node proof at rate 1/4 (235 queries), level 0: **774,144 bytes** (`target/q4`). Sizes vary by a
few hundred bytes with the query positions (de-duplicated openings). Candidate-row proofs
(111 and 82 queries) were not made in this run.

**Finding: with groups of two the chain does not stay in 2^22.** A level adds a wiring group
to main (393,007, 513,446, 634,249 AND rows at levels 1 to 3) and public words to the slot's
transcript. Counted at 192 queries (C): groups of three do not fit (the group passes 2^15:
slot 4,694,199); **groups of four: slot 3,656,459; groups of five: slot 3,080,123 AND,
796,751 BMUL, 6.17 M words**. With groups of five the level-3 whole is about 3.72 M (E from
C) and one merge shape has 470,000 rows to spare. Decision asked in 16.11.

### 16.4 D-6 measured; the nested evaluator's rate (task D)

**Cause of the rate (2.6 to 4.4 ms a million terms).** `phased::Shape::evaluate` read the
parts one after the other, and for every part built the eq tensors of its word and row
coordinates and went to the thread pool for its rows. A plain shape has two parts; a nested
shape has main's terms as one part for every pair of word block and row block of the level
below, each a table of a few thousand terms: the tensors and the pool's hand-over cost more
than the terms, and small parts ran on one thread (counted: the shapes of levels 0 to 3 have
374, 399, 427 and 412 parts of 9 to 13 table widths). **Cut:** the tensors are made once for
each table width (`wiring::split_tensors`, `TermTable::eval_split`) and the parts are read in
parallel. The value is the same (the unit and integration tests that compare the nested shape
with the whole system's wiring pass). Provenance: an implementation change of ours.

**Timed (M; plain heavy slot, load 7.05 to 7.54, four threads, best of five;
`bench/d6-final-20261120-o.sh`):** `recbench lfinal` builds every table first, then verifies
the proof with its own wiring claim from the level's nested shape and checks every carried
claim.

| Final verifier | Total | Reduction | Own wiring | Opening | Four leaf claims | Wiring claims below |
|---|---|---|---|---|---|---|
| Level-0 root (one shape, 20.8 M terms) | **72.4 ms** (72.4 to 76.6) | 0.8 | 41.3 | 2.4 | 27.8 | |
| **Level-3 root (four shapes, 99.0 M terms)** | **176.4 ms** (176.4 to 201.5) | 1.5 | 49.1 (28.9 M terms: 1.70 ms a million) | 2.3 | 19.9 | 103.6 (three shapes, 70.1 M terms: 1.48 ms a million) |

A second run of the level-3 row after the suites (same script, same proof): **155.6 ms**
(155.6 to 179.2) = 1.7 + 39.0 + 2.6 + 17.1 + 95.2. The two runs are the measurement: 156 to
176 ms.

**D-6 (a level-3 root in 100 ms): not met, measured: 156 to 176 ms** (15.6's estimate for the same
four shapes was 390 to 420 ms; the difference is the evaluator). The nested shapes are now
read at the plain rate (1.45 to 1.95, 13.7). With one merge shape the verifier reads two
shapes: **about 105 to 115 ms (E from M:** 1.5 + 2.3 + 20 leaf + the level-0 shape 31 to 41 +
one merge shape 49). Two further terms are in reach without a protocol change (E): the four
leaf claims are still evaluated by the chunked `Family::evaluate` (3.8 M terms in 20 ms; at
the phased rate about 6 ms), and merge slots in groups of five (16.3) read fewer rows.
D-6 is a performance target to be restated from measurement (lead, 2026-11-20).

### 16.5 The shared constant table: measured; one merge shape: not built (task B)

**Measured (C; `QCONST`, `recbench qslot` at 192 queries):** the constants of a slot against
those of the system it verifies.

| Slot of level | Slot constants | Verified system's constants, all held by the slot | The slot's others |
|---|---|---|---|
| 1 | 7,175 | 3,914 | 3,261 (its own base set: hash constants, masks, field tables) |
| 2 | 7,690 | 7,475 | 215 |
| 3 | 8,184 | 7,966 | 218, none of them among level 2's 215 |

The 215 and 218 are small structured words (`0xed10, 0xf010, ..` in steps of `0x300`;
`0x2eb00, 0x2eb10, ..`): lengths and offsets of the recorded transcript, which move with the
number of public words of the child (908, 1,184, 1,460). **Finding: the table closes.** A
slot holds the verified system's constants as they are, plus a base set that depends on the
verified system's sizes and public length and not on its constant values. **15.8 item 2's
concern is not confirmed**: no pairwise sum of the child's constants appears. The public
segment's fold written as products of a constant by a wire (tried as a vendored change:
`(1 + r) a + r b` for the first fold, a cell of constants packed as a constant element) left
the three counts and the three sets unchanged (the same digests) and cost 190 to 960 BMUL
rows a slot: **reverted, not adopted; no vendored file is changed in this run.** With one
public layout for both child kinds the lengths are the same at every level, so the table is
`constants(level-0 main) ∪ constants(leaf slot) ∪ constants(merge main) ∪ base` and is
reached in one build of the merge slot.

**One merge shape: not built.** What it needs, from the code read in this run (design;
Original (the Ycash developers, 2026), relating to 14.6):

1. **Equal sizes, exactly.** The verifier reads the row count of each operation separately
   (`reduction::log_rows`, `padding_scales_of`), the hidden word count
   (`n_witness_elems`), the public length and the constants. The level-0 whole has ZERO rows
   in 2^22 (3,422,169) and a merge whole in 2^21 (1.88 M to 1.95 M): `stamp::Layout` needs
   a padding rule (rows of each operation and private words padded with empty rows to stated
   counts) and an explicit ordered constant table in place of "main's, then the slot's".
2. **One public layout:** `[D | key | f0 | fM | four leaf claims | level-0 wiring claim |
   merge wiring claim]`; the level-0 node states the last two places with flags 0.
3. **The child's identifier on wires:** the transcript opens with constant bytes
   (`SpbcsGadget::with_statement`, `absorb_const`); the absorber also takes wires
   (`absorb_le64`), so a statement of constant parts and wire parts is a small vendored
   addition: circuit names of equal length for the two kinds (20 bytes puts the digest on a
   64-bit boundary), the name and digest words selected by a flag `f` a slot; the merge key
   is a public word the final verifier compares with the real key, and main asserts a
   merge child's key and its own are the same word.
4. **Flags in the batching:** a claim of a place with flag `f` enters `batch::reduce` as
   weights `[f]` and value `f v` (the reduction takes general weights already); a slot's own
   wiring claim is put in both wiring groups, with `1 - f` and `f`; the exported flags are the
   ORs. A place with flag 0 asserts nothing.
5. **Groups of five** for the merge slot (16.3), or the AND domain is 2^23 from level 3.
6. Acceptance as 14.6 item 5.

### 16.6 Rate 1/4 in groups of five (task C; M: compiled, replayed)

`target/q4`: the level-0 node proven at rate 1/4 (235 queries, 774,144 bytes), verified as a
final proof; the level-1 slot in **47 groups of five: 3,610,356 AND (2^22, 86%), 934,823 BMUL
(2^20, 89%), 7.25 M words (2^23)**; group block 2^17 words and 2^16 AND rows; **it holds on
the stored node proof; a changed carried claim, proof byte and opening byte are refused.**
(In that run the leaf slot was also made with groups of five, 39 groups: it holds on both
stored leaf proofs.)

### 16.7 The fit table at the revision 9 counts (C at cap 5 unless stated)

| Slot | Queries | Groups | Slot AND | Padded AND; BMUL; words | Fits |
|---|---|---|---|---|---|
| Merge, certified, 1/8 | 192 | 96 of two | 3,664,903 | 2^22; 2^20; 2^23 | yes (M, replayed); the whole passes 2^22 at level 3 (16.3) |
| Merge, certified, 1/8 | 192 | 39 of five | 3,080,123 | 2^22 (73%); 2^20 (76%); 2^23 | yes (C) |
| Leaf, certified, 1/8 | 192 | 96 of two | 3,816,030 | 2^22 (91%); 2^20 (84%); 2^23 | yes (M, replayed) |
| Merge, node rate 1/4 | 235 | 47 of five | 3,610,356 | 2^22 (86%); 2^20; 2^23 | yes (M, replayed) |
| Merge, candidate, 1/8 | 111 | 23 of five | 1,985,497 (15.5) | 2^21 (94.7%); 2^20; 2^22 | yes (C, 15.5; not recounted) |
| Merge, candidate, 1/16 | 82 | 21 of four | 1,830,327 (15.5) | 2^21 (87%); 2^19; 2^22 | yes (C, 15.5; not recounted) |
| **Leaf, candidate, 1/8** | 111 | 56 of two / 28 of four / 23 of five | 2,458,412 / 2,455,480 / 3,586,200 | 2^22 | **no** |
| **Leaf, candidate, 1/8, single circuit** | 111 | none | cap 5: 2,283,920; cap 6: 2,205,080; **cap 7: 2,158,112** (BMUL 582,771) | 2^22 | **no: 60,960 rows (2.9%) over 2^21 at the best cap** |
| Leaf, candidate, 1/16 | 82 | 41 of two / 21 of four | 3,264,534 / 3,298,414 | 2^22 | no (the group of two is 33,884 AND rows, over a 2^15 block) |
| **Leaf, candidate, 1/16, single circuit** | 82 | none | **1,998,290** (BMUL 282,027) | **2^21 (95.3%)**; 2^19 | **yes (C)** |

**What brings the candidate leaf slot at rate 1/8 inside 2^21 (task E).**
*Without the wrapper in the Frobenius form:* nothing this build can change. The single
circuit at its best cap is 60,960 rows over; the remaining terms are the transcript (decided:
SHA-256 and SHAKE256 stay) and the 111 queries at about 14,000 rows each. The candidate leaf
slot that fits without it is the **rate-1/16** one, as a single circuit.
*With it* (15.2: 229,966 AND rows of transpositions leave the leaf residue; E from C): the
single circuit is about **2,054,000 at cap 5 (97.9% of 2^21) or 1,928,000 at cap 7 (91.9%)**
and fits; with groups it does not (28 blocks of 2^16 and a residue of 396,000 are 2.23 M).
A single-circuit leaf slot is read whole by every reader of the level-0 shape (60.5 M terms
against 20.8 M: about 90 ms more in a final verifier, E from 16.4's rate).

### 16.8 Parallel-round batching: the protocol text for PB-O1; nothing built

No code exists. `decision-b-parallel-batching.md` section 3 fixes U-1 to U-4; read against
`batch::reduce` and `node::batch_all` as built, this is what the code would do:

- **Before round 0 (C-2).** `batch_all` absorbs every claim element of every slot, slot by
  slot, in public-word order (so group by group inside a slot, not group by group across
  slots), before any draw. Unchanged. **Confirmed.**
- **U-2, `alpha`.** One `alpha`, the first draw. Group `g` weights its claim `i` (in slot
  order, `i = 0 .. K_g - 1`) by `alpha^i`, so the first claim of every group has coefficient
  1; each group's running claim starts at its own `sum_i alpha^i v_i`. **Confirmed.**
- **U-1, alignment.** A round of a group binds its variables in index order (`segment | low
  | word | row`; `point[j]` is the challenge of round `j + 1`). End alignment: group `g`
  starts at global round `n_max - n_g + 1`, and its reduced point is the last `n_g` shared
  challenges in order. **Confirmed as the alignment to build**; it is a function of the
  group list `kind.groups()` only (C-4). With the shapes built here `n_g` is 57, 29, 28, 36
  for the leaf groups and 68 or 69 for a wiring group, so `n_max + 2` is 70 or 71 messages.
- **U-3, absorption.** In a global round, for each active group in the order of
  `kind.groups()` (the leaf circuit's wiring, the wrapper's three segments, then the wiring
  groups by level): `c0`, then `c2`, each one field element observed; then the one draw.
  After the last round: for each group in that order, `s_o` for `o` in set order, all
  absorbed; then every group's final check `claim_g = sum_i alpha^i eq(z_i, r_g) sum_o
  u_(i,o) s_o` is asserted; then one `mu`, drawn if any group has more than one set (every
  node shape has the three wrapper groups, so it is always drawn); a group of one set exports
  `S~(r_g) = s` without it. **Confirmed**, with one precision: the final checks are asserted
  before `mu` is drawn, as `reduce` does now.
- **U-4.** Separate: each group keeps its own running claim, its own `(c0, c2)` and its own
  implicit `c1 = claim_g + c2`; no sum across groups (C-1, C-3). **Confirmed.**
- **Correction to PB-T5 / C-7:** the batching messages are witness of main, not bytes of a
  node proof. A node made with the new step has another main circuit, so another key digest
  and another statement identifier, and the old and new proofs refuse each other by that; a
  label for the inner transcript is still to be added (C-7), but no proof-format field moves.
- Every challenge is one element of the channel's field read whole (C-5); the step is in
  node main only (C-8).

Status of the referee's conditions (`b-batching-and-hash-referee.md` section 6): **C-1 to
C-8: not met, no code. PB-T1 to PB-T8 and RT-1 to RT-6: not written.** PB-4's count of main
before and after was not made.

### 16.9 Query groups and the verifier's hash queries (referee item m-1; calculator task T-1)

A slot with groups of `u` verifies `P = u * ceil(q / u)` query places; the places past `q`
verify the last query again (the same index, the same openings). The repeated places make no
new hash input: **the distinct hash queries of the in-circuit verifier are those of `q`
queries; its hash evaluations are those of `P`.** A native verifier (the final verifier, a
wallet) verifies `q`.

| Row and slot as built or counted | `q` | `u` | Groups | Places `P` | Repeated |
|---|---|---|---|---|---|
| Certified 1/8, leaf slot and merge slot | 192 | 2 | 96 | 192 | 0 |
| Certified 1/8, merge slot in groups of five (proposed, 16.3) | 192 | 5 | 39 | 195 | 3 |
| Node rate 1/4, merge slot | 235 | 5 | 47 | 235 | 0 |
| Candidate 1/8, merge slot | 111 | 5 | 23 | 115 | 4 |
| Candidate 1/8, leaf slot (does not fit) | 111 | 2 / 4 | 56 / 28 | 112 / 112 | 1 / 1 |
| Candidate 1/16, merge slot | 82 | 4 | 21 | 84 | 2 |

A place costs, for each tree of the proof, one leaf hash and one node hash for each level
between the leaf and the cap layer (depth 5). **The hash evaluations of a proof by kind
(transcript compressions, stream permutations, leaf and node hashes a tree) were not counted
in this run**: the census counts constraint rows by gate path, not calls. Open for T-1.

### 16.10 Notes on 15.7 (lead decisions of 2026-11-20)

Item 1: decided, SHA-256 keys and SHAKE256 streams stay. The maths study
(`decision-b-transcript-hash.md`) finds 15.7's residue estimate for BLAKE3 (about 305,000)
omitted the key finalisation in tree mode; its figure is 350,000 to 405,000. 15.7's figure is
withdrawn. Item 2: 16.8. Item 3: applied (16.6). Item 4 (the wrapper in the Frobenius form):
**planned** with the wallet circuit's move to the current specification; not in this run.

### 16.11 N = 1,500, and what is asked of the lead architect

**No node proof of this run is timed**, so the proving terms stand from 13.6 and 15.9; the
padded sizes of the certified row's slots are the same at 192 queries as at 184 (2^22, 2^20,
2^23), so those figures carry over by count (E).

| Row | N = 1,500 (16-core hosts) | Mark |
|---|---|---|
| Certified, 1/8, node proofs at rate 1/4 (235 queries) | about 8,750 core-seconds, 9.1 hosts | M for level 0 and batching (13.5, 15.6, at 184 and 226 queries), E above level 0 and E for the move to 192 and 235 (same padded sizes) |
| Candidate, 1/8 (111) | about 7,500 | E: merge slots 2^21 (C), the leaf slot 2^22 (C) |
| Candidate, 1/16 (82) | not restated | the leaf slot fits 2^21 as a single circuit (C) and the merge slot in groups of four (C); no proof at rate 1/16 was timed with those slots |

**Capacity (task F; M for footprints, untimed; `bench/q6-chain-20261120-o.sh node0k2 node0k3`).**
Level-0 nodes over the grouped leaf slot, one slot's shift keys for every copy:

| Capacity | Whole AND; domain | Proof bytes | Peak footprint |
|---|---|---|---|
| 1 | 4,083,247; 2^22 | 645,504 | 5.31 GB |
| 2 | 8,303,096; 2^23 | 694,784 | 6.73 GB |
| 3 | 12,522,573; 2^24 | 750,432 | **10.33 GB** (11.5: killed at 17.4 GiB before changes 38 to 40 and groups) |

Capacity 3 is inside 12 GB. Capacity 7 (eight blocks, a 2^25 domain) is about twice capacity
3's footprint by the padded-size law (E: about 20 GB) and was not tried; **capacity or fan-in
8 within 12 GiB is not reached and not built.**

**Decisions asked:**

1. **Merge slots in groups of five at rate 1/8** (16.3): with groups of two the whole passes
   2^22 at level 3. Options: two (as built; 2^23 from level 3), four (3,656,459), five
   (3,080,123; three repeated places). Recommended: five.
2. **The candidate leaf at rate 1/8** (16.7): fits 2^21 only with the wrapper in the
   Frobenius form and as a single circuit, at about 90 ms of final verification; or the
   candidate row moves to rate 1/16, whose leaf slot fits today. Recommended: decide with the
   wallet circuit's move; keep the certified row as the build until then.
3. **The tests that are not `johnson` tests** (16.2): give the nine binaries the build's
   rates as `transcript_binding` has. Recommended.

### 16.12 Tests of this run

| Suite at the head (`bench/results/tests-20261120-o2.txt`, `tests-20261119-o.txt`; script `bench/vt-20261119-o.sh`) | Result |
|---|---|
| This repository, `cat1t,blake3`: library and every integration test, `zk_pad_rank` included | 26 binaries, 77 tests, 0 failed |
| This repository, default build | 26 binaries, 74 tests, 0 failed |
| Vendored `prove_verify` in the 256-bit field (untimed heavy slot, 7.33 GB) | 19 of 19 |
| `zk_recursion_leaf`, `zk_statistics`, `cat1t,blake3` (untimed heavy slot) | 2 of 2; 1 of 1 |
| This repository, `cat1t,blake3,johnson` (run before the last source changes to `src/wiring.rs`, `src/phased.rs`, `tests/zk_pad_rank.rs`; not run again after them) | 16 binaries pass (58 tests), 9 fail on the missing rows (16.2); `zk_recursion_leaf` 2 of 2 |
| Vendored suites in the pin's field | **not run**: no vendored file changed (VENDOR.md) |
| `vectors/check_spbcs.py` after the 256-bit vector was regenerated for the new row | ok (101 verifier messages in each vector) |
| `soundness/rev9_rows.py` | every row the calculator's |
| The chain `target/q6` (levels 0 to 3) and `target/q4`: every step | pass (16.3, 16.6) |

## 17. Sixteenth agent (2026-11-20): the one merge shape; parallel-round batching (P-sh); task T-1; D-6 and the chain timed

Marks as before: **M** measured, **C** counted by building the circuit, **E** estimate. Build
`cat1t,blake3`, certified row (192 queries at rate 1/8, cap 5). Only 17.6's figures are
timings (plain heavy slot, admitted at a 1-minute load under 8; four threads); every other
run went through the untimed heavy slot at a load of 11 to 14. Raw results:
`bench/results/q7-chain-20261120-p.txt`, `u1-chain-sequential-20261120-p.txt`,
`u2-chain-parallel-20261120-p.txt`, `u-timed-20261120-p.txt`, `t1-kq-20261120-p.txt`,
`tests-20261120-p.txt`; scripts `bench/u-chain-20261120-p.sh`, `bench/u-timed-20261120-p.sh`.

### 17.1 Lead decisions of 2026-11-20 applied (task A)

1. **Merge slots in groups of five** (`groups::default_unit`: two for a slot that verifies a
   leaf proof, five for a slot that verifies a node proof, four at the candidate row of 82
   queries). Confirmed by count and build on the four-shape chain (`target/q7`, M: recorded,
   replayed, proven, verified to level 3): merge slots 3,080,123 / 3,095,338 / 3,108,818 AND
   at levels 1 to 3, wholes 3,473,130 / 3,608,784 / **3,743,067 AND: the level-3 whole is inside 2^22**.
2. The candidate leaf at rate 1/8: deferred to the wallet circuit's move; no work.
3. **The nine binaries take the build's rates** (`params::Row::build_rates`: `(1, 2)`, and
   `(3, 4)` in the `johnson` build; `zk_pad_rank`'s rate-1/2 case runs at 1/16 there; the
   spBCS vector of that build is `vectors/spbcs-b-256-blake3-shake256-johnson.json`).

### 17.2 The one merge shape (task B; M: recorded, replayed, proven, verified to a level-3 root)

Built as 16.5 designed it, with one change found while building (the level-0 key cannot be a
constant either). Provenance: Original (the Ycash developers, 2026); it relates to 14.6 and
16.5 and to the padded operation matrices of the pinned verifier (`reduction::padding_scales`).

- **Equal verifier inputs (`stamp::Pad`).** A verifier with the wiring deferred reads of a
  system: the row variables of each operation, the private words, the public words and the
  constants in order. `Layout::with_pad` states them: rows of ZERO, AND, BMUL padded with
  empty rows to 2^22, 2^22, 2^20; 7,602,176 private words; **one ordered constant table** of
  8,192 words (7,091 in use, zeros after). `recbench uplan` reaches the table by recording
  the merge slot until its constants are all in the table: **it closes in two rounds** (as
  16.5 measured it would) and then asserts that the level-0 system and the merge system give
  a verifier the same inputs.
- **One public layout (`node::Uniform`), 1,194 words:**
  `[D | K0 | KM | f0 | fM | four leaf claims | level-0 wiring claim | merge wiring claim]`.
  Both wiring shapes have 68 variables.
- **Both keys on words (change against 16.5).** The merge key is a function of the merge
  circuit; the level-0 key is a function of the constant table, which holds the merge slot's
  constants: neither can be a constant of the slot. `K0` and `KM` are public words; the slot
  binds the child's transcript to the identifier whose key digest is the child's own `KM`
  (kind `f = 1`) or `K0` (`f = 0`), on wires (VENDOR.md change 44: a statement in parts); a
  merge asserts every child's `K0` is its own and a merge child's `KM` is its own; a level-0
  node states `KM`, both flags and both wiring places as zeros; **the final verifier compares
  the root's `K0` and `KM` with the real keys.** One circuit name for both kinds
  (`bundle/node/mode0`); the kinds differ in the key digest.
- **Flags as claim weights (`SlotKind::group_claims`).** The level-0 wiring group takes each
  slot's carried claim under the child's `f0` and the child proof's own claim under `1 + f`;
  the merge wiring group the carried claim under `fM` and the own claim under `f`; exported
  flags are the ORs. The flags are absorbed with the claim elements before `alpha`.
- **Chain (`target/u2`, parallel batching; `target/u1` the same with the sequential step):**

| Step | Result (M) |
|---|---|
| Merge slot, 39 groups of five | 3,109,248 AND; 774,154 BMUL; 2,734,812 ZERO; 6.15 M words; 1,471 public words |
| Level-0 node, uniform | proven; final verification passes; nine refusals |
| Merge slot on the level-0 proof (kind 0) and on merge proofs (kind 1) | holds; refused: the other kind, the other key, a changed carried claim, key word, proof byte, opening byte |
| Merge nodes of levels 1, 2, 3: **the same circuit and key** | proven; main refuses a changed cell, a false wiring claim, a child stating another level-0 key |
| **Level-3 root** | **verified by a final verifier that reads two shapes** (level 0: 18.0 M terms; merge: 20.5 M); refused: a changed digest word, `K0`, `KM`, `f0`, `fM`, leaf claim, last claim word, proof byte, the other kind's identifier |

Given up: the merge system's ZERO rows are padded from 2.82 M to the level-0 system's 2^22
(AND 3.38 M of 2^22); the table's length (8,192) is 1,101 words over what is in use.

### 17.3 Parallel-round batching, protocol P-sh, as the node's step (task C)

`src/pbatch.rs` is the whole protocol; `node::batch_parallel` only lists what is bound and
what the groups are. **Alignment built: end-aligned (U-1)**, one `alpha` (U-2), every active
group's `c0, c2` in group order then one challenge (U-3), separate running claims (U-4), as
16.8 confirmed. The sequential step stays in `NodeMain::build_sequential` for the
differential test and the counts. **The referee's verdict covers the design; this code is
new and is not refereed.**

| Condition | State | Where enforced (comment in `src/pbatch.rs`) | Test |
|---|---|---|---|
| C-1 separate running claims | met | `run`: `claims[g]` written at `alpha`, then by its own fold only | `pbt2_false_claims_are_refused`, `rt3_the_same_error_in_two_groups_is_refused`, `rt1_the_forging_variant_is_refused` |
| C-2 `alpha` after every claim element, `mu` after every `s` | met | `run`: the bind loop; the finals loop | `pbt3_binding_of_every_coefficient_and_every_claim_element`, `rt2_mu_drawn_before_a_groups_values_is_forged_the_built_order_is_not` |
| C-3 every active group's coefficients before the challenge; own implicit `c1` | met | `run`: the round loop | `pbt3_..`, `rt2_a_challenge_drawn_before_a_groups_coefficients_is_forged_the_built_order_is_not` |
| C-4 schedule a function of the shape, bound | met | `Schedule::of`; `label` (schedule and claim counts in the first element absorbed); the key digest | `pbt3_..` (label), `pbt1_..` |
| C-5 whole challenge | met | `run`: the one `r` folded and pushed as drawn | `pbt1_true_claims_reduce_to_true_claims_at_the_suffix`, `pbt4_differential_against_the_sequential_reduction` |
| C-6 every final check; one set, no `mu` | met | `run`: `assert_zero` a group | `pbt2_..`, `rt4_shapes_without_mu_and_groups_of_one_claim` |
| C-7 own label; old and new refuse each other | met, with the reading of 16.8: the label (`pbatch::label`, `VERSION`) is the first element absorbed; the batching messages are witness of main, so "format version" is the node circuit, its key digest and its statement identifier; `params::FRAMING_VERSION` is unchanged (leaf identifiers do not move). **For the referee to accept or refuse.** | `label` | `pbt5_pbt7_the_parallel_node_is_another_circuit_with_fewer_rows`; `recbench ucross` on real level-3 roots (each chain's verifier accepts its own root and refuses the other's) |
| C-8 not in leaf proofs | met | called from `node.rs` only | `c8_the_step_is_in_node_main_only` |

| Test | State | Name |
|---|---|---|
| RT-1 forging variant refused, native and in circuit, each short and each longer group, weightings 1 and `alpha^i` | passes | `rt1_the_forging_variant_is_refused` (9 pairs) |
| RT-2 order mutation (`pbatch::Rules`) | passes | the two `rt2_` tests |
| RT-3 | passes | `rt3_the_same_error_in_two_groups_is_refused` |
| RT-4 | passes | `rt4_shapes_without_mu_and_groups_of_one_claim` |
| RT-5 | passes | `rt5_cheating_before_the_shortest_group_starts_is_refused`; the suffix in `pbt1_..` |
| RT-6 (PB-T6 with F-1, F-2) | passes | `tests/pbatch_toy.rs`: late joining forged for every pair of challenges; the padded form refused (explicit form in round 1; implicit form accepted for exactly 511 of 65,536 pairs); equal powers cancel |
| PB-T1 to PB-T4 | pass | `pbt1_..`, `pbt1_in_circuit`, `pbt2_..`, `pbt3_..`, `pbt4_..` |
| PB-T5 | passes | `pbt5_pbt7_..`, `recbench ucross` |
| PB-T7 (C) | counted | below |
| PB-T8 | passes | `pbt8_the_round_bound_of_lemma_p_exhaustively_on_gf16` (at most 2 of 16 challenges, reached) |

One note for the referee on RT-2's second half: with the built order a prover that names its
own `s_o` always meets the final check; what the test asserts is that the exported claim is
then false (it is `mu`, drawn after, that binds them), and that under the mutated order it is
true.

**PB-T7 (C; `uplan` on both forms, capacity 1):**

| | Sequential | Parallel | |
|---|---|---|---|
| Level-0 main, AND rows | 267,217 (non-uniform, 16.3) | 156,525 | |
| Merge main, AND rows (six groups) | 527,713 | **271,251** | 1.95 times fewer |
| Merge system, natural AND rows | 3,636,961 | 3,380,499 | |
| Verifier messages of main's transcript | 4 groups: 59 + 31 + 30 + 38; merge: + 70 + 70 | **59 (level 0); 70 (merge)** | `n_max + 2` |
| Shapes a final verifier reads, terms | 20.8 M + 27.0 M | 18.0 M + 20.5 M | |

**PB-O4 (M, untimed):** with every group's prover live the merge node's process peaks at
7.16 to 7.30 GB footprint (levels 1 to 3, capacity 1, outer prover included); the batching
and main's witness reach 4.1 to 4.6 GB resident.

### 17.4 Task T-1: the verifier's hash queries (task D)

Table, method and the answers to items 5 to 10: **`docs/t1-hash-queries.md`**; lines for the
calculator: `bench/results/t1-kq-20261120-p.txt` (33 lines); tests `tests/t1_hash_queries.rs`
(7; all ran and pass); counters VENDOR.md change 45. **No measured `k_q` exceeds the
calculator's.**

| Shape, certified row | Verifier | `N_msg` | `q_IOP` | `k_q` (calculator: 40,416) | Hash calls, maximum |
|---|---|---|---|---|---|
| Leaf proof | native | 254 | 1,160 | 27,188 | 14,279 |
| Leaf proof | leaf slot, groups of two | 276 | 1,160 | **27,232** | 14,301 |
| Node proof | native | 286 | 968 | 22,836 | 11,208 |
| Node proof | merge slot, groups of five | 286 | 983 | 23,181 | 11,376 |
| Main's inner batching transcript | | 59 (level 0), 70 (merge) keys and streams | | | |

Other rows by formula from the same code path (not run): rate 1/2 41,124 against 74,010; 1/4
31,792 against 47,520; 1/16 25,992 against 37,896; candidates 16,192 against 24,378 and
14,712 against 19,128. Findings for the calculator's maintainers and the lead (not acted on here):
(1) `soundness/rev9_rows.py` now prints DIFFERS: calculator revision 10.1 counts padded
places (74,940, 25,170, 19,536 where `params.rs` records 74,010, 24,378, 19,128); the query
counts are unchanged, the recorded `k_q` and need are revision 9's; (2) `hashterm.check_report`
refuses the true lines (`N_msg` 254 to 286 is under its floor); (3) the leaf slot makes 11
verifier messages more than the native verifier; (4) the eight terminal-codeword leaves are
opening records the calculator omits; (5) `prove.rs` computes `cs_digest` with BLAKE3 in the
`blake3` build while its comment and the identifier's `hash-suite:sha256;` say SHA-256, and
`stamp::key_digest_of` hashes main's system with no prefix; (6) host statement hashes per
node, the injectivity of the identifier's encoding and system A's label: not established.

### 17.5 The fit table: what changed

| Slot | Queries | Groups | Slot AND | Fits |
|---|---|---|---|---|
| **Merge, certified, 1/8, one shape, parallel batching** | 192 | 39 of five | 3,109,248 | yes (M): the whole is 3,380,499 AND natural, stated 2^22, **the same at every level** |
| Leaf, certified, 1/8 | 192 | 96 of two | 3,816,030 | yes (M, unchanged); the level-0 whole is stated at 2^22 AND rows |

Rows of 16.7 not named here are unchanged; none was recounted on the one merge shape (the
node at rate 1/4 and the candidate rows have no plan (`uplan`) yet).

### 17.6 Timed (M; plain heavy slot, 1-minute load 6.2 to 8.2 after each run, four threads, one run each)

**D-6, restated from measurement: a level-3 root verifies in 107.6 ms** (best of five, 107.6
to 119.9) = reduction 1.3 + own wiring 33.5 + opening 2.2 + keys and four leaf claims 9.0 +
the two carried wiring claims 61.5; 38.6 M terms in two shapes. **Level-0 root: 47.7 ms.**
The 100 ms target is not met by 8 ms; 16.4 measured 156 to 176 ms. The leaf circuit's wiring
claim is now read through the phased evaluator (`ufinal`; 9.0 ms for the four where 16.4 had
17 to 28).

| Node (capacity 1, rate 1/8) | Prove | Main's keys | Batching and main's witness | Core-seconds a node |
|---|---|---|---|---|
| Level 0 | 6.12 | 0.24 | 0.69 | 7.05 |
| Merge, level 1 (one wiring claim live) | 5.85 | 0.32 | 3.66 | 9.83 |
| Merge, level 2 (two) | 4.47 | 0.24 | 5.43 | 10.14 |
| Merge, level 3 (three) | 4.66 | 0.23 | 5.30 | 10.19 |

Leaf-slot witness 0.25 s; merge-slot witness 0.07 s (untimed); one slot's keys 1.0 to 1.5
core-seconds once a shape. Not timed in this run: the leaf proof itself (the wallet's), the
node at rate 1/4, capacity above 1, the candidate rows.

**N = 1,500, fan-in 4 (1,500 leaf slots, 502 child slots, 127 nodes above level 0):**

| Part | Core-seconds | Mark |
|---|---|---|
| Level 0: 1,500 slots at 7.05 | 10,580 | M at capacity 1, load 7 |
| Levels above, proving and keys: 502 slots at 4.7 to 6.2 | 2,360 to 3,110 | M at capacity 1; E for capacity 4 |
| Batching: 659 wiring claims (375 + 2 x 94 + 3 x 32) at 1.8 to 3.7 a claim | 1,190 to 2,440 | E from M (5.30 to 5.43 for two or three claims, 3.66 for one) |
| **Total** | **14,100 to 16,100: 14.7 to 16.8 hosts of 16 cores** | M and E as marked |

This is above 13.6's 11,360, which was measured at a load of 4 at 184 queries: the level-0
proof here cost 6.12 core-seconds against 4.14 there, with the ZERO rows padded and a load of
7. **The two are not comparable until the same node is timed at a load under 5**; the node
at rate 1/4 (16.11's 8,750) was not made on the one merge shape. Proof bytes are 17.7.

### 17.7 Proof bytes (M, exact; they vary by a few hundred bytes with the query positions)

| Proof | Bytes (every sample of this run) |
|---|---|
| Leaf, zero-knowledge, 192 queries, rate 1/8 | 726,016; 726,176 (16.3; the same files' kind) |
| Level-0 node, uniform layout, rate 1/8 | 647,200; 647,392 (parallel); 645,216 (four-shape chain) |
| Merge node, one shape, rate 1/8 | 645,856; 647,104; 647,296; 648,352; 648,448; 649,984 (parallel); 645,760; 646,048; 648,736 (sequential) |
| Public words of every node | 1,194 words: 9,552 bytes |
| Node at rate 1/4 (235 queries) | 774,144 (16.3, the four-shape form; not made on the one merge shape) |
| Candidate rows (111, 82) | not made |

### 17.8 Not reached; decisions asked

Not reached: capacity or fan-in 8 within 12 GiB (task F); the node at rate 1/4 and the
candidate rows on the one merge shape; a merge node with children of both kinds in one node
(capacity 1 only: the flags of mixed slots are built and are exercised by tests of main's
refusals only); a unit test of `stamp::Pad` apart from the chain (`uplan` asserts the equal
inputs; `ucross`, `ufinal` verify on it).

Decisions asked of the lead architect:

1. **C-7's reading** (17.3): the node circuit's key digest as the format version, or a bump of
   `FRAMING_VERSION` (every identifier, leaf included, and both spBCS vectors move).
   Recommended: the first; the referee to confirm.
2. **D-6 at 107.6 ms.** Options: accept the measured figure as the restated target; or cut the
   table to its 7,091 words and the ZERO padding (a few ms, E); or batch the root's own wiring
   claim with the carried merge claim in one further node (one shape read once: about 75 ms,
   E, at one more proof). Recommended: restate the target at 110 ms on four cores.
3. **The record of `k_q` in `params.rs`** (17.4 finding 1): move `CAT1_KQ` / `JOHNSON_KQ` and
   the needs to revision 10.1's padded counts (identifiers of rates 1/2 and of the candidate
   rows change; the certified row's does not). Recommended: yes, with the calculator's maintainers.
4. **The identifier's `hash-suite` text and the unprefixed key digests** (17.4 finding 5):
   correct the text and add prefixes in one identifier change. Recommended: with decision 3.

### 17.9 Suites at hand-over (M; `bench/vt-20261119-o.sh` into `bench/results/tests-20261120-p.txt`, 2026-11-20 02:34 to 03:06 UTC, load 8 to 15, untimed)

| Step | Binaries | Passed | Failed | Ignored |
|---|---|---|---|---|
| own, `cat1t,blake3` | 29 | 97 | 0 | 6 |
| own, default | 29 | 91 | 0 | 2 |
| own, `cat1t,blake3,johnson` | 29 | 94 | 0 | 2 |
| heavy (`zk_recursion_leaf`, `zk_statistics`, `prove_verify`; both builds), heavy slot | 5 | 25 | 0 | 0 |
| vendored (compute, prover, verifier, iop, iop-prover, recursion) | 15 | 300 | 0 | 3 |

Run at `047d3b2` with the uncommitted notes; the vendored step compiled after `1f67267` (the
R-3 test, which also passed in its own run). Added after the run and run alone:
`tests/uroot.rs` (6, pass, `481f17f`). Not re-run after `481f17f`: the three own steps (the
change to `Uniform::read` has no caller under `tests/`).

### 17.10 Reviews of 2026-11-20 acted on (the seventeenth agent)

- **Zero-knowledge referee R-2:** the stale "not built" line on fold-tree salts (section 9)
  carries a dated correction. **R-3:** test
  `every_fold_round_tree_of_a_zk_opening_is_salted_and_the_terminal_is_not`
  (`iop-prover/src/basefold/channel.rs`): a recording Merkle channel checks every fold-round
  leaf digest is `H(values || salt)` (and not `H(values)`), the terminal's and a transparent
  opening's are `H(values)`; with `commit_round` forced unsalted it fails ("tree 1 of 2: salt
  length"). `1f67267`.
- **Guest-equivalence review** (`yugen-proofs/docs/b-guest-equivalence-review.md`):
  - G-1 (met in part): the merge slot's kind choice (`uroot::kind_choice`), its record and fill
    (`uroot::record`, `USlot`) and the root's native checks (`uroot::check_root`, `RootRule`)
    are library code; `recbench` calls them. Covered under `tests/uroot.rs` at the level of the
    kind subcircuit and the root rule; the recorded slot itself (a 3.1 M AND circuit) is
    exercised only by the chain runs (`uplan`, `unode`, `ufinal`). `ufinal` now times the root
    checks as one part (its "keys and four leaf claims" column reads 0; the sum is unchanged).
  - G-2 (met): `node::Uniform::read` returns an error for a flag word outside {0, 1} and for a
    wrong word count; `rtb7_a_flag_word_outside_0_and_1_is_refused`.
  - G-3 (not built; justified): the child proof is private to the slot and the recorded
    verifier consumes a fixed-length tape, so the extractor reads exactly what the circuit
    consumed and the statement proven is the same with or without trailing bytes; the native
    final verifier keeps `finalize`. An honest prover never writes trailing bytes, so RT-B8 is
    left to the lead's decision.
    **Condition (P-sh code referee NOTE-1, `yugen-proofs/docs/pbatch-code-referee.md` at
    `0be198a`; justification ACCEPTED on it):** it holds only while no digest of a child
    proof's bytes is made public or bound to any identifier or statement; if that ever
    changes, G-3 must be built (the slot replay refuses a proof with bytes left).
  - RT-B1 met (`rtb1_the_kind_flag_is_0_or_1_and_chooses_the_key`, kind subcircuit alone);
    RT-B5, RT-B6 met in the root rule on synthetic public words
    (`rtb5_a_false_carried_level0_claim_is_refused`,
    `rtb6_a_root_under_another_key_is_refused_by_the_key_compare`), not with re-proved roots;
    RT-B7 met; RT-B2, RT-B3, RT-B4, RT-B8, RT-B9 not met under `tests/` (B2 to B4 have
    counterparts in the `unode` refusals of 17.2 on `target/u2`).
- **Census (`b-round-census.md`) 127 against 131:** 127 is the count of verifier sampling keys
  measured on the code path (`t1-kq-20261120-p.txt`, `j_v`); 131 is the census's grouping by
  "no prover message between". They count different things; for `k_q` the measured 127 is the
  one to use. Which four census groups share one key was not traced line by line.

## 18. Eighteenth agent (2026-11-20): the N = 1,500 jump explained; the chain timed again; RT-B under `tests/`

Lead decisions applied: **D-6 is the measured 107.6 ms** (level-3 root, four cores, 1-minute
load 6.2 to 8.2; 17.6), recorded as the figure, not chased further. G-3: the seventeenth
agent's justification (17.10) stands pending the referee. `k_q` in `params.rs`: moves to the
calculator's reported-input path; this repository supplies the per-shape lines
(`bench/results/t1-kq-20261120-p.txt`) and does not edit `yugen-proofs`.

### 18.1 Why N = 1,500 went from 8,750 to 14,100 to 16,100 core-seconds (task A, first half)

The two figures price **different nodes**; neither is an arithmetic error, but the 8,750 is not
a figure for the system as now built.

| Term | 8,750 (15.9 / 16.11) | 14,100 to 16,100 (17.6) | Growth | Cause |
|---|---|---|---|---|
| Level 0, 1,500 slots | 5,910: 3.94 a slot, **K = 4, node proofs at rate 1/4**, load 4 (M, 13.5) | 10,580: 7.05 a slot, **K = 1, rate 1/8**, uniform layout, load 7 (M, 17.6) | **+4,670** | configuration (K = 4 shares main, padding and the outer prover over four slots; rate 1/4 commits a smaller codeword), the uniform layout's ZERO padding to 2^22 (17.2, "given up"), and load 7 against 4 |
| Levels above, 502 slots | 1,860 (E from M: 3.7 a slot at rate 1/4) | 2,360 to 3,110 (M at capacity 1: 4.47 to 5.85 prove plus keys) | +500 to +1,250 | rate 1/8 against 1/4; load |
| Batching | 980 (M: 1.47 a claim, grouped shape, four claims, 15.6) | 1,190 to 2,440 (E from M: P-sh nodes of one to three claims, 3.66 to 5.43 a node with main's witness) | +210 to +1,460 | the 17.6 per-claim figure is a node's batching **and main's witness** divided by its claims at capacity 1 (one child); 15.6's was at four claims, where fixed costs divide by four |

So the largest part (about 4,700 of 5,350 to 7,350) is level 0, and it is a change of
configuration, not a regression of the prover: 17.6 measured the only node the one merge shape
has built so far (capacity 1, rate 1/8). The like-for-like comparison is 13.6's rate-1/8
column, 11,360 at load 4 (level 0 at 4.77 a slot): against it level 0 grew from 4.77 to 7.05
(+48%), of which the uniform ZERO padding and the load are the two candidates; only a run at
the load of 13.5 separates them (18.2). **The new figure is right for what it prices; the old
one is right for a node (K = 4, rate 1/4) that the one merge shape has not yet been built at.**
The figure the lead should use is the one of 18.2, at the load stated there.

### 18.3 RT-B2 to RT-B4, RT-B8, RT-B9 under `tests/`; the full slot run (tasks B, C; G-1 remainder)

Provenance: the tests are the guest-equivalence review's (section 4); the small systems are
Original (the Ycash developers, 2026). Default build (116 queries at rate 1/8 at the pin's row);
run at `HEAD` of this section's commit, untimed.

| Test | Where | What it shows | State |
|---|---|---|---|
| G-1 full slot run | `tests/uslot.rs::recorded::the_recorded_merge_slot_holds_on_both_kinds_and_refuses` | `uroot::record` against a small system in the uniform public layout (211,883 AND rows, 116 queries in groups of five); real proofs of both kinds filled by `USlot::fill`; the grouped system holds; refusals of a changed key word, two changed proof bytes, `f = 2, 3` | passes |
| RT-B2 | the same test | a level-0 proof fed under `f = 1` (identifier from `KM`) and a merge proof under `f = 0` fail their transcripts; a proof made under `K0` is a level-0 child and not a merge child | passes |
| RT-B3 | `tests/uslot.rs::rtb3_..` | a merge child stating another `KM` is unsatisfiable at `child[1].KM[i]` (each `i`); the `KM` place of a level-0 child is free; a child stating another `K0` is refused at `child[0].K0[0]` | passes |
| RT-B4 | `tests/uslot.rs::rtb4_..` | the head `f0 = 0` with a level-0 child, `fM = 0` with a merge child, `fM = 1` with none: the constraint system does not hold | passes |
| RT-B8 | the recorded-slot test | a child proof with one trailing byte: refused natively (empty tape), accepted by the slot replay with the same public words. This is the G-3 position accepted by the P-sh code referee under NOTE-1 (17.10); it becomes a refusal if G-3 is ever built | passes, as the accepted behaviour |
| RT-B9 | `tests/zk_wrapper_key.rs` (ignored by default: run under `bench/guard.sh`) | toy zero-knowledge proof verified by `ZkRecursiveCircuit` with the wrapper deferred: the deferred precommit (key) claim, and the public and private claims, changed in any one word are refused by `check_deferred`. A re-proved inner proof with a disagreeing key is not made (the pinned prover cannot write one): the refusal is at the claim such a proof would have to carry | passes |
| Mixed kinds in one node (17.8) | `tests/uslot.rs::a_uniform_merge_of_both_kinds_holds` | a capacity-2 merge main of a level-0 and a merge child holds and exports `f0 = fM = 1` and both keys | passes (main only; not proven as a node) |

### 18.4 The node at rate 1/4 (235 queries) on the one merge shape (task D; M, untimed: counts, sizes, pass or fail only)

`bench/u-chain-20261120-p.sh` with `DIR=target/u4 RATE=2` (leaf proofs at 1/8, nodes at 1/4),
every step through the untimed heavy slot at a 1-minute load of 14 to 50; raw log
`bench/results/u4-chain-rate4-20261120-q.txt`. Recorded, replayed, proven and verified to a
level-3 root, with every refusal of 17.2.

| Item | Rate 1/4 (M) | Rate 1/8 (17.2, 17.7) |
|---|---|---|
| Merge slot | 235 queries in 47 groups of five; **3,631,260 AND**, 907,161 BMUL, 3,257,869 ZERO; 7.20 M words | 192 in 39; 3,109,248 AND |
| Merge system, natural | ZERO 3,338,079, **AND 3,902,511**, BMUL 910,977: inside 2^22 (7% to spare) | AND 3,380,499 |
| Level-0 system, natural | ZERO 3,402,059, AND 3,972,555, BMUL 881,428 | (leaf slot unchanged) |
| Constant table | closes in two rounds, 7,091 of 8,192 words | the same |
| Level-0 node proof | 714,880 B | 647,200 to 647,392 B |
| Merge node proofs (levels 1, 2, 3) | 712,768; 711,616; 716,704 B | 645,856 to 649,984 B |
| Peak footprint of a node step | 5.2 to 7.5 GB (heavy slot) | 7.16 to 7.30 GB |
| Root verification (3 threads, load 15 to 40: **void as timing**) | passes at levels 0, 1, 3 | |

So the rate-1/4 node **fits the one merge shape** and its proofs are about 66 KB **larger** than
at rate 1/8 (more queries, each opening a shallower tree), not smaller: 16.3's 774,144 B was the
four-shape form. The rate-1/4 node is no longer cheaper to verify by bytes; its only possible
gain is proving time (a smaller codeword), which is for 18.2's timed run to show.

### 18.6 HVZK referee H-3 (part): `zk_pad_rank` at the certified row (M)

`cargo test --release --features cat1t,blake3 --test zk_pad_rank` under `bench/guard.sh 5800`
(peak 798 MB), result `bench/results/padrank-q192-20261120-q.txt`: **rank 192 at q = 192, rate
1/8**, both masked rounds (log length 17 and 18), at positions `0..q` and six random sets; and
rank 385 at rate 1/2 (q = 385). Both tests pass. The rest of H-3 (N3 as a lemma, the opening
simulator of F-5 (b)) is the maths team's specification first (`yugen-proofs/docs/zk-composition.md`);
the simulated-against-real test follows it and is not built.

### 18.5 Candidate rows on the one merge shape (task D; M, untimed, framing version 2)

`recbench` built with `cat1t,blake3,johnson` (`target/release/examples/recbench-j`); chains to a
level-1 root (`target/u5`: 111 queries at 1/8; `target/u6`: 82 at 1/16, leaves at 1/8); raw logs
`target/logs/u5-chain.log`, `u6-chain.log`. Both verify to level 1 with every refusal.

| Row | Merge slot | Merge system, natural | Fits 2^21? | Node proofs |
|---|---|---|---|---|
| 111 at 1/8 | 23 groups of five; 2,014,622 AND | AND **2,285,873**, ZERO 1,739,966 | **no**: AND is 9% over 2^21 (stated 2^22) | 398,400; 398,880 B |
| 82 at 1/16 | 21 groups of four; 1,859,816 AND | AND **2,131,067**, ZERO 937,222 | **no**: AND is 1.6% over 2^21 (stated 2^22) | 333,920; 329,056 B |

Neither candidate's node fits 2^21 on the one merge shape: the level-0 system pads both shapes
(its leaf slot is 2^22 at the candidate rows, 15.9). Taken before the salt change of 18.7, which
adds 16 bytes to every proof and so far no rows to a merge slot.

### 18.7 Security profile Y in system B (lead's top priority of 2026-11-20; `fea8c91`)

As `yugen-proofs/docs/decision-security-profile.md` W-5 and row (P) specify: **proof salt 80 B**
(`spbcs::SALT_BYTES`; in circuit ten salt wires, `SALT_WIRES = SALT_BYTES / 8`; VENDOR.md change
46), **leaf salt of the category 1 rows 96 B** (`CAT1_SALT_BITS = 768`, an allowed length);
`FRAMING_VERSION` 2 to 3 (every identifier moves). The three spBCS vectors were regenerated and
recomputed by `vectors/check_spbcs.py` (ok). Provenance: Published parameter rule (the decision
record's), applied here.

At the new lengths, certified row (192 at 1/8), chain `target/u7` to a verified level-3 root
(M, untimed; `bench/results/u7-chain-profileY-20261120-q.txt`):

| Item | Profile Y | Before (17.2, 17.7) | Fits |
|---|---|---|---|
| Leaf proof (zero knowledge) | **759,024 B** | 726,016 | |
| Leaf slot (96 groups of two) | residue 645,550 AND + 96 x 31,388; holds | | yes, level-0 whole AND 3,946,423 under 2^22 (6% to spare) |
| Merge slot (39 groups of five) | 3,109,620 AND | 3,109,248 | yes; merge whole AND 3,381,235 under 2^22 |
| Level-0 node proof | 648,176 B | 647,200 to 647,392 | |
| Merge node proofs, levels 1 to 3 | 646,448; 644,624; 646,928 B | 645,856 to 649,984 | |

**Nothing stops fitting 2^22.** The nodes at rate 1/4 and the candidate rows (18.4, 18.5) were
measured before the change (framing 2); their slots gain at most a few hundred rows from it (by
the certified row's +372 AND), so the 18.5 verdicts (no 2^21 fit) stand.

### 18.8 HVZK simulator specification (`zk-composition.md` 5.2, `c73ff53`): what is built

| Test | State |
|---|---|
| SB-4 (`zk_pad_rank` at q = 192) | met (18.6) |
| SB-3, (H-DC) on the padded wallet wrapper system and `n_x` | met in part: `tests/zk_sim_b.rs` asserts each of the 12 dummy operand wires occurs once, alone, in its own operand, and nowhere else; padding is `one * one = one`; **`n_x = 18`** (196,920 circuit constraints, 2^18 padded), so the bound's `n_x <= 32` holds. Not built: the `alpha_i` at a drawn `r_x` and the control distinguisher |
| SB-1 (`simulate_b_leaf`), SB-2 (determined-value replay), SB-5 (freshness) | not built |

### 18.2 Timed chain at low load: not reached

The machine's 1-minute load stayed between 9 and 72 through this run; no timed step ran. A
waiting run is left (`target/logs/timed-low-load.sh`, pid in its log, on `target/u7` at profile
Y; it waits up to 90 minutes for a load under 5, then runs at under 8; results into
`bench/results/u-timed-20261120-q.txt`). Until it reports, 17.6 stands (load 6 to 8).

### 18.9 Suites at hand-over (M; `bench/vt-20261119-o.sh` into `bench/results/tests-20261120-q.txt`, started after `fea8c91`, load 8 to 27, untimed)

| Step | Binaries | Passed | Failed | Ignored |
|---|---|---|---|---|
| own, default | 32 | 101 | 1 (`wallet_key`: counted a 64-byte salt; fixed in `4deb2d2`, passes alone) | 3 |
| own, `cat1t,blake3` | not run: `tests/zk_sim_b.rs` did not compile at that moment (fixed in `4deb2d2`; it and `wallet_key` pass alone in that build) | | | |
| own, `cat1t,blake3,johnson` | 33 | 106 | 0 | 3 |
| vendored | 15 | 299 | 1 | 3 |

The vendored failure: `recursion/tests/basefold_opening.rs::a_corrupted_commitment_root_is_rejected`
still refuses the corrupted root, but by the replay and not by the `layer` path the test
names (deterministic). It appeared with VENDOR.md change 46 (ten salt wires in every recorded
channel); the cause is not traced and the test is not weakened: **open**. Run alone after the
fixes: `uslot` (4), `pbatch` (14), `pbatch_toy` (4), `node_main` (2), `zk_wrapper_key` (1,
ignored by default), `zk_pad_rank` (2, `cat1t,blake3`), `zk_sim_b` (1), `wallet_key` (1),
`spbcs_vectors` (1 in each of the three builds).

## 19. Nineteenth agent (2026-11-20): the timed chain at profile Y, SB-3 and SB-5, the vendored root test, fan-in 8

### 19.1 Timed chain (M; `target/u7`, profile Y, framing 3; `bench/results/u-timed-20261120-q.txt`)

The waiter of 18.2 (pid 13408) met its threshold (1-minute load 4.83 at 04:34:28Z) and ran every
step; it exited at 04:38:26Z. **Load: 4.8 to 7.9 at the start of the steps, 6.5 to 8.1 after
them** (another team's builds ran throughout): under 8, not under 5. Configuration: the one
merge shape, **capacity 1 at every level (K = 1)**, node proofs at rate 1/8 (192 queries), leaf
slot in groups of two, merge slot in groups of five, plain heavy slot, four threads, one run each.
This is 17.6's configuration (not the 8,750's: K = 4, nodes at rate 1/4, never built on the one
merge shape).

| Node | Prove | Main's keys | Batching and main's witness | Core-seconds a node | 17.6 (load 6 to 8, profile before Y) |
|---|---|---|---|---|---|
| Level 0 | 5.83 | 0.23 | 0.68 | **6.74** | 7.05 |
| Merge, level 1 | 5.18 | 0.25 | 3.34 | **8.77** | 9.83 |
| Merge, level 2 | 5.60 | 0.24 | 5.35 | **11.19** | 10.14 |
| Merge, level 3 | 5.54 | 0.25 | 6.21 | **12.00** | 10.19 |

Merge-slot witness 0.04 s a level; one slot's keys 0.83 to 1.29 s once a shape. Proof bytes:
leaf 763,152; level 0 649,520; levels 1 to 3 644,528, 645,680, 648,176. **D-6: a level-3 root
verified in 151.6 ms** (best of five, 151.6 to 163.9; own wiring 43.1, carried wiring claims
100.9) at load 6.9; 17.6 had 107.6 ms at a lower moment of load. The difference is in the
carried claims (61.5 to 100.9 ms) and is not separated from the load by this run: the D-6 figure
stays open until a run at load under 5. Every refusal of 17.6 holds. The leaf proof's time is
not printed by `recbench leaf` (heavy slot 18 s with the verifier build).

**N = 1,500 from these values** (the tree of 17.6: fan-in 4, 1,500 leaf slots, 502 child slots,
659 wiring claims; capacity 1, rate 1/8):

| Part | Core-seconds | Mark |
|---|---|---|
| Level 0: 1,500 slots at 6.74 | 10,110 | M, load 5 to 8 |
| Levels above, proving and keys: 502 slots at 5.43 to 5.84 | 2,730 to 2,930 | M at capacity 1 |
| Batching: 659 claims at 2.07 to 3.34 a claim (6.21/3, 5.35/2, 3.34/1) | 1,360 to 2,200 | E from M |
| **Total** | **14,200 to 15,240: 14.8 to 15.9 hosts of 16 cores** | |

So 17.6's 14,100 to 16,100 is confirmed by measurement at profile Y, narrowed; it prices the
capacity-1, rate-1/8 node. The 8,750 is a different configuration and is still not measurable on
the one merge shape (19.4: capacity above 1 was not plannable before this section's fix).

### 19.2 HVZK simulator tests (`tests/zk_sim_b.rs`; `cat1t,blake3`, peak 798 MB, all pass)

| Test | State |
|---|---|
| SB-3 (H-DC), `n_x = 18` | met (18.8) |
| SB-3 `alpha_i` | met at 64 draws of `r_x` uniform in `K^18` (the HVZK setting, 5.2.3's ordering) at the wallet leaf's dummy indices 196,920 to 196,923: all nonzero, `alpha_1 != alpha_2`, `alpha_3 != alpha_4`. Not read from a proof's transcript (no hook in the vendored prover) |
| SB-3 control | met algebraically: `s_pre = R + N_pre`; without the precommit dummies the witness-holding distinguisher recomputes `s_pre` exactly, with them it fails at every draw. Not a prover run with blinding off |
| SB-5 | **in part**: three proofs of one witness (expanded tapes, 1,210,768 B, 37,836 blocks of 32 B): salts distinct; no nonzero block shared between two proofs at any position or across positions (0, 0). Keys, dummies, pads are read only through what they mask; stream offsets not observed |
| SB-1 `simulate_b_leaf`, SB-2 replay | **not built**: both need a programmed-transcript prover and per-value tags inside the vendored ZK prover (a vendored change of its own) |

### 19.3 `a_corrupted_commitment_root_is_rejected` (vendored; VENDOR.md change 47)

What it checks: flipping tape byte 0 (the commitment root; this test binds no salt, so byte 0 is
still the root) must fail the circuit at the `layer` path. Traced: the root is observed, so the
flip moves every challenge and query index; with de-duplicated positions (change 34) the tape
then fails to replay (`Not enough data in read buffer`) for 19 of 40 seeds measured. Change 46
moved the default challenger's state (its zero salt is `SALT_BYTES` long), which put the fixed
seed 3 among those. So the test still meant its invariant (the moved root is refused at every
seed) but its path assertion was seed luck. Now: `layer` or `replay` at seed 3, and `layer`
asserted over 16 further seeds whose tape replays (at least one must). `basefold_opening` 10 of 10.

### 19.4 Fan-in 8 (M, untimed: `target/u8`, `uplan target/u8 3 8 8`, log `target/logs/u8-chain.log`)

A defect first: `stamp::Layout::with_pad` placed main's rows of an operation the slot does not
use (IMUL) at `k - 1`, which a stated count of 0 refused, so **no capacity above 1 could be
planned in the uniform layout** (k = 2, 4, 8 all panicked). Fixed in `src/stamp.rs` (main's rows
of such an operation start at 0; k = 1 unchanged: `upad.bin` and `uslot.cs` byte-equal to
`target/u7`'s; `stamp` and `uslot` tests pass). With it, at K0 = A = 8:

| Item | Fan-in 8 | Capacity 1 (19.1) |
|---|---|---|
| Level-0 system, natural | ZERO 32.8 M, AND 33.5 M, BMUL 8.2 M; **2^25 rows**, 66.6 M private words | 2^22 |
| Merge slot (it verifies the 2^25 node) | 192 queries, 39 groups of five; **AND 5,647,778**, 11.2 M words | 3,109,620 AND |
| Merge system, eight slots | **129.8 M private words, over the stated 66.6 M: the one merge shape does not close** | closes |
| Peak footprint of the plan alone | 11.0 GB (heavy slot 9.0 GB) | |

**The tree does not work at fan-in 8**: the merge whole is about twice the level-0 whole, so a
single shape would be padded to 2^27 words, and a 2^25-row node is already above the 12 GiB
heavy-slot limit by 16.11's law (capacity 3 at 2^24 was 10.3 GB). No node proof was attempted.

### 19.5 Specification 0.4.4 for the wallet circuit (list only; not started)

The circuit is at 0.3.2's vectors (`README.md`) and 0.3.4's layout. Statement changes since then
are all in 0.4 (12.6 counted them): SPEC-146 (all 48 bytes of every 48-byte value compared and
bound), SPEC-147 (the 32-byte statement layer, selectors from the digits of `pos`), SPEC-133 (the
binding set at 48 bytes, output length per identifier), SPEC-134 (`TREE_HASH`, T1 or T1b; SHA3-256
nodes retired), SPEC-135 (the transfer hash covers the anchor block hash), SPEC-139 (scheme `0x02`
refused: flag bits), SPEC-140 (`LEAF_RESERVE`, `LEAF_PROOF_FEE`), and 0.3.3's thirteen mode-1
vectors. 0.4.1 to 0.4.4 change no statement: re-pin `vectors/` to 0.4.4 (`statement.json`,
`statement_t1b.json`, `bundle.json`, `transfer.json`, `hash.json` move: `itag`'s derivation moves
`m`). Consequences: the mode-0 circuit goes to 2^18 (12.6), the leaf doubles, the leaf slot gains a
level a tree; 18.5's candidate rows, the wrapper in the Frobenius form and the T1/T1b choice ride on
this move (lead decisions).

## 20. Twentieth agent (2026-11-20): suites at `ed14384`, the wallet circuit at 0.4.5, capacity above 1 on the one merge shape, the programmed transcript

### 20.1 Suites at `ed14384` (`bench/results/tests-20261120-r.txt`; all pass)

| Step | Passed | Failed | Ignored |
|---|---|---|---|
| Vendored (six crates) | 300 | 0 | 3 |
| Own, default build | 105 | 0 | 3 |
| Own, `cat1t,blake3` | 111 | 0 | 7 |
| Own, `cat1t,blake3,johnson` | 108 | 0 | 3 |
| Heavy: `prove_verify` at 256 bits | 19 | 0 | 0 |
| Heavy: `zk_recursion_leaf`, `zk_statistics` (`cat1t,blake3`, then `johnson`) | 2 + 1, 2 + 1 | 0 | 0 |

Run at loads 8 to 21 (untimed; only pass or fail is read).

### 20.2 The wallet circuit at specification 0.4.5 (`src/native04.rs`, `src/statement04.rs`, `src/witness04.rs`)

Confirmed against yugen-spec `228b2f5` (tag spec-0.4.5): `yugen-ref/src/statement.rs` is unchanged
from spec-0.4 to spec-0.4.5, and 0.4.5's `CHANGELOG.md` ("For the circuit teams") states that no
statement changes; `statement_t1b.json` differs from 0.4.4 only in `sig_digest`, `sig_nonce`,
`sig_s2_le16` (the new `itag` moves the transfer bytes, so `m`). So 19.5's list is the whole move.
Built as a **new** statement beside the 0.3.2 one, which the node circuits, the mode-1 circuit
and every artefact still use (they read 36 public words; moving them is not done, 20.6):

- SPEC-133 and SPEC-146: `nkc`, `cm`, `rho`, leaf, node, P1, P3, P9 are 48 bytes (six words),
  compared in all six; `nf` body 128 bytes (`nk || rho || cm`), `cm` body 172. 44 public words.
- SPEC-134, T1: the node is `Hnode_node(l, ...)`, the framed SHAKE256 over `l || 0^11 || c0 || c1 ||
  0^24 || c2 || c3` (232 bytes in, two Keccak-f a level, 48 out). T1b is **not built**.
- SPEC-147: the selectors are derived from the digits of `pos` (shifts of the C2-checked `pos`),
  the form the specification says meets the rule by construction.
- SPEC-135, SPEC-139, SPEC-140: no constraint; PC-1 is the per-scheme form of SPEC-150
  (`witness04::Public::precheck_scheme`).

Vectors re-pinned under `vectors/0.4.5/` (`statement.json`, `statement_t1b.json`,
`prechecks.json`, copied unchanged; hashes in `SOURCE`); `vectors/` keeps 0.3.2 for the old circuit.
`tests/wallet_vectors_04.rs` passes (4 of 4): the native definitions reproduce all 13 valid mode-0
vectors; the 13 prove and verify (plain; zero knowledge for two), and refuse P1 changed in byte 47
and P9 in byte 32; all 97 negative mode-0 vectors are refused (5 by the decoder, 1 by PC-2, 91 by
the constraints); all 23 entries of `prechecks.json` give their verdict.

**The new leaf (M; `bench/results/leaf04-20261120-r.txt`; `cat1t,blake3`, zero knowledge, rate 1/8,
the pin's wrapper layout as `ZkLeaf::setup` uses it, four threads, timed heavy slot, load 6.1):**

| | 0.3.2 | 0.4.5 |
|---|---|---|
| AND / ZERO rows | 112,710 / 18,700 (AND 2^17) | **137,134** / 18,704 (AND **2^18**) |
| Witness / internal words | 1,493 / 129,191 | 1,821 / 153,291 |
| Wrapper | 2^22 mul constraints, private 3,533,465 | 2^22, private 3,533,474 |
| Prove (median of 3) | 0.504 s | 0.485 s |
| Verify | 73.4 ms | 83.4 ms |
| Proof | 761,424 B | 763,120 B |
| Peak footprint | 1.35 GB | 1.45 GB |

So the AND count crosses 2^17 to 2^18 (12.6's prediction), but **the leaf does not double**: the
zero-knowledge wrapper, at 2^22 in both, dominates the proof, and the inner trace's extra round
adds 1,696 bytes and about 10 ms of verification. (In the `zk` mode of `leafbench`, committed
derivation, both leaves exceed 12 GiB; not the production layout.)

**N = 1,500 with the new leaf.** The leaf proof is the wallet's and outside the node cost. The
node cost of 19.1 changes only through the leaf slot (the verifier of a 0.4 leaf inside the
level-0 node): one more sumcheck round and eight more public words a leaf. Not built (20.6), so
the level-0 figure is E: at most a few percent above 19.1's 6.74 core-seconds a slot. With the
claim count settled at 669 (20.3 c) the restatement is:

| Part | Core-seconds | Mark |
|---|---|---|
| Level 0: 1,500 slots at 6.74 (0.3.2 leaf slot) | 10,110 | M (19.1); the 0.4 leaf slot E, not above 3% more |
| Levels above: 501 child slots at 5.43 to 5.84 | 2,720 to 2,930 | M at capacity 1 (19.1) |
| Batching: 669 claims at 2.07 to 3.34 | 1,380 to 2,230 | E from M |
| **Total** | **14,210 to 15,270 (up to about 15,570 with the 3%)** | |

### 20.3 Capacity above 1 on the one merge shape: it does not close (M, untimed plans; `bench/results/kplan-20261120-r.txt`)

`uplan` at `ed14384` plus this section (stamp fix of 19.4 included), K0 = A = k, both node rates.
Every plan stops at the assertion of `stamp::Layout::with_pad` (the merge whole over the level-0
whole's stated rows) before any node proof; peaks 4.3 to 6.1 GB.

| k | Rate | Level-0 whole: AND (stated) | Merge slot AND | Merge whole AND (k slots + main) | Closes |
|---|---|---|---|---|---|
| 2 | 1/8 | 8,166,264 (2^23) | 5,612,120 | 11.6 M | no: rows (`stamp.rs:208`) |
| 2 | 1/4 | 8,166,264 (2^23) | 3,642,020 | 7.6 M | no: private words (`stamp.rs:205`; 2 x 7.22 M slot words and main over the stated 15.99 M) |
| 3 | 1/8 | 12,385,741 (2^24) | 5,588,999 | 17.2 M | no: private words |
| 3 | 1/4 | 12,385,741 (2^24) | 6,669,755 | 20.4 M | no: private words |
| 4 | 1/8 | 16,606,186 (2^24) | 5,588,999 | 22.9 M | no: private words |
| 4 | 1/4 | 16,606,186 (2^24) | 6,669,755 | 27.2 M | no: private words |

The reason (every plan but k = 2 at 1/8 fails first on private words, which are counted before rows): one merge slot (5.6 to 6.7 M AND, 6.2 to 11.1 M words: it verifies a 2^23 to 2^24 node at 192 or 235
queries) is larger than one leaf slot (about 4.2 M AND), so `A` merge slots never fit in the system
of `K0 = A` leaf slots. Only capacity 1 closes (merge slot 3.1 M AND against a 2^22 system). On
the lead's gate (design study `design-tree-shape.md` 7f70222; referee `tree-shape-referee.md`
d529380):

- (a) **A capacity-4 level-0 node with arity-4 merges does not fit the one merge shape, and does
  not fit 12 GiB in any shape**: an arity-4 merge of 2^24 nodes is at least 22.9 M AND, a 2^25
  system, and 2^24 at capacity 3 already took 10.3 GB (16.11). It stops at capacity 1 on the one
  merge shape. With two shapes (a merge shape apart from level 0, as before section 17) the
  largest merge under 2^24 is arity 2 (11.2 to 13.3 M AND); arity 3 is at 16.8 to 20.0 M, over.
  Levels 4 and 5 were not reached, so whether the shape closes there as claims grow is not shown.
- Capacity 6 at level 0 (S 6 / M 4): about 24.9 M AND, 2^25: **no**. Fan-in 6 or 7: **no** (fan-in
  8 fails, 19.4, and 6 or 7 are above the 2^24 limit by the same arithmetic: 6 x 5.6 M = 33.6 M).
- (b) The level-5 carried claims against the row's `k_q`: not measured (no level-4 or level-5
  node exists on this shape); open.
- (c) **669 is right, 659 was this repository's error** (17.6 and 19.1, `parameters.md` 3836 and
  4106): a node at level `l` carries `l` claims of its children (measured: 3 at level 3, 19.1's
  6.21/3), nothing caps the count, so 375 + 2 x 94 + 3 x 24 + 4 x 6 + 5 x 2 = 669 (13.6's sum);
  659 put levels 3 to 5 at 3. The 501 child slots of the referee are right too (the root is no
  child). Batching above is restated with 669.

**D-6 for a depth-5 root (E):** 19.1's level-3 root was 43.1 ms own wiring plus 100.9 ms for three
carried claims (load 6.9; 61.5 ms at the lower load of 17.6). At about 20 to 34 ms a claim, five
claims give about 145 to 215 ms; measured at load under 5 (20.5): 22.4 ms a claim, **about 146 ms**.

### 20.4 The programmed transcript (VENDOR.md change 48; `tests/zk_programmed.rs`, 2 of 2 pass)

`binius_transcript::fiat_shamir::programmed::ProgrammedChallenger` behind the feature
`programmed-transcript` (this package's feature of the same name, enabled only through the self
dev-dependency, so a production build lacks it): challenges are the SHAKE256 stream of a seed, and
a shared ledger keeps every observed and sampled byte in order. Shown at the toy statement and the
0.4 wallet leaf (default build): the real zero-knowledge prover and the unmodified verifier agree
under one seed (toy 262,384 B, 168 ledger events; leaf 290,416 B, 254 events), another seed and the
spBCS verifier refuse; the challenges are the same for two witnesses (the property a simulator
needs); the prover's and verifier's ledgers are equal, so every prover message is a ledger event a
test can tag. **SB-1 (`simulate_b_leaf`, witness-free) and SB-2 (determined-value replay, tagging
each event with a row of 5.2.2) are not built**: they need the simulator itself, which writes the
prover's messages from Sim-B's equations; the hook is in place for both.

### 20.5 D-6 at a load under 5 (M; `bench/results/u-timed-20261120-r.txt`)

Level-3 root of `target/u7` (capacity 1, rate 1/8, framing 3), four threads, timed heavy slot,
1-minute load **4.76** at the start: **100.8 ms** best of five (100.8 to 106.5) = reduction 1.5 +
own wiring 29.4 + opening 2.6 + carried wiring claims 67.3 (22.4 ms a claim); proof 648,176 B;
peak 5.2 GB; every refusal holds. 19.1's 151.6 ms was the load. **Depth-5 root (E from this):**
29.4 + 1.5 + 2.6 + 5 x 22.4 = **about 146 ms**, on two shapes of 17.7 M and 20.6 M terms (the
merge shape's terms grow with the carried claims; not measured above level 3).

### 20.6 Not done

The node circuits, the bundle statement, the mode-1 circuit and the artefacts on the 0.4 statement
(44 public words, the 0.4 leaf slot); T1b; the 0.4 leaf slot's measured cost; SB-1, SB-2; (b) above.
## 21. Twenty-first agent (2026-11-20): the virtual binary tree (design option (d)), P1 to P4, the arity-2 node, option (c) priced, the critical path

Inputs: `yugen-proofs/docs/design-b-aggregation.md` (option (d) with (c)), its referee
`b-aggregation-referee.md` (section 1, conditions 1 to 9), `decision-tree-shape.md` (4 / 4 / 5,
pending the lead architect's sign-off). Decision (lead agent): B proves each published merge of up
to four children, and each sub-bundle of up to four leaves, as two **internal** nodes of arity 2
and one **top** node; the published statement (`bstmt`, the six cells, specification section 15.3)
is unchanged and is computed by the top node exactly as section 15.3 states. Code:
`src/bvirt.rs` (statement parts), `tests/bvirt.rs` (P1 to P4 refusals),
`examples/recbench.rs` (`RECBENCH_PAD_LOG`, the one shape at a stated size).

### 21.1 Specification of P1 to P4 (referee section 1, condition 3)

**Node kinds.** B's tree has three kinds of node proof, each under its own verifying key and so
its own statement identifier (`uroot::statement_id`: the circuit name, then the key digest):

| Kind `f` | Node | Key | Its public digest word block (4 words) |
|---|---|---|---|
| 0 | published level 0 (a sub-bundle; a top-0 node when level 0 is virtual) | `K0` | `D`, the published digest |
| 1 | published merge (a top node) | `KM` | `D`, the published digest |
| 2 | internal node (arity 2) | `KI` | `E`, the internal commitment |

All three keep the one public layout of section 17.1 with `KI` added to the head
(`[D or E | K0 | KM | KI | f0 | fM | claims]`, 18 head words instead of 14).

**Internal node over two published children** (`bvirt::internal_statement`). Witness: the cells
`(depth_j, count_j, content_j, attr_j, proofs_j)` of its children `j = 1, 2` and its count
`k_I` (1 or 2). It

- (P1) recomputes `D_j = H_bundle-node(depth_j || auth_mode || LE16(count_j) || content_j ||
  attr_j || LE32(proofs_j))` from the cells and asserts slot `j`'s digest words equal to `D_j`, so
  the child proof in slot `j` is a proof for the digest of exactly those cells (BC-3, spec
  `yugen-protocol.md` 3293 to 3301); applies BC-3's bounds (`depth_j <= 2` at 0.3.2,
  `proofs_j < 2^17`);
- (P1) exports the cells, bound: its public word block is
  `E = H_int(0x01 || LE16(k_I) || cells_1 || cells_2)`, each child's cells as
  `depth (1 B) || LE16(count) || content || attr || LE32(proofs)` (71 bytes), a position past
  `k_I` as 71 zero bytes; `H_int` is the framed SHAKE256 of section 15.3 under a B-private
  identifier (`bvirt::INTERNAL = 0xbf`, never in a published statement; its reservation in the
  registry is the specification edit of referee condition 4).

  This is the referee's "export the cells" in committed form: the cells are not public words
  beside an unbound `D_j` but the preimage of the public `E`, which the top node recomputes from
  its own cell wires. A false `proofs` or `depth` cell at the top changes `E` (refused, test
  `p1_top_refuses_passed_cells_inconsistent_with_the_internal_proof`). Given up: the cells are
  bound by the collision resistance of `H_int` (the H-BIND assumption the tree lemma already
  makes of the published digests), not by equality of words. Kept: the four-word digest block,
  so one slot circuit verifies every kind on one shape (21.2); exporting 22 words of cells would
  give the internal kind its own public length and so its own slot circuit and shape.

**Top node over two internal nodes** (`bvirt::top_statement`). Witness: four children's cells
(`halves[h][j]`, internal node `h`'s two), `k_L`, `k_R` and the published count `k`. It

- (P2) computes `E_h` from the cell wires `halves[h]` and asserts it equal to slot `h`'s digest
  words (the internal proof's public `E`), and feeds **the same cell wires** to
  `bundle::merge_statement`, which recomputes `D_1 .. D_4` from them and hashes
  `H_bundle-node(depth || auth_mode || LE16(k) || Hvar_bundle-kids(D_1 || .. || D_k) || 0^32 ||
  LE32(1 + sum proofs_c))` as section 15.3 (3268) states. No word is copied between the hash
  input and the slot input; reordering children between the slots and the hash, or swapping the
  internal proofs across the slots, is refused (`p2_top_hash_input_is_the_slot_public_input`).
- (P3) accepts kind 2 only, under `KI` (`bvirt::slot_kind` with `Accept::Internal`); an internal
  node's and every published node's slots accept kinds 0 and 1 only, under `K0` / `KM`
  (`Accept::Published`). A flag outside its set has no satisfying assignment; an internal proof
  claimed as kind 0 or 1 fails the identifier (its key is `KI`), and the reverse
  (`p3_a_slot_accepts_its_own_kinds_only`).
- (P4) `1 <= k <= 4`; the split is canonical, `k_L = min(k, 2)`, `k_R = k - k_L` (asserted:
  `k_L` in {1, 2}, `k_R` in {0, 1, 2}, `k_R > 0` forces `k_L = 2`), so one published node has one
  B composition (the lemma's node bound by shape, below); with `k_R = 0` the right slot is not
  compared (it repeats the left proof, as unused slots do today); the top writes `LE16(k)` of the
  real children; an internal node of 0 or 3 children is refused, and its unused position's
  cells are zeros in `E` (`p4_counts_below_four_and_the_canonical_split`).

**Level 0** (`bvirt::internal0_statement`, `top0_statement`): the same with leaf `pi` digests in
place of cells (`E0 = H_int(0x00 || LE16(n_I) || lpi_1 || lpi_2)`, PC-1 and PC-2 at the internal
node, the published level-0 digest with `proofs = 1 + n` at the top). Built as statement parts;
the refusal tests above are written for the merge pair (the level-0 pair shares `split` and the
commitment form; its own tests are not written).

**Level-0 internal key (internal-node referee condition 4, `b-internal-node-referee.md`, applied
in section 22).** The internal-0 node verifies leaf proofs, so its circuit is not the internal
node's: it has its own key `KI0`, and a top-0 node's slots accept that kind only, under `KI0`
(a fourth kind, `f = 3`, in the same `slot_kind` form). The proof count below counts nodes, not
keys, and is unchanged by the fourth key: per virtual sub-bundle one top-0 and at most two
internal-0 nodes, each under its own key.

**What the lemma needs (referee condition 2, for its maintainers):** B's reached nodes are bounded by
shape and kind, not by the `proofs` cell: per published merge exactly one top and at most two
internal nodes, per published sub-bundle (if virtual) one top-0 and at most two internal-0
nodes; termination by kind (internal below its top) then published depth. At most `4,096 +
3 x 1,024 + 3 x 341 = 8,191` B proofs for the 4 / 4 / 5 shape (C, the referee's count).
Guests owed to C2: the internal node, the top node, `slot_kind` with the third kind.

**Statement-part sizes (M, `tests/bvirt.rs`):** internal statement AND 2,373 / ZERO 19 / BMUL 8;
top statement AND 6,579 / ZERO 33 / BMUL 22 (the published merge statement over four children
included). Against a merge main of 357,255 AND (a = 2) both are under 2%.

### 21.2 The arity-2 node on one shape (M, untimed; `bench/results/v4-chain-20261120-s.txt`, `v2-chain-20261120-s.txt`)

Built with the existing uniform chain (`uplan`, `unode0`, `uwit`, `unode`, `ufinal`), K0 = 1, A = 2,
the stated sizes forced by `RECBENCH_PAD_LOG` (rows, BMUL rows, private words as powers of two) so
that the level-0 node and the arity-2 merge share one shape at the merge's fixed point. The merge
main stands for both the internal and the top node (their statement parts, 21.1, add at most 6,579
AND, under 2% of main and under 0.1% of the system; the third key adds 4 public words). Leaf
proofs and leaf slot from `target/u7`.

| Rate | Stated shape | Merge slot | Arity-2 system (natural) | Closes | Peak (node prove) |
|---|---|---|---|---|---|
| 1/8 (192 q) | rows 2^24, 2^25 words | 5,588,999 AND, 11.0 M words | AND 14,334,862, 28.3 M words | **yes** (sizes) | **14.3 GB: killed over 12 GiB** at the level-1 prove (level-0 at this shape 11.8 GiB) |
| 1/4 (235 q) | rows 2^23, 2^24 words | 3,644,342 AND, 7.1 M words | AND 8,189,627 (2.4% spare), 16.0 M words | **yes** | level 1: 9.7 GiB; level 2: **12.35 GiB** (at the slot's limit, not killed) |

At 1/4 a chain to a verified **level-2 root** exists (`wt/s045/target/v4`): levels 1 (children of
kind 0) and 2 (kind 1) proven, every refusal of `unode`, `uwit` and `ufinal` holds. Proof 774,352 B.
Untimed figures (load 9 to 14, three threads; void as timings, kept only as orders): node prove about
5 s wall / 10.7 core-seconds, level-0 3.4 s; `ufinal` level 1 about 122 ms (own wiring 55, one
carried claim 61), level 2 about 205 ms (own 61, two carried claims 137). **Timed runs at a load under 8
were not possible during this agent's run (not measured).**

So: the arity-2 node fits 2^24 at both rates, and 12 GiB only at rate 1/4, at the edge. At 1/8 it
needs a larger host (about 14.5 GB, M). The 1/4 row (235 queries) is the node row of 17.8; its
certification state is the calculator's.

### 21.3 Option (c): priced, not built

The calculator (`yugen-proofs/soundness`, revision 10.2, profile cat 1; script
`bench/kq-option-c-20261120-s.py`): the B node row at 192 queries, 1/8, has k_q 40,416 (E), need
158.590, 159.374 bits from queries, margin +0.784, guard 0.1375 (named extra 1,152).

| Added k_q a node | Need | Margin | Certified (estimated k_q, guard) |
|---|---|---|---|
| 0 | 158.590 | +0.784 | yes |
| 480 | 158.607 | +0.767 | yes |
| 2,000 | 158.660 | +0.714 | yes |
| 10,000 | 158.909 | +0.465 | yes |
| 20,000 | 159.170 | +0.204 | yes |
| **22,850** | | +0.1375 | **the limit with the guard** |
| 29,176 | | 0 | the limit with a reported k_q |

In-node discharge adds, per node, the transcript of one batching sumcheck per discharged shape (about
70 variables, `ufinal`'s shapes, so about 70 rounds plus binding: E about 100 hash queries a shape,
a few hundred a node). That is two orders under the 22,850 limit: **no re-certification** at
192 queries (E; T-1 must report the built verifier's k_q before adoption, referee condition 7).

Cost, not soundness, is what stops it: discharging a carried claim means evaluating a node shape's
wiring (17.7 M and 21.5 M terms, `ufinal` above) inside the node, or batching it into the node's own
wiring claim of the same shape. The first is a circuit larger than the 2^23 node itself (not
feasible); the second needs the child's shape and the node's shape to be the same family with one
point (one shape, as 21.2 now has), reducing the child's carried claim and the node's own claim to
one claim by one more sumcheck over 70 variables (E about 1 to 3% of a node's main). That form is
not built; it is the next item. Without it the root carries one claim per virtual level (21.2:
+61 to +69 ms a claim, untimed), so D-6 at 11 to 12 virtual levels is about 0.7 to 0.9 s (E), far
over 100 ms.

### 21.4 Critical path for N = 1,500 (E; not measured)

4 / 4 / 5 with virtual merges and level 0: published depth 5 (375, 94, 24, 6, 2, 1 nodes), B
sequential steps: level 0 (internal-0, top-0) then five merges of two steps: **12** node proofs
(11 with a capacity-4 level 0, not buildable here). Each step is a slot witness of the child (the
`uwit` step, about 7 to 20 s untimed with set-up; the witness itself under 0.1 s) and a node proof
(5 s wall, untimed, three threads at load 10). With set-up amortised (keys and shapes built once a
process) a step is about 5 to 6 s; 12 steps about **60 to 72 s**, plus the root's batching. So E2's
60 s is met at best at the edge and only if each step runs on its own host with all cores; at the
untimed figures it is missed. A timed run is the next measurement (`v4` chain, `bench/u-timed-20261120-p.sh`
with `DIR=wt/s045/target/v4 RATE=2`).

### 21.5 Not done

Task 5 (node circuits, bundle statement, mode-1 circuit on the 0.4 leaf, 44 words): not started.
The internal and top statements wired into `NodeMain` (a `Statement::Internal` / `Top`, the 18-word
head with `KI`, `slot_kind` in `uroot::record`): specified and tested as statement parts only. The
level-0 pair's own refusal tests. Option (c) built. Every timing of 21.2 at low load.

## 22. Twenty-second agent (2026-11-20): internal and top nodes in `NodeMain`, the internal-node referee's conditions

Inputs: section 21; `yugen-proofs/docs/b-internal-node-referee.md` (cd15562), conditions 2, 4,
5, 6 (1 and 3 are the lead agent's). Code: `src/node.rs`, `src/uroot.rs`, `src/bvirt.rs`,
`src/bundle.rs`; tests `tests/uslot.rs` (`virtual_tree`, the recorded internal slot),
`tests/uroot.rs`, `tests/bvirt.rs` (count range, `level0`).

**The head.** The uniform layout is now `[D or E | K0 | KM | KI | f0 | fM | fI | claims]`,
**19** head words (section 21.1 said 18: it had no flag for the third wiring place). A node
carries **seven** claims: the leaf's four and one wiring place per node circuit (level 0,
merge or top, internal); an internal child's own wiring claim has its own place, flagged `fI`.
Each slot's kind enters the batching as three 0/1 indicators (`f == 0, 1, 2`) instead of `f`
and `1 + f`, so a third kind needs no field arithmetic on `f`. Given up: 5 more public words a
node and one more batched group (one more parallel-round group, same variables).

**`NodeMain`.** `Statement::Internal` (two uniform slots, `bvirt::internal_statement`; P1's
slot-to-digest equalities `child[j].D[i]` are in the node circuit; public block `E`) and
`Statement::Top` (two uniform slots; `bvirt::top_statement` with the slots' public block words
as `slot_e`, P2 in the node circuit; public block `D`). `uniform_head` (every node with uniform
slots): every child states the node's `K0`; a child of kind 1 or 2 its `KM` and `KI` (condition
5: head keys equal parent to child; the root's three are compared with the real keys by
`uroot::check_root`, `RootRule::key_i`); P3 in main as well as in the slot: an internal node's
or published merge's slot of kind 2 is refused (`child[c] is published`), a top node's slot of
any kind but 2 is refused (`child[c] is internal`). `uroot::record_for(.., Accept::Internal)`
records the top's slot, whose identifier takes `KI`.

**Condition 2.** `count_c < 2^16` asserted in `internal_statement` and `merge_statement`
(test `c2_a_count_cell_over_16_bits_is_refused`: bit 16 and bit 40 refused in both).

**Tests (all pass, M):** `virtual_tree::a_merge_of_four_sub_bundles_through_internal_and_top_nodes_to_a_root`:
for k = 1 to 4, level-0 children through two internal mains and a top main (witnesses and
constraint systems at a small shape, synthetic true claims, **no proofs**): the top states the
published digest of section 15.3, keys `K0/KM/KI`, flags `f0 = 1, fM = 0, fI = 1`, and every
flagged claim holds. `p3_in_main_..`, `head_keys_are_equal_parent_to_child` (a foreign `KI`,
`KM` or `K0` word refused at the top; a merge child's foreign `KI` refused at the internal node;
a false `fI` refused), `recorded::the_recorded_internal_slot_refuses_a_foreign_ki` (the recorded
top slot at a small system: honest kind 2 under `KI` holds; a proof under a foreign `KI`, flags
0, 1, 3, and a level-0 child refused), `uroot` root tests for `KI` and `fI`, and the level-0
pair (condition 6): top-0 states the published level-0 digest for n = 1 to 4; swapped
commitments, a foreign leaf digest or host record, a false n, a non-canonical split, n = 0 and 5
refused; internal-0 refuses PC-1, PC-2, n = 0 and 3, a false `E`. Existing suites (`node_main`,
`pbatch`, `referee_conditions`, `uroot`, `uslot`, `bvirt`) pass. Sizes (small shape, M): internal
main AND 37,854, top main AND 42,060, 123 public words.

**Not done.** The level-0 pair in `NodeMain` (internal-0 with leaf slots under `KI0`, top-0 with
`f = 3` slots): statement parts and tests only. A chain of **real proofs** over a small published
tree (needs keys of four circuits at one shape, about 10 to 12 GiB a prove, section 21.2; the
machine stood at load 9 to 11): not run; recbench `unode`/`ufinal` still build the two-kind chain
(their `RootRule` states `KI` zero, no internal place). Option (c), the N = 1,500 critical path
timed at low load, D-6, and the 0.4 leaf (tasks 2 to 4): not started. Every chain under
`target/` built before this section (`v4`, `u7`) has the 14-word head and is void for the new
layout.

## 23. Twenty-third agent (2026-11-20): the level-0 pair in `NodeMain`, the 24-word head

Inputs: section 22's stop note; `b-internal-node-referee.md` condition 4 (`KI0`). Code:
`src/node.rs`, `src/bvirt.rs`, `src/uroot.rs`; tests `tests/uslot.rs` (`virtual_tree::level0_pair`),
`tests/uroot.rs`.

**The head.** `[D or E | K0 | KM | KI | KI0 | f0 | fM | fI | fI0 | claims]`, **24** words; a node
carries **eight** claims (the leaf's four, one wiring place per node circuit: top-0 (level 0),
top (merge), internal, internal-0). `KI0` is stated by every uniform node as `K0` is (both keys
belong to circuits that verify no node of the tree above them, so neither is circular) and is
compared parent to child for **every** kind, so a top-0's `KI0` reaches the root's key compare
(`RootRule::key_i0`); `KM` and `KI` are compared for kinds 1 and 2 only. Kind indicators are four
(`f == 0..3`). Given up: 5 more public words a node and one more batched group.

**`NodeMain`.** `Statement::Internal0` (`NodeMain::build_internal0`: two leaf slots,
`bvirt::internal0_statement`, PC-1 and PC-2, public block `E0`; `KM`, `KI`, flags and places
zeros, `K0` and `KI0` free words) and `Statement::Top0` (two uniform slots refused unless kind 3,
`child[c] is internal-0`; `bvirt::top0_statement` with the slots' `E0` words; public block the
published level-0 digest). `bvirt::Accept::Internal0` / `slot_kind` take kind 3 under `KI0`;
`USlot::fill` reads `KI0` for f = 3. An internal or published node refuses kinds 2 and 3.

**Tests (pass, M):** `top0_over_internal0_states_the_published_level0_digest` (n = 1 to 4, real
leaf words with true leaf claims, the digest is `sub_bundle_digest_of_lpis`, flags
`(f0, fM, fI, fI0) = (0, 0, 0, 1)`, place 7 true; PC-1, PC-2 refused);
`top0_refuses_other_kinds_foreign_keys_and_swapped_halves` (kinds 0, 1, 2; foreign `KI0`, `K0`;
swapped halves; a foreign leaf digest; a false n; a false `fI0`; a foreign host record states
another digest); `internal_refuses_an_internal0_child`; `uroot`:
`the_internal0_slot_kind_takes_ki0_only`, `a_root_under_a_foreign_internal0_key_..`. Sizes
(small shape, M): internal-0 main AND 28,543, top-0 main AND 40,880, internal 40,263, top
44,467, 140 public words.

**Not done.** recbench `unode`/`ufinal` still build the two-kind chain (compiles; `RootRule` states
`KI = KI0 = 0`, no internal or internal-0 place); every chain under `target/` is void for the
24-word head. Option (c) (the folding sumcheck): not built, so its k_q is not computed (21.3's
estimate stands: a few hundred k_q a node, under the 22,850 room). The real-proof chain over a
small published tree: not run (load 6 to 11 throughout; four circuits' keys at one shape about
10 to 12 GiB a prove, 21.2). No timings.

**Full suite (`cargo test --release`, nice 19, 3 threads, load 10 to 11):** 37 test binaries,
**130 passed, 0 failed, 3 ignored**.

## 24. Twenty-fourth agent (2026-11-20): option (c) on the one shape (the stacked wiring claim), the virtual-tree chain made ready

Inputs: sections 21 to 23. Code: `src/fold.rs`, `tests/fold.rs`, `examples/recbench.rs`
(`vplan`, `vstep`, `vfinal`), `bench/v-tree-20261120-s.sh`, `bench/kq-option-c-20261120-s.py`
(section 21.3; re-run below).

### 24.1 Option (c): the folding step

**Construction.** The four node circuits (top-0, top, internal, internal-0: kinds `f = 0..3`) have
one shape, so their wiring polynomials `W_f` have the same `n` variables. `W*(x, s) = sum_k eq(s,
k) W_k(x)` over two more variables (bit vector index `i | k << n`) is one multilinear polynomial,
and at a Boolean `s = f` it is `W_f`. So the child proof's own claim `W_f(r) = v` is the claim
`W*(r, bits(f)) = v` (only a longer point), a child's carried claim is already on `W*`, and the
node's existing batching step (`pbatch`, P-sh) reduces all of them, one group of `n + 2`
variables, to **one** claim `W*(r', s') = v'` that the node carries. No new sumcheck: the four
wiring groups of `n` variables become one of `n + 2`. In circuit the selector bits come from the
0/1 kind indicators the node already has: `s_0 = [f = 1] + [f = 3]`, `s_1 = [f = 2] + [f = 3]`. A
child without a carried claim (internal-0) enters under flag 0. The final verifier discharges the
one claim as `sum_k eq(s', k) W_k(r')`: each kind's wiring once, at one point, at any depth.
Provenance: batching sumcheck as `src/batch.rs` cites it; stacking same-length vectors under
selector variables is folklore (no paper read, none cited); its use here is Original (the Ycash
developers, 2026). Given up: none in soundness (an exact identity at Boolean `s`); two more
batching rounds a node.

**Tests (`tests/fold.rs`, M, all pass):** the stacked polynomial is each kind at its selector and
the discharge equals it at random points; a claim lifted under another kind is false; a binary
chain eight levels deep (internal-0 under top-0, then internal and top alternating) keeps **one**
true claim of `n + 2` variables at every depth; refusals natively: a false carried claim, a false
own claim, a true own claim under another kind (each slot); in circuit (the step recorded on the
builder channel with the selectors made from indicator wires, the replay on the filler): satisfied
by true claims (also the level-0 fold with flag-0 places), unsatisfied for a false carried claim,
a false own claim and a false kind. A false claim under flag 0 does not enter (it is no claim; the
flag is a public word the kind rules fix).

**Done since (24.4):** `NodeMain` carries the one `W*` place and one carried flag `fW`.

### 24.2 `k_q` with option (c) (calculator `yugen-proofs/soundness`, profile cat 1, node row 192 queries, 1/8)

The step adds `2` verifier messages a node (`n_max` from 68 to 70 at the merge's 68 wiring
variables, section T-1 table: messages `n_max + 2`), so `2 N_msg` rises by 4; the prover sends
`3 (2 x 68 + 1) - 4 = 407` fewer elements. The in-node transcript is the node prover's witness,
not a query of any proof's verifier (`docs/t1-hash-queries.md`), so the row's own `k_q` is
unchanged; counted anyway (as 21.3 did):

| Added `k_q` | `k_q` | Need | Margin | Certified (guard 0.1375) |
|---|---|---|---|---|
| 0 | 40,416 | 158.5904 | +0.7840 | yes |
| 4 (two messages) | **40,420** | 158.5905 | **+0.7839** | yes |
| 148 (the whole folded group's transcript, `2 x 72 + 4`) | 40,564 | 158.5957 | +0.7787 | yes |

Room left: about 22,850 `k_q` (21.3). No re-certification.

### 24.3 recbench on the 24-word head (ready, not run)

`vplan <dir> <rate>`: the four mains (`NodeMain::build(Top0 | Top | Internal)`, `build_internal0`),
the wiring-variable fixed point on the internal-0 system (`RECBENCH_PAD_LOG` as `uplan`), the three
uniform slots recorded with `Accept::Internal0 / Internal / Published` until the constant table
closes, all four systems asserted to give a verifier the same inputs; writes `vpad.bin`,
`vslot-{t0,t,i}.*`, prints `K0, KM, KI, KI0`. Every main holds all four real keys (`VCtx`).
`vstep <dir> <rate> <n> <k> <step>` (steps `i0L`, `i0R` if n > 2, `t0`, `iL`, `iR` if k > 2, `t`):
a published merge of `k` copies of a sub-bundle of `n` leaves (`n` up to the leaf witness files,
PC-2); each uniform slot's witness filled on the child proof (and refused under another kind), the
wiring families of the places in use, the top-0 / top digests asserted against the published
ones, then proved. `vfinal <dir> <rate> <n> <k>`: the root `v-t` with `RootRule` holding the four
real keys and all four wiring places (KI and KI0 no longer zero), best of five, then refusals
(digest, each key word, `fI`, a claim word, the three other identifiers). Driver
`bench/v-tree-20261120-s.sh` (heavy slot, nice 19, three threads; `DIR=target/v4 RATE=2 N=2 K=2`:
four proofs). Compiles; **not run**: the 1-minute load stood at 6 to 8 throughout (rule: under 5).
Task 3 (prove time per kind, peak, D-6): not measured.

**Void data deleted:** `target/v4` node files of the 14-word head (`ug*`, `unode0`, `uslot*`,
`upad.bin`); its leaf slot and witnesses are kept (inputs of `vplan`).

### 24.4 The one folded place in `NodeMain` (fold referee `yugen-proofs/docs/b-fold-referee.md`, 70b0be0)

**Code (commit after `03d5c6c`).** `src/node.rs`: head of 21 words `D | K0 | KM | KI | KI0 | fW`
(`UNIFORM_HEAD` 21, `UNIFORM_FW` 20; `fM`, `fI`, `fI0`, `UNIFORM_FLAGS` gone); `Uniform::groups` =
the leaf's four + `folded()` (`n_wiring + 2` variables); `group_claims` puts each slot's carried
`W*` claim under the child's `fW` and the child proof's own claim lifted by `fold::lift` from the
kind indicators; slot flags bound `[fW, [f=0..3]]`. `src/uroot.rs::check_root` discharges the one
claim by `fold::evaluate` (a kind whose evaluator the rule lacks refuses unless `eq(s, k) = 0`).
`src/fold.rs::stacked_shape`: `W*` as a phased shape (the selector bits are two more row bits; each
kind's parts keep their terms, copies' row block raised by `k`), so the phased prover and
`Shape::evaluate` read `W*` unchanged. recbench: `vstep` builds the stacked family, `vfinal`
checks `W* = sum_k eq(s, k) W_k` at a random point before timing, prints `fW`; `vplan` prints
each kind's wiring variables (asserted equal) and the measured batching schedule; the slot's
public words are cut to main's linked count (a leaf slot's public segment is padded).
`unode`/`ufinal` (the two-kind chain) are retired (panic with a pointer to `v*`).

**Referee conditions.** (1) one `n_wiring` for all four kinds, measured by `vplan` (pin build,
`RECBENCH_PAD_LOG=24,22,25`): t0, t, i, i0 all **72**; padding rule: every kind's system is padded
to the same stated rows (powers of two) and private words and one constant table, so `W_k` is zero
on the rows and words beyond its own wiring. (2) selector from the `node.rs` `icmp_eq`/`select`
indicators (no new witness wires), asserted one-hot in main (`child[c] kind is one-hot`); `f` is
bound to the child's key by the slot's kind subcircuit (P3, internal-node condition 5); the
carried flag is fixed by the kind rules: `child.fW = 1 + [f = 3]` (0 only for an internal-0 child;
in the level-0 chain's `Statement::Merge`, `fW = [f = 1]`), and a node with uniform slots states
`fW = 1`. (3) per-node batching error of the folded group `((m - 1) + 2(n + 2))/2^128` with
`m = 4` claims (2 slots x carried + own) and `n + 2 = 74` (measured): `151/2^128 ~ 2^-120.8`; over
at most `N + 16 = 1,516` nodes: `228,916/2^128 ~ 2^-110.2` (**an illustration only**: the soundness count
is over B's 8,193 nodes at 4/4/5, and the batching term is grindable through Fiat-Shamir, so it is counted per
query in `yugen-proofs/docs/lemma-tree-extraction.md`, not as a plain statistical sum; referee R4-2, R4-4).
**Batching challenge field:** `src/pbatch.rs:269` (`alpha`; the round and `mu` draws after it) samples
`binius_verifier::config::B128` (`src/pbatch.rs:66`) = `ChallengeField`
(`vendor/binius64/crates/verifier/src/config.rs:14`): default build `Ghash128b`, 128 bits
(`vendor/binius64/crates/field/src/arch/arch_optimal.rs:38`); `cat1` / `cat1t,blake3` (`binius-field/challenge256`,
`Cargo.toml:58`, `:61`) `GhashSq256b`, 256 bits (`arch_optimal.rs:35`). The `/2^128` above is the 128-bit field.
Since `0613c6c` the fold requires the 256-bit field (lemma rev 5): `src/fold.rs::require_challenge256`; a
uniform node panics at construction (`src/node.rs` `build_uniform`) and `uroot::check_root` refuses in any other
build (`tests/fold_field.rs`); `tests/uslot.rs`, `tests/uroot.rs` run only with `cat1`. (4) the lemma: the lead's. (5) measured on the one-place
`NodeMain` (`vplan`, top main): 5 groups of `[57, 29, 28, 36, 74]` variables, `n_max` 74, `mu`
drawn, 76 verifier messages, 459 prover elements; folded group 148 round coefficients + 1 final.
At `n_wiring` 72 (not 68) the conservative count is `2 x 74 + 4 = 152`: **k_q 40,568, margin
+0.7786, certified** (guard 0.1375; calculator `yugen-proofs/soundness`, profile cat 1). The
section's 40,564 (+0.7787) stands as the 68-variable figure. (6) tests:
`tests/uslot.rs::a_kind_word_outside_the_four_kinds_is_unsatisfiable_in_the_node`, `rtb4` (false
`fW`, a merge child dropping its claim, a level-0 child raising one);
`tests/fold.rs::an_adversarial_fold_passes_the_step_with_a_false_child_claim_and_the_root_refuses_it`
(zero messages, the stated final value solved from the replayed transcript: the step is satisfied,
the exported `W*` claim is false, `fold::holds` refuses); the honest-prover cases renamed
(`an_honest_prover_cannot_complete_a_fold_of_a_false_child_claim`); `tests/uroot.rs` on the one
place (`the_folded_claim_reads_the_kind_its_selector_names`). All tests pass in the pin build
(release, every test target) and `uslot`, `uroot`, `fold` in `cat1t,blake3`.

**Task 2 (small real chain, N = 2, K = 2, rate 1/4): not measured.** Found: (a) the bench data in
`target/v4` (leaf slot witnesses) are of the category 1 build: recbench must be built with
`--features cat1t,blake3` (section 11.5 trap; the pin build stops at main's slot word count);
(b) the stated pad `23,22,24` is too small for the nodes with uniform slots: the slot alone is
`[1.17M, 4.60M, 0, 0.97M]` rows x 2 (AND 13.18M with main, private 25.6M; pin build), so the one
shape needs `24,22,25` (rows `2^24`, private `2^25`, `n_wiring` 72; cat1t: natural internal-0 AND
8.17M, mains 305K AND); (c) at that pad the processes exceed the 12 GiB heavy slot: `vplan`
killed at 15.4 GB after writing the three slots (before `vpad.bin` was complete: it exists, the
key lines were not printed), `vstep i0L` killed at 14.3 GB after its main witness. No node proof,
no peak per kind, no D-6. Ways on (the lead's choice): a heavy slot of about 16 GiB; or the uniform
slot made smaller (its query groups, `RECBENCH_UNIT`) so that the shape fits `2^23` rows; or a
rate-1/2 measurement run. Tasks 3 and 4 wait on it.

**Void data deleted:** `target/v4/vpad.bin`, `vslot-*` (an incomplete plan); leaf files kept.

## 25. Twenty-fifth agent (2026-11-20): the node in 2^23 rows and the 12 GiB slot, the small chain measured

Inputs: section 24.4 (stop note), lead decision: the heavy slot stays at 12 GiB. Build `cat1t,blake3`
(binary `~/.cache/cargo-target-s045-c1`). Logs `target/logs/v-tree-pad23*.log`, `v-t0-rss.log`.

### 25.1 The shape fits 2^23 without a layout change

24.4 (b) was the pin build. In `cat1t,blake3`, `vplan` at `RECBENCH_PAD_LOG=23,22,24` (rate 1/4, 235 queries,
unit 5, unchanged): internal-0 natural AND 8,165,675 (97% of 2^23), BMUL 1,930,665 (2^22), private 15,979,826
(2^24); the three uniform slots recorded at that pad; all four kinds assert one shape, rows `2^[23, 23, 0, 22]`,
2^24 private words, **`n_wiring` 70** (not 72); batching `[57, 29, 28, 36, 72]`, `n_max` 72, 74 verifier
messages, 455 prover elements. No query count, unit or cap changed, so the certified rows and the
24.2 / 24.4 (5) `k_q` stand (two fewer wiring variables only lower the folded group's count: `2 x 72 + 4 =
148` against the 152 counted; no calculator re-run needed, margin unchanged or larger).

### 25.2 Memory: what was over 12 GiB, and the fixes (commit `5b280db`, no soundness change)

At 2^23 the shape fit but the processes did not (i0L 13.3 GB, t0 13.3 to 15.4 GB). Measured with
`YUGEN_RSS=1` (`batch::profile::rss_note`): the peak was the phased prover's phase B over `W*` (81,052,349
terms) inside the main witness, with 32-byte challenge elements. Fixes: (1) `src/phased.rs`: a phase is
freed before the next is built; a multi-copy piece's sparse list is normalised to first entry one, so the
four kinds' copies of one part in `W*` (lists proportional by `eq(s, k)`) are equal lists and `Phase::push`
adds them into one table (exact: `dense x sparse` is unchanged by the scaling; tests `fold`, `batch`,
`pbatch`, `uslot`, `uroot`, `stamp`, `node_main` pass in `cat1t,blake3`). (2) `recbench vstep`: the other
kinds' slot systems are freed once `W*` is built. Result: every node and the root ran inside the slot
(heavy-slot peaks 8.5 to 11.3 GB).

### 25.3 The small chain (N = 2, K = 2, rate 1/4, 2^23): LOADED (1-minute load 6.3 to 7.8 throughout; never under 5)

| Node | Main witness (wall; core-s) | Prove (wall; core-s) | Proof bytes | Peak (heavy slot; `time -l` footprint) |
|---|---|---|---|---|
| i0L (internal-0) | 0.25 s; 0.67 | 3.80 s; 9.28 | 774,544 | 8.5 GB; 10.46 GB |
| t0 (top-0) | 11.04 s; 22.50 | 3.72 s; 9.16 | 773,776 | 11.3 GB; 12.40 GB |
| iL (internal) | 8.74 s; 17.98 | 3.02 s; 7.45 | 777,712 | 11.3 GB; 12.32 GB |
| t (top, root) | 8.76 s; 18.01 | 3.07 s; 7.62 | 773,968 | 10.2 GB; 12.32 GB |

Three threads, nice 19. Slot witnesses under 0.1 s each. The uniform nodes' main witness is now the
larger part: the folded group's batching over `W*`. **Root (D-6), best of five: 212.8 ms** (240.4, 216.2,
215.6, 213.1, 212.8) = own proof with its wiring 45.1 + keys, leaf claims and the one folded wiring claim
167.7; `fW` true; all refusals (digest, K0, KM, KI, KI0, fW, a claim word, the other three identifiers).
**R4-8:** `vfinal`'s random-point check `W* = sum_k eq(s, k) W_k` ran and held before timing. The root
process's `time -l` footprint was 14.2 GB (heavy slot sampled 11.3 GB; not killed): `vfinal` keeps the
four shapes and `W*` at once, a later cut.

### 25.4 N = 1,500 restated (E from 25.3, loaded figures)

Critical path (21.4): internal-0, top-0, then five merges of internal + top: 12 sequential nodes. Per step
(main witness + prove, set-up amortised): i0 4.1 s, t0 14.8 s, i 11.8 s, t 11.8 s, so
`4.1 + 14.8 + 5 x 23.6` = **about 137 s** at three threads under load 6 to 8 (E2's 60 s missed; the
witness's `W*` batching is about 75% of a uniform step and parallelises about 2x at three threads, so a
dedicated host with all cores is the first lever, then the phase B tables). **D-6 at depth 5:** with the
fold the root discharges one claim at any depth, so it is the measured 212.8 ms (structural, not
re-measured at depth 5), over the 100 ms target; 167.7 ms of it is the root rule, dominated by
evaluating the four kinds' wiring at one point.

### 25.5 Also in this run

Fold requires `challenge256` (lemma rev 5, `0613c6c`); 24.4 (3) relabelled (R4-2, R4-4, `df7e631`).
Task 3 (rate 1/2 measurement) not needed. Not done: a timed run under load 5; `vfinal` memory cut;
D-6 at a real depth-5 chain.

## 26. Twenty-sixth agent (2026-11-20): the uniform nodes' W* batching and the root rule, cut

Inputs: section 25. Build `cat1t,blake3`. Logs `target/logs/prof-iL-*.log`, `prof-final-*.log`,
`v-tree-pad23-chain5.log`; vfinal record `bench/results/v-tree-vfinal-20261120T0947Z.txt` (and the
25.3 record `bench/results/v-tree-pad23-chain4-vfinal.txt`). All figures LOADED (1-minute load 6.0 to 8.0; never under 5).

### 26.1 The main witness (commit `be58d85`)

Profile (iL, `RECBENCH_BATCH_PROFILE=1`): of 9.53 s, phase B of the phased prover over `W*` was 6.82 s,
phase A 0.73 s: one pass over all 81 M terms per claim, four claims. A child's own claim has a Boolean
selector, so three kinds' parts are zero under it, and a child without a carried claim (internal-0
children of top-0) weighs zero. Those parts' passes are now skipped (phases A and B; exact). The main
witness is **byte-identical** (iL digest `e3a2ff51...`, `RECBENCH_WITNESS_DIGEST`); proofs differ run to
run only by the fresh salt (`prove::fresh_salt`), as before. Tried and dropped: one pass computing all
claims at once (`pass_many`): 10.3 s, memory-stalled.

| Step | main witness before (25.3) | after (chain5) |
|---|---|---|
| i0L | 0.25 s | 0.26 s |
| t0 | 11.04 s | 2.23 s |
| iL | 8.74 s | 6.88 s |
| t | 8.76 s | 7.06 s |

Prove unchanged (3.6 to 3.7 s). What remains in iL/t is two full passes for the two carried claims.

### 26.2 The root rule and vfinal memory (commit `cc6a794`)

ROOTPROF: the four kinds' shapes took 37 to 47 ms each; kinds share term tables (kind 1 shares 15.4 M of
its 21.1 M terms with kind 0, kind 2 4.4 M). `phased::Stacked` evaluates `W*` with each distinct table
once (equality checked in full, not by hash only), 61.2 M terms in place of 81.1 M; word tensors up to
2^18 entries are made whole (a lookup a term in place of a product; also in `Shape::evaluate`, so the
own wiring claim gains too). `RootRule::folded_wiring` takes it; the check against the four evaluators
at a random point runs before timing. vfinal builds `W*` from the four shapes and splits it back
(`fold::unstack_shape`): footprint 14.2 GB to 11.8 GB, heavy-slot peak 9.8 GB.

**D-6: 212.8 ms to 121.8 ms** (profile run; 126.5 ms in the chain5 run): own proof 31.2 + rule 90.6
(folded claim 83 to 89 ms). Still over 100 ms. Next levers: fuse kind 1's own-claim evaluation with
the folded one (one read of its tables), whole word tensors for the 2^23-word main parts.

### 26.3 Critical path for N = 1,500 (21.4; per step witness + prove, loaded)

i0 3.9 s, t0 5.9 s, i 10.6 s, t 10.7 s: `3.9 + 5.9 + 5 x 21.3` = **about 116 s** (was 137 s). E2's 60 s missed.

### 26.4 Not done

A timed run under load 5; a real depth-5 chain (vstep builds one level of merges, n, k <= 4; D-6 at depth 5
stays structural: one folded claim at any depth).

## 27. Twenty-seventh agent (2026-11-20): one product a (row, word) pair, short phase B tables, merge levels 2 and 3

Inputs: section 26. Build `cat1t,blake3`. Logs `target/logs/prof27-*.log`, `wd-iL-*.log`, `vf27-*.log`,
`v-tree-levels.log`; vfinal record `bench/results/v-tree-levels-vfinal-*.txt`. All figures LOADED (1-minute
load 5.6 to 7.3; never under 5, so no timed run).

### 27.1 The wiring passes (commit `b6dd2ba`)

A row's terms are sorted by word (`Term` order row, word, low) and a word's terms in `ByWord` by row. The
field's addition is exact, so the low values of one (row, word) pair are added first and multiplied once:
`TermTable::row_sum` (the evaluators `eval_split` / `eval_dense_y`, `pass_rows`), the same in `pass_keys`
(one product a pair, added to each low address) and `ByWord::pass` (a word's run of one row). Phase B's
tables start at the part's first word (`ByWord::first_word`, `Ranged` lo): a part of a few terms in a
2^23-word segment made an 8 M-entry table, and its push (scale and add) was 2.2 of phase B's 4.4 s.
Main witness **byte-identical**: iL digest `e15c0db3...` before and after on `target/v5` (26's `e3a2ff51`
was taken on older children). Tests `pbatch`, `stamp`, `fold`, `uroot` pass.

Tried and dropped: whole word tensors for the 2^23-word parts (128 MiB a point, D-6 97.6 -> 168.5 ms);
one read of kind 1's tables for its own and the folded claim (`eval_two`, the folded point read from the
inout before the proof): checked equal at random points, but 116 ms against 96 ms (an indirect word lookup
a pair).

| | before (26) | after |
|---|---|---|
| D-6 at the level-1 root | 121.8 ms (31.2 + 90.6) | 96.3 to 97.6 ms best runs (25.6 + 70.6); 116 ms in a run at load 6.6 |
| D-6 at the level-3 root | (not built) | 97.2 to 112.9 ms (27.0 + 70.3 best) |
| stacked W* evaluation | 82.7 ms | 61 to 83 ms (load) |
| iL main witness | 6.64 s (phase B 4.43) | 2.0 s (phase B 0.68) |

D-6 is at the 100 ms line under load, not robustly under it; a timed run (load < 5) is what decides.

### 27.2 Merge levels past the first (commit `d28b108`)

`vstep` takes `iL<l>`, `iR<l>`, `t<l>` for l >= 2 (internal over level l-1 tops, kind 1, `Accept::Published`;
`VCtx::merge_at`); `vfinal` takes `RECBENCH_ROOT_LEVEL`. `bench/v-tree-20261120-t.sh` runs i0L, t0 and
levels 1..LEVELS. Run on `target/v6` (N = K = 2, LEVELS = 3): every step proved, the level-3 root verified
with the refusals; one folded claim at depth 3 as at depth 1 (D-6 within load noise of level 1). **A
depth-5 chain cannot be built under the rules**: BC-3 bounds a child's depth by 2 (`internal_statement`,
`bundle::Rules::depth_bound`), so a level-4 merge is refused; 21.4's "published depth 5" (375, 94, 24, 6,
2, 1) conflicts with BC-3 and needs a decision (raise the bound, or sub-bundles/arity so three merge
levels cover N = 1,500).

### 27.3 Critical path for N = 1,500 (witness + prove, loaded, set-up excluded as in 26.3)

i0 0.21 + 3.22 = 3.4 s, t0 1.01 + 3.19 = 4.2 s, i 2.0 + 3.1 = 5.1 s, t 1.96 + 3.1 = 5.1 s (one level-3
pair 7.4 / 5.9 s under load): `3.4 + 4.2 + 5 x 10.2` = **about 59 s** (was 116 s), at E2's 60 s, loaded,
with five merge levels as 21.4 counts them (see 27.2). Peak footprint 12.53 GB (11.7 GiB, `t`) by
`/usr/bin/time`, 11.3 GB by the slot.

### 27.4 Not done

A timed run (load never under 5); D-6 robustly under 100 ms (next: the 9 ms of leaf claims and the proof's
own work overlapped with the folded evaluation, all inputs being public); the BC-3 depth question (27.2).
Nothing left running.

## 28. Twenty-eighth agent (2026-11-20): the 0.4 leaf in the node circuits (D-2), depth 5 under 4/4/5, C-4 G-3/G-4, F-2 under T1b

Inputs: section 27; `ab-statement-equivalence.md` D-1, D-2, D-5; `c4-audit.md` G-3, G-4;
`decision-tree-shape.md` section 5. Logs `target/logs/v-tree-u.log`, `suite-default-28.log`,
`suite-cat1t-28.log`. All timings LOADED (load 8 to 15, another agent's mutation run): the chain ran
with `HEAVY_UNTIMED=1`, so its timings are void as measurements and are given only as indications.

### 28.1 D-2: the node circuits on the 0.4 leaf

`bundle.rs`: `PI_BYTES` 345, `N_PUBLIC_WORDS` 44, `AUTH_MODE_WORD` 37 (`pi[296]`), `NF_WORD` 6;
`native::pi_bytes` takes `witness04::Public`. PC-1 is per mode byte `M` (scheme included, SPEC-150):
the circuit of `M = auth_mode[scheme] + 2(scheme - 1)` compares P8 with `M`; PC-2 (C0) on words 6..14.
Every statement circuit (sub-bundle, merge, internal-0, top-0, internal, top, root rule) reads the leaf
only through these constants, `leaf_pi_digest` and `node::pi_of_words`. The chain (`recbench`) proves
the 0.4 leaf (`statement04`, vectors 0.4.5 = 0.4.8 for statement/prechecks). Vectors: spec 0.4.8
`bundle.json` copied to `vectors/0.4.8/` (byte for byte: 33 nodes, 12 bundles, canaries, tree limits);
`prechecks.json` 23 entries under per-scheme PC-1 (13 accept, 8 P8, 2 C0). `tests/bundle_statement.rs`,
`node_main.rs`, `node_mode1.rs`, `bvirt.rs`, `uslot.rs` moved to 0.4 offsets.

### 28.2 Depth 5 under 4/4/5 (feature `shape445`)

`BUNDLE_LEAVES_MAX` 4, `BUNDLE_ARITY_MAX` 4, `BUNDLE_DEPTH_MAX` 5, `CHILD_DEPTH_MAX` 4 (off: 0.4.8's
16/16/3, bound 2). BC-3's bound and `1 + max depth_c` are generic (`bundle::child_depth`,
`one_plus_max`) in `merge_statement` and `bvirt::internal_statement`. Test `tests/shape445.rs`: child
depth 0..4 gives 1 + max, depth 5 refused, the bound-off mutant takes it. **Chain run** (`target/v7`,
`bench/v-tree-20261120-u.sh`, N = K = 2, LEVELS 5, build `cat1t,blake3,shape445`): two 0.4 leaf
proofs, grouped slot, i0L, t0, iL..t5 all proved; the **level-5 root verified** with the refusals.
D-6 at depth 5: 137.3 ms best of five (35.2 proof + 102.1 folded claim and keys), proof 771,952 bytes,
at load about 11.7 (untimed; 27.1 had 97 ms at load 6). Node proves 4.4 to 5.0 s each, node footprint
up to 8.6 GB. Record `bench/results/v-tree-levels-vfinal-20261120T1222Z.txt`.

### 28.3 C-4 G-3, G-4

G-3: `Rules::count_bits` (merge and internal). Mutants: a child with bit 16 of `count` set has the
honest digest in `H_bundle-node` (the bit leaves lane 0) and, in the internal commitment, the honest
`E` with content byte 0 xor 1; full circuit refuses, mutant accepts. `count_range` and `occupancy`
mutants repeated on `merge_circuit`. Caught list now 11. G-4: `tests/node_rules.rs`: every `Rules`
field off changes the cs digest of the sub-bundle, merge or (cat1) internal main; all-on equals
`NodeMain::build` and the pinned digests (default: sub `f8132591...`, merge `6aa68934...`; cat1t:
`5b2de3f0...`, `2818e3ee...`, internal `6cf7461f...`; not pinned under `shape445`).

### 28.4 F-2 under T1b (system B, built and proven)

`statement04::build_tree(cfg, t1b)`, `native04::node_b`, `tree_children_b`, `Witness::raw_tree`.
`tests/wallet_vectors_t1b.rs`: 35 mode-0 T1b vectors (9 ok proven/verified, 15 C5.1 and 11 C5.2
refused by the constraints); the mode-1 vector is skipped (D-1). `examples/f2t1b.rs`, record
`bench/results/f2-t1b-b-20261120T1212Z.txt` (cat1t, rate 1/8, 3 threads, loaded 8.3):

| | T1 | T1b |
|---|---|---|
| AND rows | 137,134 | 136,214 |
| BMUL / IMUL | 0 / 0 | 0 / 0 |
| ZERO rows | 18,704 | 18,704 |
| committed words | 155,156 | 154,236 |
| Keccak-f (whole leaf) | 109 | 109 (tree: 2 x 20 x 2 = 2 x 40 x 1 = 80) |
| zk leaf prove / verify | 0.486 s / 79.6 ms | 0.529 s / 78.7 ms |
| proof bytes | 758,896 | 766,192 |

B is indifferent between the shapes (-0.7 % AND rows under T1b; same Keccak count). A
(`f2-t1b-20261120.txt`, leaf m0): Keccak 135 both, committed 3.46 M (T1) vs 3.89 M (T1b), proof
651,700 vs 649,892 bytes.

### 28.5 Suites and not done

Default build: 40 binaries, 117 passed, 0 failed, 3 ignored (before the T1b test and the G-4 pin; both
pass alone). `cat1t,blake3`: 41 binaries, 143 passed, 1 failed (the G-4 pin placeholder, since
filled and passing), 7 ignored. `shape445`: `shape445`, `bvirt`, `node_rules` pass.
**Not done:** D-1 (the 0.4 mode-1 circuit C10/C11, the 65 mode-1 vectors) and D-5 (0.4 mutation
pass); a timed (load < 5) depth-5 D-6. Nothing left running.

## 29. Twenty-ninth agent (2026-11-20): 4/4/5 the default (spec 0.4.9), D-1 mode 1 at 0.4, D-5

Inputs: section 28; spec tag `spec-0.4.9` (`30740bf`, SPEC-201). Logs `target/logs/suite-default-29.log`,
`suite-cat1t-29.log`.

### 29.1 The shape

4/4/5 is the default build (`bundle.rs`). Feature `shape16` keeps 0.4.8's 16/16/3, needed only to run the
0.4.8 vectors' tree-limit test and the 16/16/3 G-4 pins; `shape445` is a no-op alias so the section-28
scripts build unchanged. `vectors/0.4.9/bundle.json` copied byte for byte; `tests/bundle_statement.rs` reads
0.4.9 by default (0.4.8 under `shape16`); the eight `tree-shape` vectors pass (counts, depth, verdict
ok/Count/Arity/Depth). Capacities and the BC-3 refusal in `bundle_statement`, `node_main`, `node_mode1` come
from the shape constants. G-4 pins at 4/4/5: default sub `f8132591...` (unchanged), merge `6c98684e...`;
cat1t,blake3 sub `5b2de3f0...`, merge `d4c6f191...`, internal `6f87a77c...`.

### 29.2 D-1: the 0.4 mode-1 circuit

`statement04m1.rs` (C1 to C8 as mode 0, C10, C11; 48-byte reg-leaf, framed reg-node 0x74 one Keccak-f a
level, `H_rk`/`H_exit-tag` 32 bytes; T1 and T1b; group `Mask`), `witness04m1.rs` (native evaluation in the
order of 11.6, families can be left out), `native04::m1`. T1: AND 116,718, ZERO 975, IMUL/BMUL 0, 44 inout.
`tests/wallet_vectors_04m1.rs`: 7 valid mode-1 vectors proven and verified (plain; one zk); 58 negatives:
1 by precheck (C0), 2 by the decoder (C2, v + 2^64), 55 by the circuit, each with the native label equal to
the vector's, and the circuit with the label's family masked agreeing with the native evaluation with that
family left out (7 vectors also break a later family: C10->C11, C3->C7, C4->C5, as labelled by 11.6). The
5 mode-1 `prechecks.json` entries agree; the T1b mode-1 vector proves under the T1b mode-1 circuit.

### 29.3 D-5: mutation pass of the 0.4 statement

`tests/wallet_mutation_04.rs`: mode 0, 18 of 19 groups live (HtpCount at gadget level, as at 0.3.2; Root and
OutputCm faults in byte 47, the sixth word); mode 1, 18 of 18 live with native labels, each refused through
its group alone and its mutant proven; every one of the 40 `rpos` bits read by the 48-byte registry path.

### 29.4 Chain, D-6, critical path

No timed run: load 7 to 14 the whole session (other agents). The depth-5 chain of 28.2 (untimed, D-6 137 ms
at load 11.7) stands; D-6 at load < 5 is still open. Critical path N = 1,500 at 4/4/5: 375 sub-bundles,
then 94, 24, 6, 2, 1 (five merge levels): `i0 + t0 + 5 (i + t)` = 3.4 + 4.2 + 5 x 10.2 = **about 59 s**
from 27.3's loaded step timings (28.2's untimed 4.4 to 5.0 s node proves are consistent); not re-measured.

### 29.5 Suites and not done

Default: 43 binaries, 126 passed, 0 failed, 3 ignored. `cat1t,blake3`: 43 binaries, 152 passed, 0 failed,
7 ignored. **Not done:** timed depth-5 chain and D-6 at load < 5; mode-1 node circuits on the new leaf
(`node_mode1` still uses its own mode-1 slot as before). Nothing left running.

## 30. Thirtieth agent (2026-11-20): bundle mining behind a feature (C-18), stop note

Feature `bundle-mining` (not default): `bvirt::top_statement_rec` / `bundle::merge_statement_attr` put the
published merge's `host_rec` (four witness wires) in the merge digest's attr cell; `Inputs::TopRec`;
native `merge_digest_rec` (zero = unclaimed = `merge_digest`), `host_rec_script` (script-only, no share;
exact templates len 0/23/25/35, `script_template_ok`). Top-0 already took `host_rec` as witness wires.
Test `uslot::virtual_tree::bundle_mining_the_top_node_binds_the_payout_record` (k = 1, 3, 4): records
verify, altered record changes the digest, forged public words refused, unclaimed equals today's digest
and witness. Rows: top main AND 56,371 with and without (n_inout 189); top-0 AND 52,748 (unchanged:
witness record already). t0 (no feature) prove 2.97 s, proof 770,128 B, peak 10.4 GB RSS at load 5.4;
with-record vsteps (`bench/bm-20261120-v.sh`, binary `cargo-target-s045-bm`, `RECBENCH_HOST_REC=1`) and
the timed depth-5 chain/D-6 were stopped at handoff, not measured. `tests/node_mode1.rs`: mode-1 slots
now carry the 0.4 mode-1 leaf circuit's filled public words (`mode1_leaf_words`), not yet compiled/run.

## 31. Thirty-first agent (2026-11-20): specification 0.5.0 adopted

- `merge_rec` always in the top node's attr cell (four witness wires; `bundle-mining` is a no-op alias). k = 1 merges assert a zero record.
- **Spec mismatch fixed:** B's `host_rec_script` hashed `H_host-rec(Hvar(script))` without `LE16(0)`; §15.3 says `H_host-rec(Hvar_host-script(script) || LE16(0))`. Now `host_rec(script, 0)`; `native::merge_rec` (zero when unclaimed), `native::record_ok` (share 0, exact templates 23/25/35, no record on a merge of one).
- Vectors `vectors/0.5.0/bundle.json`, `bundle_rules.json` (spec-0.5.0, 62fab6c). `tests/bundle_statement.rs` on 0.5.0: 44 nodes, 28 sub-bundles, every merge circuit with its `merge_rec`, `statement-differs` incl. `merge-claimed`/`root-claimed`, tree shapes with merge records, new `every_record_rejection_is_refused` (12 Share/HostScript rejections in the vectors, each refused with its error). TREE_HASH T1 already B's default.
- `tests/node_mode1.rs`: compiled and run, 4 passed.
- Default suite: 44 binaries, 127 passed, 0 failed, 3 ignored (`target/logs/suite-default-31.log`).
- **Not measured:** top (t) prove with/without record and the timed depth-5 chain/D-6: load stayed 8.3–8.7, script `bench/bm-20261120-w.sh` stopped at handoff. Circuit rows are unchanged by the record (section 30: top main AND 56,371 both ways). Stop note: run `sh bench/bm-20261120-w.sh` at load < 8 (chain only at < 5).

## 32. Thirty-second agent (2026-11-23): specification 0.5.1 adopted (pay per proof, BC-6)

Branch `s051`, from `0a666b2`. Specification: `yugen-spec` tag `spec-0.5.1` (`d25a89c`): CHANGELOG
0.5.1 "For the circuit teams", SPEC-207 to SPEC-213, §15.2 to §15.4, §13.3.3, Appendix A.2 and B.
The statement as built is `docs/statement-layout.md` section 9. Labels: **C** counted by building
the circuit, **M** measured here.

### 32.1 What is built

1. **The `attr` cell (SPEC-208).** Every node's `attr` is `H_node-recs(c_A || c_I1 || c_I2 ||
   c_T)`, identifier `0x8a`, one Keccak-f: `bundle::native::{rec_cell, node_cells, node_attr,
   unclaimed_attr, record_slots}`, gadget `bundle::node_recs`. 0.5.0's `host_rec_script`,
   `merge_rec`, `record_ok`, `merge_digest_rec` and the `share` field are gone
   (`merge_digest_attr` takes the attr cell).
2. **BC-6 (a): the Internal statements carry a record cell.** `bvirt::internal_statement(_with)`
   and `internal0_statement` take four witness wires `c` and commit to them as the last 32 bytes
   of the `H_int` body (177 and 99 bytes; two and one Keccak-f, as before).
3. **BC-6 (b): the Top circuits open `attr`.** `bvirt::top_statement_with` / `top_statement_rec`
   (merge) and `top0_statement(_with)` (sub-bundle) take the node's four cells
   (`bvirt::RecCells`), recompute each half's commitment with that half's cell, assert `c_2 = 0`
   when `k_R = 0` (`bc6_cells`), and hash the four cells into `attr` (`bundle::node_recs`: one
   Keccak-f more a Top circuit).
4. **The node circuits (`node.rs`).** `Inputs::Internal { cell }`, `Inputs::Internal0 { cell }`,
   `Inputs::Top { recs }`, `Inputs::Top0 { recs }`; `Inputs::TopRec` is retired;
   `Inputs::SubBundle { attr }` (the flat level-0 node, attr opaque). The public layout of every
   kind is unchanged (the same number of public words, the same slots).
5. **The tree field's decoder (`src/tree.rs`, SPEC-207, SPEC-213).** `Tree`, `decode_tree`,
   `decode_tree_prefix`, `TreeError`: the payee table, 2-byte record indices, 3 or 4 records by
   the input count, none on a merge of one, first-use order, every limit of §15.2. Native only.
6. **Statement identifiers by mode** (the lead agent's statement-id decision of 2026-11-20):
   `uroot::node_name(auth_mode)`, `statement_id_mode`, `record_for_mode`. Mode 0's name
   (`bundle/node/mode0`) is unchanged, so no mode-0 identifier moves by this.
7. **Vectors.** `vectors/0.5.1/{bundle,bundle_rules,hash}.json` copied byte for byte from the tag.

### 32.2 Decisions (options, trade-offs, what would reverse them)

Provenance of each: BC-6 and the cells are **Published** (the specification); the choices below
are **Original (the Ycash developers, 2026)** within what the specification leaves to system B,
first in this section's commits, unreviewed.

| Id | Decision | Options considered | Why this one; what is given up | Reversed if |
|---|---|---|---|---|
| S51-1 | The Internal cell is the last 32 bytes of the `H_int` body (`E = H_int(.. \|\| c)`), not public words | (a) in the body (the specification's formula, adopted); (b) four more public words beside `E`; (c) a second hash `E' = H(E \|\| c)` | (a) keeps the public layout of all four kinds (189 words in the test shape, 949 in the built shape), the slot circuits and the stated sizes; the Top already recomputes `E`, so binding `c` costs it no hash. (b) changes every slot and every key twice over and buys nothing: the Top needs `c` on wires in either case. (c) costs a Keccak-f in the Internal and in the Top. Given up: `c` cannot be read off an Internal proof's public input; whoever checks an Internal proof alone must be told `c` (a task carries it) | a consumer must read `c` from the public input without the task |
| S51-2 | `c_2 = 0` for an absent right proof is asserted (`c_2 AND NOT right = 0`), not forced | (a) assert (adopted); (b) force: hash `c_2 AND right` into `attr`, leave the witness free | The specification says "enforced"; with (a) a Top witness that names a cell for a proof the node does not have does not exist, which is the negative test the specification asks for. (b) has one statement fewer to refuse but lets a prover's input be silently ignored. Cost of (a): 4 AND rows | never for soundness; (b) only to save the 4 rows |
| S51-3 | The Top circuits do not assert four zero cells on a merge of one, nor anything about `c_A`, `c_T` | (a) no assertion (adopted; BC-4: "a circuit need not check ... that a merge of one has four zero cells"); (b) assert all four zero when `k = 1` | The node recomputes `attr` from the encoding, so a Top proof over other cells is a proof for a statement no node asks for. (a) keeps B's statement the one A proves (A takes `attr` opaque). 0.5.0's witness-side assertion (`node.rs`, "a merge of one carries no record") is removed with it | the specification moves the rule into the circuits |
| S51-4 | The flat merge (`Statement::Merge`, with the lift mode) takes the constant `H_node-recs(0^128)` as its `attr` and is not a consensus key | (a) the constant (adopted); (b) four `attr` witness wires; (c) remove the circuit; (d) leave 32 zero bytes | Decision D-7 of `ab-statement-equivalence.md` retires it as a consensus key and rules out (b). (d) would make it prove a digest no 0.5.1 tree has. (a) costs no row and keeps the mode-1 node tests (`tests/node_mode1.rs`) and the flat chains of `recbench` on valid unclaimed 0.5.1 digests. (c) is larger than this task | the flat merge is deleted, or becomes a key again (then (b)) |
| S51-5 | The flat sub-bundle (`Statement::SubBundle`) keeps `attr` as an opaque witness cell | as S51-4 (a) to (c) | It is BC-2's form for a node proved by one proof; its key is 0.5.0's. Not B's consensus key for a sub-bundle (that is top-0, `K0`) | — |
| S51-6 | A decoder of the tree field in this repository, native and outside every circuit | (a) decoder of the tree field (adopted); (b) keep 0.5.0's per-record check; (c) leave all decoding to the node crate (D-11) | With the payee table a record is an index, so (b) cannot name a refusal without the table; (a) lets the 24 tree-field rejections of `bundle.json` be refused here with their errors and gives the tests one tree type. The rest of a bundle's encoding stays the node crate's (22 rejections counted, not checked) | the node crate exports its decoder to this crate |
| S51-7 | `tests/bundle_statement.rs` and `tests/bc6.rs` are not built under `shape16` | (a) drop under `shape16` (adopted); (b) keep a 0.4.8 `attr` rule beside the new one | 0.4.8's digests need 0.5.0's `attr` rule, which no code path computes any more; (b) would keep retired statement code alive for a retired shape. Given up: the 0.4.8 bundle vectors and its eight `tree-limits` vectors are no longer run by any build. `tests/node_rules.rs` still pins the `shape16` keys | 16/16/3 returns |
| S51-8 | Two mutation switches, `Rules::rec_binding` and `Rules::absent_zero` | (a) switches in `Rules` (adopted, as every other rule); (b) negatives only | (a) shows that the negatives of 32.4 fail for these two rules and nothing else, and puts both rules under the key pins of `tests/node_rules.rs` | — |

### 32.3 Rows and proof sizes

**Main circuits, the test shape (C; `tests/uslot.rs`, build `cat1t,blake3`, `UNIFORM` of that
file).** 0.5.0 counted at `0a666b2` with the same test binary (`target/logs/s051-baseline-cat1t.log`).

| Node kind | AND rows 0.5.0 | AND rows 0.5.1 | Change | Public words |
|---|---|---|---|---|
| sub internal (internal-0, `KI0`) | 40,401 | 40,401 | 0 | 189, unchanged |
| sub top (top-0, `K0`) | 52,748 | 53,331 | +583 | 189, unchanged |
| merge internal (internal, `KI`) | 52,137 | 52,137 | 0 | 189, unchanged |
| merge top (top, `KM`) | 56,371 | 56,954 | +583 | 189, unchanged |

The shapes for 1 or 2 inputs are the same four circuits (the count is a witness; a node of 1 or 2
inputs has no right Internal proof and its Top asserts `c_2 = 0`), so they have no rows of their own.

**Statement parts alone (C; `tests/bc6.rs`, any build; AND, ZERO, BMUL):** internal-0 4,157 / 63 /
2; top-0 3,575 / 24 / 10; internal 2,381 / 25 / 12; top 7,198 / 49 / 30. At `0a666b2`
(`tests/bvirt.rs`): internal 2,381 / 21 / 12, top 6,615 / 37 / 30.

Why: an Internal commitment's body grows by 32 bytes inside the same number of Keccak blocks (103
of 136 absorbed bytes; 181 of 272), and bytes enter a lane by shifts and XOR, which cost no AND
row: **no AND row** in either Internal circuit (four more linear rows). A Top circuit gains one
`H_node-recs` (one Keccak-f) and the four `c_2` assertions: **+583 AND rows**, 1.0 to 1.1 % of the
test-shape main and under 0.01 % of a node's whole system (below).

**The built shape (C, M; `recbench vplan` at `RECBENCH_PAD_LOG=23,22,24`, rate 1/4, build
`cat1t,blake3`; 0.5.0 from `wt/s045/target/logs/v-tree-u.log`; 0.5.1 from
`bench/results/s051-chain-20261123.txt`).**

| Node kind | Main AND 0.5.0 | Main AND 0.5.1 | Main private words | Proof bytes 0.5.0 | Proof bytes 0.5.1 |
|---|---|---|---|---|---|
| sub internal (i0) | 185,371 | 185,371 (0) | 243,710 to 243,714 | 775,792 | 769,936 |
| sub top (t0) | 302,041 | 302,624 (+583) | 404,188 to 404,783 | 774,832 | 771,856 |
| merge internal (i) | 301,430 | 301,430 (0) | 403,579 to 403,587 | 775,024 | 775,504 |
| merge top (t) | 305,664 | 306,247 (+583) | 407,860 to 408,467 | 772,240 | 777,136 |

The one shape is unchanged: rows `2^[23, 23, 0, 22]`, `2^24` private words, 949 public words, 70
wiring variables, batching `[59, 29, 28, 36, 72]`. The largest whole system (internal-0) is
natural AND 8,179,239 of 8,388,608, as at 0.5.0, so the extra hash is held with the same margin.
**Proof size does not change with 0.5.1:** it is fixed by the stated sizes and the row; the
figures differ by a few kilobytes from proof to proof (the opened Merkle paths), in both
directions, as between the ten proofs of the 0.5.0 chain (771,952 to 776,752).

Keys of this build (new): `K0` (top-0) `e3e3d770...75d2`, `KM` (top) `61cfbdc6...ba0b`, `KI`
(internal) `3d902e3d...29a9`, `KI0` (internal-0) `cce888b7...5218` (whole values in the results file).

**Node-proof time: not timed.** Load was 4.5 to 8.2 during the chain (other agents), every step ran
under `HEAVY_UNTIMED=1`; its wall times are void. Footprints (`/usr/bin/time -l`): `vstep` 10.81 GB
(i0L), 12.64 GB (t0, iL, t), `vfinal` 11.88 GB, within the 12 GiB slot as at 0.5.0; `vplan` 13.56 GB
(12.63 GiB), down from 18.6 GB at 0.5.0 by holding one whole system at a time
(`recbench vplan`), **still above 12 GiB** by 0.63 GiB (the guard's sampled peak was 11,264 MB).

### 32.4 Tests

Suites at `c5ad199` (later commits touch `examples/recbench.rs`, `bench/` and documents only):
`sh target/logs/s051-suites.sh` =
`cargo test -j 3 --no-fail-fast --features cat1t,blake3 -- --test-threads 2`: 45 binaries, **162
passed, 0 failed, 7 ignored**; `cargo test -j 3 --no-fail-fast -- --test-threads 2`: 45 binaries,
**132 passed, 0 failed, 3 ignored** (`target/logs/s051-suite-{cat1t,default}.log`).
`cargo test --features shape16 --test node_rules` and `--features cat1t,blake3,shape16`: 1 passed each.

- **Digests equal to the reference** (`tests/bundle_statement.rs`, 7 tests): the 17 bundles of
  `vectors/0.5.1/bundle.json`, 51 nodes: every record cell, `attr`, node digest and `bstmt`; the 15
  `statement-differs`; the 4 recursion canaries; the `node-recs` entry of `hash.json`; the decoded
  tree and the payee table of every bundle.
- **Refusals** (`every_tree_field_rejection_is_refused`, `every_tree_shape_vector_...`): the 24
  tree-field rejections refused with the vector's error (Arity 3, Count 2, Depth 1, HostScript 11,
  PayeeCount 1, PayeeDuplicate 1, PayeeIndex 2, PayeeOrder 2, TreeKind 1); the 8 tree shapes. The
  other 22 rejections are outside the tree field (the node crate's): counted, not checked here.
- **Every bundle vector through the statement circuits** (`tests/bc6.rs`, 5 tests): 17 bundles, 51
  nodes, 33 claimed Internal slots, modes 0 and 1, through internal-0 / top-0 / internal / top.
- **Every mode-0 bundle vector through the four main circuits** (`tests/uslot.rs`,
  `every_mode0_bundle_vector_walks_through_the_four_main_circuits`, cat1 builds): 16 bundles, 46
  nodes, every constraint system verified on its witness. The slots hold true claims, not proofs:
  the vectors give leaf public inputs, not wallet witnesses, so no leaf proof of a vector's
  transfer can be made.
- **Negatives, one per BC-6 clause**, at the statement circuits (`bc6_a_top_binds_...`, k and n 1
  to 4), at the main circuits (`uslot` `bc6_the_top_node_...`, `bc6_the_top0_node_...`: no witness,
  and the honest witness under the forged digest does not verify) and on real Internal proofs
  (`recbench vstep`, `RECBENCH_FORGE`): another cell for an Internal proof; a cell in the wrong
  slot; a non-zero cell for an absent proof. Mutants: `each_bc6_rule_is_needed`.
- **Real proofs** (`sh bench/s051-chain-20261123.sh`, untimed): a merge of two sub-bundles of two
  leaves, every proof claimed by its own script: i0L, t0, iL, t proven, each child proof verified
  in its parent's slot, the root verified natively (`vfinal`: verified; refused under an altered
  digest, key, flag or claim word and under the other three identifiers).

Found at `0a666b2`: `uslot` `bundle_mining_the_top_node_binds_the_payout_record` failed in the
`cat1t,blake3` build (k = 1 with a record met section 31's witness assertion; section 31 ran the
default suite only, where `uslot` is not built). The test is replaced by the BC-6 tests.

### 32.5 What the external GPU prover team changes in its copy of these circuits

A separate team holding a copy of these circuits applies the following and then **regenerates
every node constraint system, the constant table and the four keys from the builder** (`recbench
vplan`): the new witness wires change wire indices, so no constraint system of 0.5.0 can be
patched by hand. The public layout, the slots, the stated sizes and the leaf circuit do not change.

In circuit:

1. `src/bundle.rs`
   - `id::NODE_RECS = 0x8a` (new); `SLOT_A`, `SLOT_I1`, `SLOT_I2`, `SLOT_T` (new).
   - `node_recs(b, cells: &[[Wire; 4]; 4]) -> [Wire; 4]` (new): `sponge::framed(b, 0x8a, ..)` over
     the sixteen cell words in slot order; one Keccak-f.
   - `merge_statement_with`: the flat merge's own attr is the constant words of
     `native::unclaimed_attr()` in place of four zero words (the flat merge is not a consensus key).
   - `Rules`: two fields, `rec_binding`, `absent_zero` (both `true` in every production build).
   - unchanged: `leaf_pi_digest`, `list_digest`, `node_digest`, `sub_bundle_statement_with`,
     `merge_statement_attr`, `Count`, `child_depth`, `one_plus_max`.
2. `src/bvirt.rs`
   - `commit_cells(b, k_i, cells, occupied, c)`: new last argument `c: &[Wire; 4]`, appended to the
     body with `s.words(b, c)` after the two children's cells.
   - `commit_leaves(b, n_i, lpis, occupied, c)`: the same after the two leaf digests.
   - `internal_statement`, `internal_statement_with`: new argument `c: &[Wire; 4]` (before `rules`).
   - `internal0_statement`: new last argument `c: &[Wire; 4]`.
   - `RecCells` (new type) and `bc6_cells(b, recs, right, rules)` (new): the four assertions
     `recs[SLOT_I2][i] AND NOT right = 0`, and the two cells the commitments are recomputed with.
   - `top_statement_rec`: the argument `host_rec: &[Wire; 4]` is replaced by `recs: &RecCells`; its
     body is `top_statement_with` (new, with `rules`): `bc6_cells`, `commit_cells(.., &committed[h])`
     for each half, `attr = bundle::node_recs(b, recs)`, then `merge_statement_attr(.., &attr)`.
   - `top0_statement`: `host_rec` replaced by `recs: &RecCells`; body `top0_statement_with` (new):
     the same three steps, `attr` passed to `node_digest`.
   - `top_statement` is `top_statement_rec` with sixteen zero constants.
   - `split`, `slot_kind`, `mask` unchanged.
3. `src/node.rs`, `NodeMain::build_uniform`, the witness wires each arm allocates (in this order):
   - `Statement::Internal0`: `n`, then `c` (4 wires), before the call of `internal0_statement`.
   - `Statement::Top0`: `n`, `n_half` (2), `halves` (16), then `recs` (16 wires; before: `host_rec`,
     4), then `top0_statement_with`.
   - `Statement::Internal`: `k`, the two `child_cells`, then `c` (4), then `internal_statement_with`.
   - `Statement::Top`: `k`, `k_half` (2), the four `child_cells`, then `recs` (16; before:
     `host_rec`, 4), then `top_statement_with`.
   - `StatementWires` and `Inputs`: `Internal { cell }`, `Internal0 { cell }`, `Top { recs }`,
     `Top0 { recs }`; `TopRec` removed; `SubBundle { attr }` (renamed field).
   - `NodeMain::witness`: the four arms fill `c` or `recs` (`fill_recs`, new) and compute the
     public block with the cell (`bvirt::native::commit_cells` / `commit_leaves`) or with
     `native::node_attr(recs)`. The 0.5.0 assertion on a merge of one is removed.
4. `src/uroot.rs`: `node_name`, `statement_id_mode`, `record_for_mode` (new). Nothing changes for
   mode 0: `statement_id` and `record_for` give the bytes and the slot they gave.

Out of circuit (the prover's and the verifier's side):

5. `src/bundle.rs` `native`: `rec_cell`, `node_cells`, `node_attr`, `unclaimed_attr`,
   `record_slots` (new); `merge_digest_attr` replaces `merge_digest_rec`; `merge_digest` is the
   unclaimed merge (attr `H_node-recs(0^128)`, not 32 zero bytes); `host_rec_script`, `merge_rec`,
   `record_ok`, `RecordError` removed.
6. `src/bvirt.rs` `native`: `commit_cells(k_i, cells, c)`, `commit_leaves(n_i, lpis, c)`.
7. `src/tree.rs` (new, native only): the tree field's decoder; a prover is handed cells or
   scripts, never payee indices.
8. `examples/recbench.rs`: `v_recs` (new), the `vstep` inputs, `RECBENCH_RECS`, `RECBENCH_FORGE`;
   `RECBENCH_HOST_REC` is gone.

What a task now carries: an Internal task (internal-0 or internal) its prover's 32-byte cell
`c` (the cell of its payout script, or zero; zero on a merge of one); a Top task (top-0 or top)
the node's four cells, of which `c_1` and `c_2` are the cells of the Internal proofs it verifies.

Keys: `K0` (top-0), `KM` (top), `KI` (internal), `KI0` (internal-0) and the constant table are
new; every node proof of 0.5.0 is void under them. The values of this build are in 32.3.

### 32.6 Not done, open

- Real proofs of nodes of 3 or 4 inputs (a right Internal proof, `c_2` non-zero): the chain's
  directory has two leaf proofs. Covered at the constraint systems only.
- Node-proof time at load under 5; the timed depth-5 chain and D-6 (open since section 29).
- `recbench vplan` at 12.63 GiB of footprint, 0.63 GiB above the slot: `v_ctx` holds the four
  kinds' slot systems while one whole system is built. Fix: load one kind's slot system at a time.
- The mode-1 uniform node path (prover-team finding F-2, a separate task): `record_for_mode` is not yet
  called with mode 1; `tests/node_mode1.rs` still runs the flat circuits.
- The 22 rejections outside the tree field and `bundle_rules.json` (copied, not read by a test).
- `yugen-proofs/docs/ab-statement-equivalence.md` is the lead's to redo for the `attr` cell; B's
  side: `tests/bc6.rs` and the walk above, `a-record-per-proof` and `one-internal-slot-claimed` included.
