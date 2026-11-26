# System B on Binius64: the mode-0 wallet statement as built

The statement of the specification's section 11 for `auth_mode = 0` (C1 to C11 in circuit; C0
and the mode as verifier prechecks PC-1 and PC-2), two spends and two outputs, written by hand
from the specification text for Binius64's 64-bit word constraints. Vectors are pinned at
yugen-spec `8d298f0` (specification 0.3; leaf constraints are those of 0.2.2, `vectors/SOURCE`).
`yugen-ref/src` was not read and `yugen-ref` is not a dependency: witnesses come from this
repository's own native definitions (`src/native.rs`). **M** = measured here on 2026-11-19 (raw
output in `bench/results/`), **C** = counted by building the circuit, **E** = estimated.

Binius64 is the vendored copy at `e0eca3f6` (`VENDOR.md`). Mode 1 is not built.

## 1. The circuit

One `CircuitBuilder` circuit, `statement::build` (`src/statement.rs`).

| Quantity (C) | Value |
|---|---|
| AND constraints | 112,710 (limit for the 2^17 size: 131,072) |
| Integer-multiply (IMUL) and binary-multiply (BMUL) constraints | 0 and 0 |
| ZERO (linear) constraints | 18,700 |
| Committed words (witness 1,493 + internal 129,191) | 130,684 of 131,072: `log_witness_words` = 17 |
| Public words | 36 inout, 877 constants |
| Operand terms of all constraints | 2,898,996; serialized constraint system 42.0 MB |
| Falcon alone (C8, C9, with hash-to-point, without `H_sig`) | 72,294 AND, 18,499 ZERO |
| One transform of 512 coefficients | 11,344 AND |
| Keccak-f[1600] permutations | 78, about 600 AND each |

The committed words are 388 short of the next power of two. A change that adds committed words
must stay under 131,072 or the leaf doubles (task L-1 below).

### Public inputs (36 words, in this order)

`anchor_root` (4), `nf_1` (4), `nf_2` (4), `cm_1` (4), `cm_2` (4), `fee`, `vb_in`, `vb_out`,
`m` (8), `auth_mode`, `reg_root` (4). A 32-byte value is four little-endian 64-bit words in byte
order; an integer is one word. `auth_mode` must be 0 (group `Mode`). `reg_root` is not read, as
the specification says for mode 0; it is a public word and the transcript binds it (test: a
proof does not verify under another `reg_root`).

### Witness words

| Words | Content | Representation |
|---|---|---|
| 256 | `h[t]` | two coefficients per word (32-bit lanes), 14 bits each |
| 256 | `s2[t] + 2048` | 12 bits; `2048` has no encoding (decoder), `-2048` is refused by `S2Min` |
| 256 | `s1[t] + 6144` | 14 bits; derived by the prover from F4 |
| 5 | nonce `r` | 40 bytes |
| per spend: 1 + 4 + 1 + 4 + 4 + 4 + 1 + 320 + 4 + 4 | `dummy`, `dx`, `v`, `nk`, `rho`, `rcm`, `pos`, the four children of each of the 20 nodes on the path, `salt`, `rkh` | full words |
| per output: 1 + 12 | `w`, `oauth`, `onkc`, `orcm` | full words |

The path is given as the four children of each node; the child slot selected by the digit of
`pos` is constrained to equal the node below, so the other three are exactly `path[l][0..3]` in
increasing index.

## 2. Hash schedule: 78 permutations

Byte strings are laid into little-endian lanes with shifts and XOR only (`src/sponge.rs`), then
absorbed 17 lanes at a time through the vendored `keccak_f1600` gadget. Framing, identifiers,
`LE32(asset)`, levels, `j` and both paddings (`1f … 80`, `06 … 80`) are constants of the circuit.

| Use | Permutations |
|---|---|
| `H_sig(0x01, enc(h), salt_i)`: six blocks once, the seventh once per spend from the shared state | 6 + 2 |
| per spend: `H_nkc`, `H_auth`, `H_cm` (2), `PRF_nf`, `H_nf-dummy` | 2 × 6 |
| per spend: `H_leaf` and 20 nodes `SHA3-256(c0 c1 c2 c3 59 67 00 21 l)` | 2 × 21 |
| per output: `H_rho(nf_1, j)`, `H_cm` (2) | 2 × 3 |
| hash-to-point `SHAKE256(r, m)`: 1,360 bytes of output | 10 |

`enc(h)`: each group of four coefficients is assembled as the big-endian 56-bit value and
byte-reversed with four mask-and-shift AND rows (`falcon::enc_group`).

## 3. Constraints of the specification, where they are

| Constraint | Group(s) (`src/cx.rs`) | How |
|---|---|---|
| C0 | precheck | `Public::precheck` (PC-2), before the proof; not in the circuit |
| C1 | `DummyBit`, `Mode`; PC-1 | `dummy_i >> 1 = 0`; `auth_mode = 0`; the verifier picks this circuit by the consensus mode |
| C2 | `PosRange`; representation | `pos_i >> 40 = 0`; `v_i`, `w_j` are 64-bit words. `rpos_i` does not exist in mode 0 |
| C3.i | `DummyValue`, `NfDummy` | conditional equalities under `dummy_i` |
| C4.i | `NfReal` | the hash chain `nkc`, `sig`, `auth`, `cmin`, `PRF_nf` is wired by construction; `nf_i` equals it under `1 - dummy_i` |
| C5.i | `PathChild`, `Root` | selected child slot equals the node below (all 20 levels, both spends, real or dummy); root equals `anchor_root` under `1 - dummy_i` |
| C6.j | `OutputCm` | |
| C7 | `BalanceLow`, `BalanceCarry` | both sides as sums of 64-bit words: equal low words and equal number of carries out of bit 63 (two bits), which is the 66-bit equality; nothing can wrap |
| C8 / F1 | `HWidth`, `HMax` | 14 bits, and `h + 4095` does not reach 2^14 |
| F2 | `HtpCount` and construction | section 4.2 |
| F3 | `S2Width`, `S2Min` | |
| F4 | `Product`, `S1Width` | section 4.1 |
| F5 | `Norm` | section 4.3 |
| C10, C11 | | mode 1; not in this circuit |

**No data-dependent control flow.** Both branches of every spend are computed in every proof:
the dummy nullifier and the real opening with its whole path. `dummy_i` only selects which
conditional equalities bind (a bit moved to bit 63 of the condition word). The 78 permutations,
every shift and every mask are the same for every witness.

## 4. Falcon without integer multiplication (`src/lazy.rs`, `src/ntt.rs`, `src/falcon.rs`)

The evaluation found that IMUL constraints nearly double the circuit that verifies the leaf. This
circuit has none: arithmetic modulo q = 12289 is 32-bit-lane addition (one AND row per 64-bit
word, two lanes), lane shifts, XOR with constants, and AND with constant masks.

**Exact integers, lazy residues.** Every lane is a non-negative integer below 2^32. The builder
carries an upper bound for every word and refuses (at build time) any operation whose result
could reach 2^32, so no operation ever wraps and there is no field to wrap. What a lane means
modulo q is two public numbers per word: `lane = scale · x + off (mod q)`. They depend only on
the circuit. The bounds rest on the width groups (`HWidth`, `S2Width`, `S1Width`) and on masks;
never on a comparison that a prover could fail.

| Operation | Rows | Identity |
|---|---|---|
| add | 1 | integer addition |
| negate | 0 | `mask - x = mask XOR x` for an all-ones mask covering the bound; the constant goes into `off` |
| multiply by a constant | terms − 1 | sum of ±`x << s`; the constant is written with signed powers of two |
| reduce | 2 | `x = lo + 2^12 hi` gives `3 lo + (mask - hi) = 3x + mask (mod q)` because `3 · 2^12 = -1`; result below `12285 + mask` |
| multiply two lanes | 2 per multiplier bit | shift, mask by the bit, add; exact product below 2^32 |

### 4.1 F4 in transform form

`d = c - s1`; F4 holds exactly when `s2 · h = d` in `Z_q[x]/(x^512 + 1)` (SPEC-68: `c` may be
the unreduced accepted draw, and the bound on `k` is implied; here every lane is an integer and
the check is a congruence, so no quotient appears). The transform is the tree of factorisations
`x^(2 len) - r = (x^len - zeta)(x^len + zeta)`: after nine layers position `p` holds `f(root_p)`,
and the 512 roots of `x^512 + 1` are distinct, so the map is a ring isomorphism and the product
is checked pointwise.

- A butterfly on two words is `t = reduce(reduce(v) · alpha) << j`, `u + t`, `u - t`, with
  `9 · 2^j · alpha = zeta (mod q)`: 2 + (terms − 1) + 2 + 2 rows for two butterflies. The last
  layer pairs the two lanes of one word and needs one addition for both outputs.
- `alpha` is chosen per twiddle by a deterministic search (`ntt::plan_mult`): fewest signed
  powers of two among the representatives that fit the lane. Mean 4.0 terms (C).
- At each root: `reduce` and clear the offset of `NTT(h)` and `NTT(s2)`, multiply the lanes
  (16-bit multiplier), subtract `9 · NTT(d)`, reduce twice, and compare with the one constant
  the result must equal (`Product`). The result is below 2q and congruent to a known residue; where
  two integers in range share that residue, a constant is added first so that one remains.
- The range `|s1| ≤ 6144` of F4 is not a separate constraint: `s1 + 6144` has 14 bits, so `s1`
  is in [−6144, 10239], and F5 then forces `|s1| ≤ 5833`.

### 4.2 F2: hash-to-point

The 680 big-endian draws are taken from the ten squeezed blocks with byte-swap masks. A draw
is rejected when `t + 4091` reaches 2^16 (one addition per two draws). The number of rejected
draws before each draw is a running sum; the total must be at most 168 (`HtpCount`), which is
"at least 512 accepted". Rejected draws become zero, and eight fixed layers move each accepted
draw down by the number of rejected draws before it, bit `k` of that number deciding a move by
`2^k` in layer `k`. Low bit first keeps accepted draws in distinct positions: for accepted
`e < f` with counts `r_e ≤ r_f`, after layer `k` their positions differ by
`(f - e) + 2^k (⌊r_f / 2^k⌋ - ⌊r_e / 2^k⌋) ≥ 1`. The first 512 positions are `c`. Test:
`accepted_draws_are_compacted_in_order` (115 patterns, including 168 rejected in every
arrangement tried, and 169 refused).

### 4.3 F5

`Σ (a − 2048)² + Σ (b − 6144)² ≤ 34,034,726` is evaluated as
`Σ a² + Σ b² + const ≤ bound + 4096 Σ a + 12288 Σ b` on 64-bit integers; squares are lane
products; lane sums are taken in chunks that cannot overflow a lane.

## 5. Tests (`cargo test --release`, 16 tests, all pass; run 2026-11-19)

| Test | Result |
|---|---|
| `wallet_vectors: valid_vectors_prove_and_verify` | the 13 valid mode-0 vectors satisfy the statement (evaluation assertions and a replay of every compiled constraint), prove and verify, transparent and zero-knowledge, at rate 1/8; no proof verifies under a changed fee or `reg_root`; a transparent proof is not accepted as a zero-knowledge one or the reverse |
| `wallet_vectors: negative_vectors_are_refused` | all 75 negative mode-0 vectors: 5 have no encoding (decoder: `v + 2^64` four times, `s2 = 2048`), 1 by PC-2, 69 by the constraints at witness level, 14 of those (one per label, C1 to C9.F5) also through a real proof attempt; the 43 vectors of other modes are refused by PC-1 |
| `wallet_vectors: prechecks` | `prechecks.json`, 15 entries: every verdict matches; the 11 mode-0 instances are proven; for `same-note-spent-twice` and `mode-0-proof-where-consensus-is-mode-1` the proof itself verifies and the precheck refuses. The one mode-1 `accept` entry is not proven (no mode-1 circuit) |
| `falcon: falcon_coverage_vectors` | the 16 coverage signatures: native `c`, `s1` and norm equal the vectors'; the Falcon circuit accepts each and refuses each with one `s2` coefficient or one bit of `m` changed |
| `falcon: every_twiddle_multiplier_on_every_residue` | exhaustive (SPEC-69): each of the 511 planned multipliers on all 12,289 residues, in both lanes, against `zeta · x mod q`, with `zeta` checked against the roots (`root^len = ±zeta`) |
| `falcon: key_packing_on_every_coefficient_value` | exhaustive: every 14-bit value in each of the four positions of a group against the native `enc(h)` |
| `falcon: accepted_draws_are_compacted_in_order`, `lane_arithmetic_at_its_bounds` | section 4.2; reduction, lane product and square as integer identities at the bounds |
| `ntt: schedule_is_the_crt_map`, `circuit_transform_is_congruent_to_the_reference` | roots distinct with `r^512 = -1`; outputs are Horner evaluations; pointwise product is the schoolbook negacyclic product; circuit lanes are congruent to the reference and within their bounds at extreme inputs |
| `wallet_mutation: every_constraint_group_is_live` | section 6 |
| `transcript_binding` (3 tests) | `docs/transcript-binding.md` |
| `zk_statistics` | `docs/zero-knowledge.md` |

The circuit has no lookup table. The tables in the sense of SPEC-69 are the twiddle multipliers
and the key packing, both tested exhaustively against a second definition.

A negative vector is "refused at witness level" for the witness this repository's generator
builds from the vector's fields. That no other witness exists for the same public inputs is the
soundness argument, not a test result.

## 6. Mutation pass

19 constraint groups. For 18, `every_constraint_group_is_live` builds a witness that the
statement refuses through that group alone (the failed assertions name no other group) and that
the circuit without the group accepts, at witness level and with a real proof of the mutant
circuit that verifies. The 19th (`HtpCount`) needs 169 rejected draws, which no nonce is known
to give (probability 2^-178); it is shown on the compaction gadget with chosen draws.

| Group | Faulty witness |
|---|---|
| `Mode` | `auth_mode = 1` |
| `DummyBit` | `dummy_2 = 2` |
| `PosRange` | `pos_1 + 2^40` |
| `DummyValue` | a dummy with `v = 1`, fee raised by 1 |
| `NfDummy`, `NfReal`, `Root`, `OutputCm`, `BalanceLow` | `dx`; public `nf_2`; `anchor_root`; `cm_2`; `fee + 1` |
| `PathChild` | another digit of `pos` with the same nodes |
| `BalanceCarry` | right side larger by 2^64 |
| `HMax` | `h[t] + q`, below 2^14 (two dummy spends) |
| `HWidth` | `h[t] + 8q` written as `(h − 8) + 6 · 2^14`: passes `HMax`, congruent to `h` in the transform |
| `S2Min`, `S2Width`, `S1Width` | `s2 = −2048`; `(a − 2) + 6 · 2^12`; `(b + 4095) + 2^14`. These need values no valid signature has: instance with `h = 0`, chosen `s2`, and the norm bound raised to 2^40 in both the statement and the mutant (`Config::norm_bound`, tests only) |
| `Product` | one coefficient of `s1` moved by one |
| `Norm` | `h = 0` at the real bound |

Wiring between hashes (for example `nkc` into `H_cm`) is by construction and has no group; the
negative vectors `C4.*`, `C5.*`, `C6.*` exercise it.

## 7. Measurements (M)

These are at the pin's row. The same leaf at the category 1 row (184 queries, GF(2^256)):
633,280 bytes, 1.39 s on one thread, 3.8 GB peak; `docs/parameters.md` section 2a.5.

Apple M5, 10 cores, 24 GB, shared; every run through `bench/run.sh` (refuses to start above
load 8, memory guard at 5,600 MB, `/usr/bin/time -l`); load 3.8 to 4.5 during the runs. 96-bit
query level and GF(2^128) (the pin's constants), SHA-256. Instance `valid-shape-1` (two real
spends). Median of 7 proofs. Raw: `bench/results/leaf-20261119.txt`, `rec-20261119.txt`,
`stages-20261119.txt`, `wallet-artefact-20261119.txt`, `wasi-20261119.txt`.

| Leaf, zero knowledge on | Rate 1/2 | Rate 1/4 | Rate 1/8 |
|---|---|---|---|
| Proof size | 394,288 B | 294,992 B | 275,792 B |
| Prove, 1 thread | 0.153 s | 0.176 s | 0.232 s |
| Prove, 4 threads | 0.095 s | 0.103 s | 0.117 s |
| Verify (native, includes the linear wiring evaluation) | 117 ms | 119 ms | 118 ms |
| Queries; opening index bits | 232; 18 | 142; 19 | 116; 20 |
| Peak resident, whole process with the circuit builder and the verifier | 1,090 MB | 1,116 MB | 1,258 MB |
| Rows of the circuit that verifies the **transparent** leaf proof, wiring claim deferred (C) | not run: about 5 GB estimated from the two others, too close to the 6 GB rule | 2,445,316 (1,435,406 AND, 625,291 BMUL, 384,619 ZERO) | 2,249,238 (1,500,700 AND, 345,059 BMUL, 403,479 ZERO) |

Transparent leaf at rate 1/8: 144,240 B, 0.034 s on one thread, verify 15 ms, 534 MB. Circuit
build 0.18 s, witness 6 ms, zero-knowledge setup 0.28 s.

The circuit that verifies the **zero-knowledge** leaf proof cannot be built at the pin: the
recursion crate verifies transparent proofs only (parameters task B-1). The evaluation's
stand-in with IMUL needed 3.55 M rows at leaf rate 1/8; this leaf, with 112,710 AND rows against
the stand-in's 68,848 AND and 14,848 IMUL, needs 2.25 M.

### Memory: 512 MB is not met

| Stage (rate 1/2, zero knowledge) | Resident |
|---|---|
| Circuit built (406,269 gates) | 279 MB |
| Zero-knowledge verifier set up (the wrapper circuit is built by running the verifier symbolically) | + 175 MB |
| Prover set up (key collection, transform domain) | + 196 MB |
| First proof | + 277 MB |

A process that loads the serialized prover (66.0 MB, of which the constraint system is
42.0 MB) and a ready witness, with no circuit builder: 618 MB after loading and **806 to 853 MB
peak** after proving (rate 1/2; 925 to 970 MB at rate 1/8; one thread or all threads makes no
difference). Loading by stage: file read 64 MB; constraint system 42 MB (and 32 MB for each
further copy; the verifier, the prover and the inner prover each hold one); verifier setup
+ 295 MB; prover setup + 262 MB. The same build compiled for `wasm32-wasip1` runs in Node 23
(one thread, no SIMD): transparent prove 0.33 s; zero-knowledge prove 1.29 s, verify 0.68 s,
834 MB of wasm memory with the builder in the process.

The evaluation's 1.06 GB is therefore about 0.81 to 0.85 GB without the builder. What remains
is inside the vendored prover and verifier: tasks L-2 to L-5.

## 8. Tasks

| # | Task | Files | Done when |
|---|---|---|---|
| L-1 | Margin under 2^17 committed words: Booth recoding of the three lane multipliers (rows per multiplier bit from 2 to 1.5), and one reduction less in the product stage by bounding the transform outputs | `src/lazy.rs`, `src/falcon.rs`, `src/ntt.rs` | at least 4,000 committed words free; all tests pass |
| L-2 | One shared constraint system: `Arc` in `IOPVerifier`, `IOPProver`, `ZKProver` | `vendor/binius64/crates/{verifier/src/verify.rs,prover/src/prove.rs,prover/src/zk_config.rs}` | `loadstages` shows one copy; VENDOR.md updated |
| L-3 | Prover without the verifier's structures: the wrapper circuit, its layout and the wiring table are built at release time and shipped as artefacts; the wallet does not run `ZKVerifier::setup` | `vendor/binius64/crates/verifier/src/zk_config.rs`, `spartan-frontend`, new `src/artefact.rs` | wallet process resident after loading under 250 MB |
| L-4 | Operand storage: the 2.9 M operand terms in one flat array with offsets instead of a vector per operand | `vendor/binius64/crates/core/src/constraint_system/` | constraint system under 16 MB resident |
| L-5 | Proving buffers: measure the pool's high-water mark per phase with the allocator instrumented; commit and fold without holding both codewords | `vendor/binius64/crates/{prover,iop-prover}` | peak of the wallet process under 512 MB at rate 1/2 natively and in wasm, or the measured floor with its cause |
| L-6 | Witness generation without the builder: ship the evaluation form of the circuit as an artefact | `vendor/binius64/crates/frontend/src/eval_form`, `src/witness.rs` | witness filled in a process that never constructs a `CircuitBuilder` |
| L-7 | Mode-1 circuit (C10, C11) on the same gadgets | `src/statement.rs`, new registry gadget | mode-1 vectors of `statement.json` and the remaining `prechecks.json` entry |
| L-8 | Browser and phone runs (wasm with simd128 and threads; Android, iOS) | `bench/` | the table above on devices |

## 9. The bundle node statements at specification 0.5.1 (`src/bundle.rs`, `src/bvirt.rs`, `src/node.rs`)

Sections 1 to 8 are the wallet (leaf) statement. This section is the statement of the node
circuits as built for specification 0.5.1 (`yugen-spec` tag `spec-0.5.1`, `d25a89c`; §15.2 to
§15.4, SPEC-207 to SPEC-213). Leaf circuits are unaffected by 0.5.1.

### 9.1 The published statement (both systems)

```
c(script) = 32 zero bytes                                     unclaimed, or a slot the node does not have
          = H_host-rec( Hvar_host-script(script) || LE16(0) ) claimed                     native::rec_cell
attr      = H_node-recs( c_A || c_I1 || c_I2 || c_T )         id 0x8a, 128-byte body      native::node_attr, bundle::node_recs
D         = H_bundle-node( depth || auth_mode || LE16(count) || content || attr || LE32(proofs) )   72-byte body, as before
bstmt     = D of the root
```

`H_node-recs` absorbs 132 bytes (frame 4, cells at offsets 4, 36, 68, 100): one Keccak-f; every
cell word straddles two lanes (`sponge::Stream::words`). Slots, in cell order: `A` (system A's
proof), `I1` and `I2` (system B's left and right Internal proofs), `T` (system B's Top proof):
`bundle::SLOT_A` .. `SLOT_T`. A node of 1 or 2 inputs has no `I2` (zero cell); a merge of one
has four zero cells. A record list of three scripts is `A`, `I1`, `T` (`native::node_cells`).

The payee table of the encoding (SPEC-213) is not a statement input: `tree::decode_tree` (`src/tree.rs`)
resolves every 2-byte index to its script, and every cell is hashed from script bytes. No circuit
reads the table or an index.

### 9.2 System B's four node statements

A published node is proved by two or three of B's proofs (`bvirt::native::split`: `k_L =
min(k, 2)`, `k_R = k - k_L`). The public words of every kind are as before 0.5.1 (the uniform
layout of parameters 17 and 21 to 24: the four words of the public block `E` or `D`, then the
keys, flags and claims); what changed is inside the hashes.

| Kind | Proves | Public block | Witness added at 0.5.1 | Hash bodies |
|---|---|---|---|---|
| internal-0 (`Statement::Internal0`, key `KI0`) | 1 or 2 leaves: PC-1, PC-2, `lpi` | `E = H_int(0x00 \|\| LE16(n_I) \|\| lpi_1 \|\| lpi_2 \|\| c)` | `c`, 4 words, free | body 99 bytes, 103 absorbed, one Keccak-f (67 before) |
| top-0 (`Statement::Top0`, key `K0`) | two internal-0 proofs; states the sub-bundle's `D` | `D`, with `attr = H_node-recs(c_A \|\| c_1 \|\| c_2 \|\| c_T)` | four cells, 16 words (before: one 4-word `host_rec`) | the two `E` recomputed with `c_1`, `c_2`; one more Keccak-f for `attr` |
| internal (`Statement::Internal`, key `KI`) | 1 or 2 published children: BC-3 on each | `E = H_int(0x01 \|\| LE16(k_I) \|\| cells_1 \|\| cells_2 \|\| c)` | `c`, 4 words, free | body 177 bytes, 181 absorbed, two Keccak-f (145 before) |
| top (`Statement::Top`, key `KM`) | two internal proofs; states the merge's `D` (BC-3, BC-4) | `D`, with `attr` as top-0 | four cells, 16 words (before: one 4-word `merge_rec`) | as top-0 |

`H_int` is the B-private framed hash of identifier `0xbf`. A position past `n_I` or `k_I` is
written as zeros; `c` is the last 32 bytes of the body in both forms.

### 9.3 BC-6, clause by clause

| Clause (§15.3) | Where | How |
|---|---|---|
| (a) every proof below the final one states a record cell chosen by its prover, so that the proof verifies for no other cell | `bvirt::internal_statement_with`, `internal0_statement` (`commit_cells`, `commit_leaves`) | `c` is four free witness wires hashed into `E`, the proof's public block; a proof for `E` is a proof for `c` |
| (b) the final proof computes `attr = H_node-recs(c_A \|\| c_1 \|\| c_2 \|\| c_T)` with `c_1`, `c_2` exactly the cells stated by the proofs in its left and right position | `bvirt::top_statement_with`, `top0_statement_with` (`bc6_cells`, `bundle::node_recs`) | the wires `recs[SLOT_I1]`, `recs[SLOT_I2]` enter both the recomputed commitment of their half (asserted equal to the slot's public block, P2) and `H_node-recs` |
| (b) `c_2` is 32 zero bytes when the node has no right proof, enforced | `bvirt::bc6_cells` | `c_2[i] AND NOT right = 0` for the four words, `right` the mask "`k_R > 0`" of `split`; the right slot is not compared in that case |
| (b) `c_A` and `c_T` are free | the same | `recs[SLOT_A]`, `recs[SLOT_T]` are witness wires read by `H_node-recs` only |
| (c) nothing else of the node's statement changes | `bundle::merge_statement_attr`, `node_digest` | the six cells, `bundle-list`, `bundle-kids`, BC-1 to BC-5 are 0.5.0's code |

What the circuits do not check, by the specification's BC-4: a script, the number of slots, that
a merge of one has four zero cells, that a cell is the hash of a template. The node recomputes
every cell and every `attr` from the encoding; a Top proof over other cells is a proof for
another `bstmt`. Consequence for whoever issues tasks: the Internal task of a merge of one, and
of an unclaimed slot, is built with a zero cell.

### 9.4 The other node statements

- `Statement::SubBundle` (the flat level-0 node, one proof a node): `attr` is four opaque
  witness words (BC-2). Its key is unchanged by 0.5.1.
- `Statement::Merge` (the flat merge with the lift mode): its own `attr` is the constant
  `H_node-recs` of 128 zero bytes (`native::unclaimed_attr`), so it proves unclaimed merges
  only. It is not a consensus key (`yugen-proofs/docs/ab-statement-equivalence.md`, decision
  D-7): the published merge's key is the top node's, `KM`.

### 9.5 Statement identifiers

A node's identifier carries the circuit name `uroot::node_name(auth_mode)`: `bundle/node/mode0`
(unchanged), `bundle/node/mode1`, `mode2`, `mode3`; the kinds of one mode differ in the key
digest. `uroot::record_for_mode` records a slot for a mode; `record_for` is mode 0.
