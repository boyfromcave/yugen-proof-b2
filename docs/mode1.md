# System B on Binius64: the mode-1 (recovery-key) wallet statement as built

The statement of the specification's section 11 for `auth_mode = 1`: C1 to C8 as in mode 0, C10
and C11 in place of C9, two spends and two outputs, as its own Binius64 circuit under the
statement name `wallet/mode1`. Written from the specification text (yugen-spec 0.3.2, commit
`01058da`: sections 3.2, 11, 13.1.4, 14) and its vectors; `yugen-ref/src` was not read and is not
a dependency. C0 and the choice of mode are the verifier prechecks PC-2 and PC-1, as in mode 0.
This document is the mode-1 companion of `docs/statement-layout.md`; what is not repeated here
(sponge, lanes, the membership path, the balance) is the mode-0 gadget unchanged.

## 1. What is built and where

| File | Content |
|---|---|
| `src/statement1.rs` | the circuit: `statement1::build(skip)`, the mode-1 groups `Group1`, the groups shared with mode 0 `SHARED_GROUPS`, the gadgets `be_limbs` and `lt_limbs` |
| `src/native1.rs` | native definitions used by mode 1 only: `H_rk`, `H_exit-tag`, `H_reg-leaf`, `rnode`, `RegRoot`, the 256-bit comparison, the empty subtree roots |
| `src/witness1.rs` | `Witness1::from_json` (the vector format of section 14), the native evaluation `Witness1::check` in the order of section 11.6 with the specification's labels, `public_for`, the witness words `Raw1`, `fill1` / `fill1_unchecked` |
| `src/prove.rs` | `WALLET_MODE1 = "wallet/mode1"`, `verify_wallet1_plain`, `verify_wallet1_zk`: PC-1 and PC-2 on the public inputs, then the proof (additive; nothing of mode 0 changed) |
| `src/witness.rs` | `hex_n` and `dec_u64` made `pub(crate)` (the only change to an existing definition) |
| `examples/leafbench1.rs`, `bench/mode1.sh` | the measurements of section 6 |
| `tests/wallet_mode1_vectors.rs`, `tests/wallet_mode1_mutation.rs`, `tests/node_mode1.rs` | sections 4 and 5 |

`src/bundle.rs` and `src/node.rs` are unchanged: no test showed a gap (section 5).

### Size

`CircuitStat` of `statement1::build(None)`, printed by `valid_mode1_vectors_prove_and_verify`
and by `leafbench1 stat`:

| Quantity | Mode 1 | Mode 0 (`docs/statement-layout.md`) |
|---|---|---|
| AND constraints | 91,966 | 112,710 |
| ZERO (linear) constraints | 971 | 18,700 |
| IMUL and BMUL constraints | 0 and 0 | 0 and 0 |
| Committed words (witness + internal) | 93,044 (1,322 + 91,722) | 130,684 (1,493 + 129,191) |
| Public words | 36 inout, 106 constants | 36 inout, 877 constants |
| Keccak-f[1600] permutations | 154 | 78 |

Both the AND rows and the committed words are above 2^16 (65,536) and within 2^17 (131,072):
the mode-1 leaf has the size of the mode-0 leaf (`log_witness_words` = 17) with 38,028 committed
words to spare. The test asserts the bound, 36 inout words, and that there is no IMUL or BMUL row.

### Public inputs

The same 36 words in the same order as mode 0: `anchor_root` (4), `nf_1` (4), `nf_2` (4), `cm_1`
(4), `cm_2` (4), `fee`, `vb_in`, `vb_out`, `m` (8), `auth_mode`, `reg_root` (4). `auth_mode` must
be 1 (group `Mode`). `reg_root` (P9) is read by C11. `m` (P7) is not read, as section 11.5 says;
it is a public word and the transcript binds it (test: a proof does not verify under another `m`).

### Witness words (1,322)

| Words | Content |
|---|---|
| 256 | `h[t]`, two coefficients per word (32-bit lanes), 14 bits each |
| per spend 347 | as mode 0: `dummy`, `dx`, `v`, `nk`, `rho`, `rcm`, `pos`, the four children of each of the 20 nodes, `salt`, `rkh` |
| per spend 173 | `rk` (4), `lo` (4), `hi` (4), `rpos` (1), `rpath` (40 siblings of 4 words, level 1 first) |
| per output 13 | `w`, `oauth`, `onkc`, `orcm` |

There is no nonce, no `s2` and no `s1`: the decoder does not read `sig_nonce` or `sig_s2_le16`
(section 14: ignored in mode 1).

### Hash schedule: 154 permutations

| Use | Permutations |
|---|---|
| as mode 0 without hash-to-point: `H_sig` (6 + 2), per spend `H_nkc`, `H_auth`, `H_cm` (2), `PRF_nf`, `H_nf-dummy`, `H_leaf` and 20 nodes; per output `H_rho`, `H_cm` (2) | 68 |
| per spend: `H_rk(rk)` | 2 × 1 |
| per spend: `H_exit-tag(nkc, rk)` | 2 × 1 |
| per spend: `H_reg-leaf(lo, hi)` | 2 × 1 |
| per spend: 40 nodes `SHA3-256(a, b, 59 67 00 74, l)`, 69 bytes, one block each | 2 × 40 |

## 2. Constraints of the specification, where they are

| Constraint | Group(s) | How |
|---|---|---|
| C0 | precheck | `Public::precheck` (PC-2) in `verify_wallet1_*`, before the proof; not in the circuit |
| C1 | `DummyBit`, `Mode`; PC-1 | `dummy_i >> 1 = 0`; `auth_mode = 1`; the verifier picks this circuit by the consensus mode and refuses with `P8` otherwise |
| C2 | `PosRange`, `RPosRange`; representation | `pos_i >> 40 = 0` and `rpos_i >> 40 = 0`, real or dummy; `v_i`, `w_j` are 64-bit words (a value of 2^64 or more has no encoding: decoder) |
| C3.i | `DummyValue`, `NfDummy` | as mode 0 |
| C4.i | `NfReal` | as mode 0; `sig_i = H_sig(0x01, enc(h), salt_i)` is still part of the opening, so `h` stays in the witness |
| C5.i | `PathChild`, `Root` | as mode 0 |
| C6.j | `OutputCm` | as mode 0 |
| C7 | `BalanceLow`, `BalanceCarry` | as mode 0 |
| C8 | `HWidth`, `HMax` | as mode 0: 14 bits, and `h + 4095` does not reach 2^14 |
| C9 | | mode 0; not in this circuit |
| C10.i | `RecoveryKey` | `rkh_i = H_rk(rk_i)` word by word under `1 - dummy_i` |
| C11.i | `RegLow`, `RegHigh` | `t_i = H_exit-tag(nkc_i, rk_i)` with the `nkc_i` of C4; `lo_i`, `t_i`, `hi_i` byte-reversed word by word into big-endian limbs (`be_limbs`), compared limb by limb from the least significant (`lt_limbs`: `lt = lt_k xor (eq_k and lt)`); each verdict equals 1 under `1 - dummy_i` |
| C11.i | `RegRoot` | `H_reg-leaf(lo_i, hi_i)`, then 40 levels: bit `l - 1` of `rpos_i` as an all-ones or all-zero mask swaps the node below and the sibling (`swap = mask and (cur xor sib)`), `rnode(l, first, second)`; the result equals `reg_root` under `1 - dummy_i` |

**No data-dependent control flow.** Every proof computes both branches of both spends: the dummy
nullifier, the real opening with its membership path, `H_rk`, the exit tag, both comparisons and
the whole 40-level registry path. `dummy_i` only selects which conditional equalities bind, and
the bits of `rpos_i` only enter AND masks. The 154 permutations, every shift and every mask are
the same for every witness. A dummy spend's `rk`, `lo`, `hi`, `rpath` are free and its `rpos` is
bound by C2 only (section 11.2, last paragraph; vectors `recovery-dummy-*-unused-registry-is-free`
and `recovery-dummy-*-reg-pos-2^40`).

## 3. The verifier

`verify_wallet1_plain` / `verify_wallet1_zk(leaf, consensus_auth_mode, public, proof)`:
`Public::precheck(consensus_auth_mode)` (PC-1: P8 equals the consensus mode and is 0 or 1; PC-2:
`nf_1 != nf_2`), then `P8` unless the consensus mode is 1, then the proof under the statement
identifier of `wallet/mode1` (name, digest of the constraint system, transparent or zero
knowledge, parameter row). The two modes differ in the name and in the constraint-system digest;
each alone separates them (test `a_proof_of_one_mode_is_not_a_proof_of_the_other`).

## 4. Tests and results

Run on 2026-11-19 on branch `mode1`, default build (the pin's field and row), with
`nice -n 10 cargo test -j 3 --test <file> -- --nocapture --test-threads 1`. Every test listed
passed.

| Test | What it shows |
|---|---|
| `wallet_mode1_vectors: valid_mode1_vectors_prove_and_verify` | the 6 valid mode-1 vectors (`valid-shape-6`, `recovery-valid-note-and-dummy`, `recovery-valid-dummy-and-note`, `recovery-dummy-1-unused-registry-is-free`, `recovery-dummy-2-unused-registry-is-free`, `boundary-mode-1-registry-positions`): the native evaluation accepts and reproduces the public inputs; the circuit is satisfied (evaluation assertions and a replay of every compiled constraint); each proves and verifies through `PlainLeaf` and `ZkLeaf` at rate 1/8; no proof verifies under a changed `fee`, `reg_root` or `m`; a transparent proof is not a zero-knowledge proof or the reverse; with consensus mode 0 the verifier refuses by `P8` |
| `wallet_mode1_vectors: negative_mode1_vectors_are_refused` | all 36 negative mode-1 vectors: 2 have no encoding (decoder: `v + 2^64`, both spends), 1 by PC-2 (`same-note-spent-twice-recovery`), 33 by the constraints at witness level with the native evaluation naming the vector's own label; one vector per label (16 labels: C1, C2, C3.1, C3.2, C4.1, C4.2, C5.1, C5.2, C6.1, C6.2, C7, C8, C10.1, C10.2, C11.1, C11.2) also through a real proof attempt. Route of all 16: the prover emitted bytes and the verifier refused them. The 89 vectors of other modes are refused by PC-1 |
| `wallet_mode1_vectors: prechecks_mode1` | `prechecks.json`, 15 entries: every verdict matches. The three whose public inputs are of mode 1 are proven with the mode-1 circuit: `valid-shape-6` (`accept`: verifies), `same-note-spent-twice-recovery` (`C0`) and `mode-1-proof-where-consensus-is-mode-0` (`P8`): the proof itself verifies and the precheck refuses. Entries of mode 0 with consensus mode 1 (`mode-0-proof-where-consensus-is-mode-1`) are refused by `P8` before any proof is read |
| `wallet_mode1_vectors: a_proof_of_one_mode_is_not_a_proof_of_the_other` | a mode-0 proof (`valid-shape-1`) does not verify under the mode-1 verifier, with its own public words or with the mode word set to 1, and the reverse for a mode-1 proof (`valid-shape-6`); each circuit under the other's statement name refuses its own proof; the whole verifiers refuse by `P8`; the same pair with zero knowledge |
| `wallet_mode1_mutation` (4 tests) | section 5 |
| `node_mode1` (4 tests) | section 5.2 |
| `bundle_statement` (6), `node_main` (2), `wallet_vectors` (3) | rerun unchanged after the mode-1 commits: pass |

Not run: the remaining test files of the repository (`batch`, `falcon`, `field256`, `ntt`,
`stamp`, `transcript_binding`, `wallet_mutation`, `wallet_prove`, `zk_*`); the `cat1` build; the
WASI build. Mode 1 touches none of their sources.

## 5. Mutation pass

### 5.1 The leaf (`tests/wallet_mode1_mutation.rs`)

`every_mode1_constraint_group_is_live`: for each of the 18 groups the mode-1 circuit has (13
shared with mode 0, 5 of its own) a faulty instance that (a) the full circuit refuses with an
assertion of that group and of no other group, (b) the circuit built without the group
(`statement1::build(Some(skip))`) accepts at witness level, and (c) proves under the mutant with
a proof that verifies (`PlainLeaf`, rate 1/2). `faults_carry_the_label_of_their_constraint`
checks the label the native evaluation gives the same fault. Base vectors:
`recovery-valid-note-and-dummy` (ND) and `recovery-valid-dummy-and-note` (DN). Result: 18 of 18.

| Group | Constraint | Fault | Label |
|---|---|---|---|
| `Mode` | C1 | ND with `auth_mode = 0` | C1 |
| `DummyBit` | C1 | `dummy_1 = 2` in the witness word (bit 0 clear: reads as real everywhere else) | C1 |
| `PosRange` | C2 | bit 40 of `pos_1` set | C2 |
| `RPosRange` | C2 | bit 40 of `rpos_1` set | C2 |
| `DummyValue` | C3 | the dummy's value is 1 and the fee is raised by 1 | C3.2 |
| `NfDummy` | C3 | one bit of `dx_2` | C3.2 |
| `NfReal` | C4 | DN, one bit of `nf_2` (which no output reads) | C4.2 |
| `PathChild` | C5 | another digit of `pos_1` at level 5 over the same nodes | witness words only |
| `Root` | C5 | one bit of `anchor_root` | C5.1 |
| `OutputCm` | C6 | one bit of `cm_2` | C6.2 |
| `BalanceLow` | C7 | fee plus 1 | C7 |
| `BalanceCarry` | C7 | `fee` and `vb_out` each plus 2^63: equal modulo 2^64 | C7 |
| `HWidth` | C8 | bit 15 of a coefficient lane set: the key encoding and `HMax` do not see it | witness words only |
| `HMax` | C8 | a real note made for `h[t] + q` (the non-canonical encoding of the same key), public inputs reopened | C8 |
| `RecoveryKey` | C10 | one bit of `rk_1`; the new tag is still inside the vector's range leaf (0, 2^256 - 1) | C10.1 |
| `RegLow` | C11 | `lo_1 = t_1`, registry root reopened for that leaf | C11.1 |
| `RegHigh` | C11 | `hi_1 = t_1`, registry root reopened for that leaf | C11.1 |
| `RegRoot` | C11 | one bit of `reg_root` | C11.1 |

Two gadgets that have no group of their own:

- `registry_comparison_is_strict_and_big_endian`: `lt_limbs(be_limbs(x), be_limbs(y))` against
  the native comparison on 198 ordered pairs (equal values, the extremes, pairs that first
  differ at each of the 32 bytes with later bytes arguing the other way): the true verdict is
  accepted and the false one refused.
- `registry_path_reads_every_bit_of_rpos`: instances at five positions (0, 2^40 - 1, two
  alternating patterns, one mixed) are accepted, and each with one bit of `rpos` flipped (200
  cases) is refused through `RegRoot` alone.

### 5.2 The mode byte through the node circuits (`tests/node_mode1.rs`)

The slots are public words only, as in `tests/node_main.rs`; the leaves are the public inputs of
the 6 valid mode-1 vectors and of the valid mode-0 vectors.

| Test | What it shows |
|---|---|
| `a_mode1_sub_bundle_statement_holds_over_mode1_leaves_and_no_other` | `sub_bundle_statement` in mode 1 at capacities 1, 4, 16 holds over mode-1 leaf public words with the native mode-1 digest, and not with the mode-0 digest of the same leaves; the mode-0 circuit holds for neither. A mode-0 leaf (a valid mode-0 vector, and a mode-1 leaf with its mode byte cleared) in a used slot, and in an unused slot: refused with a `PC-1` assertion and no digest assertion; the circuit without `pc1` accepts. The reverse (a mode-1 leaf in a mode-0 sub-bundle). 20 mixed cases |
| `a_mode1_merge_statement_takes_mode1_children_only` | `merge_statement` in mode 1 over two mode-1 sub-bundles: the native mode-1 merge digest holds, the mode-0 one does not; a child digest made with the other mode in a used slot (0, 1) and in the unused slot (2) is not the digest the circuit recomputes, and the reverse under mode 0 |
| `a_mode1_sub_bundle_main_takes_mode1_leaves_only` | `NodeMain` sub-bundle in mode 1 (capacity 4; counts 1, 3, 4): digest equals the native one; a mode-0 leaf in a used and in an unused slot is refused and accepted without `pc1`; the reverse |
| `a_mode1_merge_main_merges_and_lifts_mode1_children_only` | `NodeMain` merge in mode 1: merge digest equals the native one, a lift keeps the mode-1 digest; a child whose digest was made with mode 0, in each slot, is refused and accepted without `child_binding`; a lift of a mode-0 node is refused by the mode-1 circuit (accepted without `child_binding`), a lift of a mode-1 node is refused by the mode-0 circuit |

No gap was found: PC-1 is asserted for every slot, used or unused, against the circuit's own
constant mode, and the mode byte enters every node digest, so `src/bundle.rs` and `src/node.rs`
are as on `main`.

## 6. Measurements

The mode-1 leaf, default build (the pin's field and its row `Pin96`: 116 queries at rate 1/8),
vector `valid-shape-6` (two real spends), `target/release/examples/leafbench1`.

| Quantity | Transparent | Zero knowledge |
|---|---|---|
| Proof bytes, rate 1/8 | 144,176 | 279,440 |
| Prove time, 1 thread | not run | not run |
| Prove time, 4 threads | not run | not run |
| Verify time | not run | not run |
| Peak memory footprint | not run | not run |

Other quantities of the row (`leafbench1 stat`): `log_witness_words` 17; FRI at rate 1/2, 1/4,
1/8: 2, 2, 3 oracles, 13, 14, 15 index bits, 232, 142, 116 queries; operand terms of all
constraints 3,113,587.

The proof sizes are from one run each on one thread, taken outside the load gate: a proof's
length does not depend on the load, and the times of those runs were discarded. Times and the
peak memory footprint were **not measured**: `bench/mode1.sh` refuses to start while the 1-minute
load is 8 or more, and from 06:59 to 08:07 on 2026-11-19 it never opened (load between 9 and
90, other work on the machine).

Task M-0. Run, each when the gate opens:

```
cargo build -j 3 --release --example leafbench1
for th in 1 4; do for k in plain zk; do
  RAYON_NUM_THREADS=$th bench/mode1.sh bench/results/mode1-20261119.txt prove 3 $k 3
done; done
```

Acceptance: four `PROVE` lines (median prove and verify time of three proofs) with the
`peak memory footprint` line of `/usr/bin/time -l` for each, entered in the table above. Nothing
in these figures carries to another field size or security level; they are the pin's row only.

## 7. Specification findings for mode 1 (0.3.2)

No statement of the specification about mode 1 was found wrong: every mode-1 vector and precheck
entry has the recorded verdict under a circuit written from the text alone. Points the text
leaves open, each with a text fix:

| # | Where | Finding | Fix |
|---|---|---|---|
| M1-1 | 11.5 | "the device that holds the recovery keys produces the whole proof" does not say what else that device needs. C4 still opens `sig_i = H_sig(0x01, enc(h), salt_i)`, so the mode-1 prover needs the Falcon public key `h` (897 bytes) and each note's `salt_i`, besides `nk_i`, the opening and `rk_i`. | List the mode-1 prover's inputs in 11.5 and say that `h` is public-key material only |
| M1-2 | 11.2, 11.3 | `h` is in the mode-1 witness with no "used when" row. With two dummy spends it is bound by C8 alone; with two real spends both must open under the same `h` although nothing in mode 1 signs. The text implies both but states neither. | One sentence in 11.2: in mode 1 `h` is used when a spend is real, one `h` for both spends, and C8 holds always |
| M1-3 | 11.3 C11, 13.1.4 | "The values `0x00…00` and `0xff…ff` are not valid tags" has no constraint and needs none (`lo < t < hi` is strict and no leaf has `lo` below zero or `hi` above the maximum), and `lo < hi` is not required separately. The reader has to derive both. | Say so in C11 |
| M1-4 | 14 (SPEC-66) | The minimal representations give "`pos_i` and `rpos_i` 40 bits (or 20 base-4 digits, or one-hot selectors)". The registry tree is binary: `rpos_i` is 40 direction bits; the base-4 form is that of `pos_i` only. | Split the sentence |
| M1-5 | 13.1.4 sizing | "Depth 40 costs 8 more `reg-node` hashes per real spend" holds for a native evaluation. A circuit has no data-dependent control flow and pays the 40 hashes for both spends, real or dummy: 86 of this circuit's 154 permutations are C10 and C11. | "per spend" |
| M1-6 | 14 | The vector `auth-mode-1-without-recovery-keys` is described only in passing ("a mode-0 instance with P8 set to 1"). Its label C10.1 depends on the evaluation order of 11.6 (C11.1 fails too). | Record in the vector, or in 14, that the label is the first in the order of 11.6 |

## 8. Open tasks

| # | Task | Acceptance criterion |
|---|---|---|
| M-1 | Mode-1 leaf under the `cat1` build | the tests of section 4 pass with `--features cat1`; measurements of section 6 repeated at that row |
| M-2 | Mode-1 leaf proofs inside a stamped sub-bundle (real leaf proofs in the slots, not public words only) | a mode-1 sub-bundle of real mode-1 leaf proofs proves and verifies; a mode-0 leaf proof in a slot has no satisfying assignment |
| M-3 | Wallet artefact path for mode 1 (`leafbench artefact` / `wallet` equivalents) and the WASI build | the mode-1 prover loaded from artefacts proves a valid vector; same on `wasm32-wasip1` |
| M-4 | Merge of this document's tables into `docs/statement-layout.md` (line "Mode 1 is not built", task L-7, the `prechecks` row) | done by the lead architect at merge |
