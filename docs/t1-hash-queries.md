# Task T-1: the hash queries of system B's verifiers, counted on the code path

Task T-1 of `yugen-proofs/docs/decision-qrom-counting.md` section 7.6 (items 1 to 10, revision
10.1) and 7.7, for proof system B as built at commit `543c808`. Build: cargo features
`cat1t,blake3` (256-bit challenges, BLAKE3 Merkle hash, SHA-256 challenge-input keys, SHAKE256
streams), cap layer 5. Machine-readable lines: `bench/results/t1-kq-20261120-p.txt`. Tests:
`tests/t1_hash_queries.rs`. Counters: VENDOR.md change 45.

**Provenance.** The definitions are Published and taken through the record: `k_q = 2 N_msg + n_B +
q_IOP (1 + floor(log2(2 max(1, l_max))))`, `c = N_msg max(1, m)` and `c' = max(2, c) + n_J + 1` are
Definition I.1 and the preamble of Theorem 6.6 of [SG26] = Sharp and Grubbs, "Faster and Smaller
Anonymous Credentials from Standardized Signatures", ePrint 2026/2615; the hypothesis "the verifier
makes at most `k_q` hash queries" is Theorem 6.6 (2); all as `decision-qrom-counting.md` section 7
reads them. This repository did not read the paper. The counting method (where a call is counted,
what a record is, the largest count of a shape, the tests) is **Original (the Ycash developers,
2026)**, first in this document and commit `543c808`, unreviewed. It relates to the query-group
counts of `docs/parameters.md` 16.9 (Original, the Ycash developers) and to no paper of the
reference directory (none was consulted for it).

## 1. What is counted, and how

A **query** is one evaluation of one domain part of the oracle on a whole input (item 2 of the
task): one SHA-256 of a challenge input (a *key*), one SHAKE256 stream point, one BLAKE3
`derive_key` of a leaf, one BLAKE3 `derive_key` of a node; however many compressions or
permutations it takes.

| Kind | Native verifier: where it is counted | In-circuit verifier: where it is counted |
|---|---|---|
| (a) key | every `Event::Key` of the transcript's trace (`vendor/binius64/crates/transcript/src/fiat_shamir/spbcs.rs:297`: the running SHA-256 state is cloned and finalised) | every `SpbcsGadget::open` (`crates/recursion/src/challenger.rs:305`, `running.digest()`) |
| (b) stream point | every `Event::Stream` (one `Reader::open` a key, `spbcs.rs:299`) | the same `open` (one SHAKE256 state a message); its Keccak-f permutations are counted beside it |
| (c) final digest of a merge | none exists: the transcript is one running input in a total order (`spbcs.rs`, `Core`); `VerifierTranscript::finalize` (`crates/transcript/src/transcript.rs:72`) only checks that the tape is empty. `n_B = n_J = 0` | none: the gadget has no merge operation |
| (d) leaf | `BinaryMerkleTreeScheme::compute_leaf_digest` (`crates/iop/src/merkle_tree/scheme.rs`) | each leaf gadget emitted in `crates/recursion/src/merkle.rs` (`verify_opening`, `verify_opening_2x`, `verify_vector`) |
| (e) node | each `compress` call of `fold_to_root` (a cap layer or a full vector folded to its root) and of `verify_opening` (the path to the cap layer) | each node gadget emitted in `merkle.rs` (`verify_opening`, `verify_opening_2x`, `fold_to_root`) |

The counters are thread-local and off unless started; no gate, absorbed byte, challenge or verdict
reads them (`tests/spbcs_vectors.rs` passes on the unchanged vector).

**Records.** `q_IOP` is the number of opening records the verifier checks: every place of every
multi-opening (`recv_openings`: the `q` query places of each opened tree; in a slot the `P = u
ceil(q / u)` places, padded and repeated places included, 7.7) plus every leaf of the terminal
codeword, which is received in full and whose tree is rebuilt (`recv_committed_vector`:
`2^(log2 leaves)` records). `l_max` is the largest leaf count of any committed tree.

**The largest count of a shape.** The numbers of verifier messages, prover messages, trees, places
and stream bytes are fixed by the shape: the verifier's control flow reads no proof data (two
proofs under different salts give identical counts, test `a_native_verifiers_calls_are_counted_and_bounded`;
four node proofs and two leaf proofs of the recorded chain give the reported figures). The one
count that depends on the proof is the native Merkle count: a repeated query index is opened once
(VENDOR.md change 34), so a sample is at or below the largest count, which is reported by formula:
for a tree of `2^d` leaves with cap layer `cap`, `min(q, 2^d)` leaf queries and `2^cap - 1 +
min(q, 2^d) (d - cap)` node queries; for the terminal vector `2^d` and `2^d - 1`. The test asserts
that the counted calls of each sample equal the same formula at the sample's number of distinct
indices. An in-circuit verifier has a fixed circuit: it hashes every place, repeated or not, and its
count is the same on every proof. Its *distinct* queries (parameters 16.9) are those of the `q`
queries.

**What the in-circuit count is taken on.** The slot's circuit is recorded by the code that made
the stored slot (`ZkRecording::record_with`, `PlainRecording::record_with_parts`); the tests assert
that the group circuit recorded while counting is byte for byte the stored one (`target/u2/slot.grp.cs`,
`uslot.grp.cs`). The residue's gadgets are counted once, a group's once a group.

**What the native node count is taken on.** The verifier with the wiring deferred, on the stated
sizes and constants of `target/u2/upad.bin` (what such a verifier reads of a system), under the
identifier that carries the key the proof's own public words state for its kind: reduction,
opening, end of tape, all accepting on `unode0` and `ug1` to `ug3`. The evaluation of the wiring
claim (`wiring::verify_with`, field arithmetic, no hash call) is not repeated here; `recbench
ufinal` accepted the same proofs with it (`target/logs/u2-chain.log`).

## 2. Fields of a line

`system`, `shape` (`leaf`, `node`, with `-candidate-m10` for the candidate rows;
`node-main-inner-level0`, `-merge` for the batching transcript inside a node's main circuit),
`verifier` (`native`; `in-circuit`: evaluations of the slot; `in-circuit-distinct`: its distinct
queries, printed where they differ; `in-circuit-host`), `stack` (log2 of the elements of the
largest committed oracle), `rate`, `queries` (`q`), `unit` (queries a group; 0 natively), `j_v`,
`j_p`, `n_msg`, `m`, `n_b`, `n_j`, `q_iop` = `query_records` + `vector_records`, `trees` (opened at
the query places), `log2_l_max`, `path` = `1 + floor(log2(2 l_max))`, `k_q`, `c`, `c_prime`, the
counts `keys` (a), `streams` (b), `finals` (c), `leaf` (d), `node` (e) (the sample's calls natively,
the evaluations in circuit), `leaf_max`, `node_max` (largest over the shape's proofs), `total_max`
= (a) + (b) + (c) + largest (d) + largest (e), `stream_min`, `stream_max` (item 5), the digest
bytes of each part, `provenance`, `commit`.

## 3. The certified row: 192 queries at rate 1/8, cap layer 5

Oracles as `(log2 leaves, elements a leaf, salt elements, cap layer)`:

- **Leaf proof** (zero-knowledge wallet leaf, mode 0): `(20, 2, 2, 5)`, `(21, 2, 2, 5)`, `(18, 8, 2,
  5)`, `(15, 8, 2, 5)`, `(12, 8, 2, 5)`, `(10, 4, 2, 5)` opened at the query places, and the terminal
  codeword `(3, 128, 0)` opened in full: 7 oracles, 6 trees, `l_max = 2^21`.
- **Node proof** (level 0 and merge: one verifier): `(21, 16, 0, 5)`, `(18, 8, 0, 5)`, `(15, 8, 0,
  5)`, `(12, 8, 0, 5)`, `(10, 4, 0, 5)` and the terminal `(3, 128, 0)`: 6 oracles, 5 trees, `l_max =
  2^21`. The node is the recorded chain's: 2^22 AND rows stated, capacities 1 and 1.

| | Leaf, native | Leaf slot (96 groups of 2) | Node, native | Merge slot (39 groups of 5), evaluations | Merge slot, distinct |
|---|---|---|---|---|---|
| `|J_V|` | 127 | 138 | 143 | 143 | 143 |
| `|J_P|` | 127 | 138 | 143 | 143 | 143 |
| `N_msg` | 254 | 276 | 286 | 286 | 286 |
| `m` | 1 | 1 | 1 | 1 | 1 |
| `n_B`, `n_J` | 0, 0 | 0, 0 | 0, 0 | 0, 0 | 0, 0 |
| Query places a tree | 192 | 192 | 192 | 195 (3 repeated) | 192 |
| `q_IOP` (places + terminal leaves) | 1,152 + 8 = 1,160 | 1,160 | 960 + 8 = 968 | 975 + 8 = 983 | 983 |
| `1 + floor(log2(2 l_max))` | 23 | 23 | 23 | 23 | 23 |
| **`k_q`** | **27,188** | **27,232** | **22,836** | **23,181** | 23,181 |
| `c`, `c'` | 254, 255 | 276, 277 | 286, 287 | 286, 287 | 286, 287 |
| (a) keys | 127 | 138 | 143 | 143 | 143 |
| (b) stream points | 127 | 138 | 143 | 143 | 143 |
| (c) final digests | 0 | 0 | 0 | 0 | 0 |
| (d) leaf, largest | 1,160 | 1,160 | 968 | 983 | 968 |
| (e) node, largest | 12,865 | 12,865 | 9,954 | 10,107 | 9,954 |
| (d), (e) of the sample | 1,133, 12,715 (`leaf-3-0`) | fixed | 948, 9,841 (`unode0`) | fixed | fixed |
| All queries, largest | 14,279 | 14,301 | 11,208 | 11,376 | 11,208 |
| `2 N_msg + n_B` | 508 | 552 | 572 | 572 | 572 |
| `q_IOP x 23` | 26,680 | 26,680 | 22,264 | 22,609 | 22,609 |
| Stream bytes a message: shortest, longest | 32, 800 | 32, 800 | 32, 800 | 32, 800 | 32, 800 |
| Digest bytes: key, leaf, node, write-back | 32, 32, 32, 32 | the same | the same | the same | the same |

Both inequalities of item 3 hold in every column with room: (a) + (b) + (c) is `2 |J_V|`, at most
`2 N_msg`; (d) + (e) is 14,025 (leaf) and 11,090 (merge slot) against 26,680 and 22,609, because a
path stops at the cap layer (16 node queries from the deepest leaf, not 22) and the short trees
are shorter still.

**The leaf slot makes 11 verifier messages more than the native leaf verifier.** A slot that defers
the wrapper's public contribution reduces it by a sumcheck "on the transcript past the end of the
proof" (`crates/recursion/src/zk.rs:1162`, `public_sumcheck`): 11 rounds, each a key and a stream
point of the same running input, whose prover messages are words of the host's witness. They are in
the slot's `N_msg` (276) and not in the native verifier's (254). The larger figure is the leaf
shape's: `k_q = 27,232`.

**The node main's inner batching transcript** (protocol P-sh, `src/pbatch.rs`; one in-circuit
transcript in the node's own circuit, zero salt, empty statement; it is a computation of the node
prover's witness, not a query of the verifier of any proof):

| Main | Groups (variables, sets) | `n_max` | Verifier messages = keys = stream points | Stream bytes a message | Leaf, node queries |
|---|---|---|---|---|---|
| Level 0 (capacity 1) | (57, 1), (29, 3), (28, 3), (36, 3) | 57 | 59 = `n_max + 2` | 32 | 0, 0 |
| Merge (capacity 1) | the four, (68, 1), (68, 1) | 68 | 70 = `n_max + 2` | 32 | 0, 0 |

`Schedule::verifier_messages` (`src/pbatch.rs`) is `1 + n_max + [mu]`; the test asserts the gadget
opened exactly that many messages and one Keccak-f each. The count does not depend on the capacity
(the claims of every slot are absorbed before `alpha`).

## 4. The other rows (no proof replayed)

Each slot was recorded at the row and counted (`recorded-not-replayed`); the native figure is the
formula of section 1 on the same recording (`by-formula-not-run`), which the test checks against
the counted native figures at the certified row. The node is of the stated sizes of the recorded
chain. Candidate rows are made as `recbench qleaf` makes them in this build (row level
`Cat1Johnson`, `m = 10`); nothing was proven at them.

| Row | Shape | `q`, unit, places | Trees, `log2 l_max` | `N_msg` (slot) | `q_IOP` (slot) | `k_q` native | `k_q` slot |
|---|---|---|---|---|---|---|---|
| 1/2, 385 | leaf | 385, 2, 386 | 5, 19 | 276 | 1,932 | 40,975 | 41,124 |
| 1/2, 385 | node | 385, 5, 385 | 4, 20 | 286 | 1,542 | 34,496 | 34,496 |
| 1/4, 235 | leaf | 235, 2, 236 | 6, 20 | 276 | 1,420 | 31,616 | 31,792 |
| 1/4, 235 | node | 235, 5, 235 | 5, 21 | 286 | 1,179 | 27,689 | 27,689 |
| 1/16, 174 | leaf | 174, 2, 174 | 6, 22 | 276 | 1,060 | 25,948 | 25,992 |
| 1/16, 174 | node | 174, 5, 175 | 5, 22 | 286 | 891 | 21,836 | 21,956 |
| candidate 1/8, 111 | leaf | 111, 2, 112 | 6, 21 | 276 | 680 | 16,010 | 16,192 |
| candidate 1/8, 111 | node | 111, 5, 115 | 5, 21 | 286 | 583 | 13,521 | 13,981 |
| candidate 1/16, 82 | leaf | 82, 2, 82 | 7, 22 | 276 | 590 | 14,668 | 14,712 |
| candidate 1/16, 82 | node | 82, 4, 84 | 6, 22 | 286 | 520 | 12,764 | 13,052 |

## 5. Comparison with the calculator

The calculator's `k_q` (`yugen-proofs/soundness`, `category.b_counts`; `CAT1_KQ`, `JOHNSON_KQ` of
`src/params.rs`) is `2 x 1,200 + 6 x places x (2 + 28 + rate)`: the row budget of 600 verifier and
600 prover messages, six trees, every record a path in a tree of `2^(28 + rate)` leaves (test
`the_reported_k_q_is_below_the_calculators` asserts the constants are this formula).

| Row | Calculator `k_q` (`params.rs`; with padded places, 7.7) | Largest measured `k_q` (shape) | Measured at or below |
|---|---|---|---|
| **1/8, 192 (certified)** | 40,416 (41,010 at 195 places) | **27,232** (leaf slot); node 23,181 | **yes** |
| 1/2, 385 | 74,010 (74,940 printed by the calculator) | 41,124 (leaf slot) | yes |
| 1/4, 235 | 47,520 | 31,792 (leaf slot) | yes |
| 1/16, 174 | 37,896 | 25,992 (leaf slot) | yes |
| candidate 1/8, 111 | 24,378 (25,170) | 16,192 (leaf slot) | yes |
| candidate 1/16, 82 | 19,128 (19,536) | 14,712 (leaf slot) | yes |

**No measured `k_q` exceeds the calculator's.** Where the estimate is high: `N_msg` is 254 to 286
against 1,200; `m` is 1 against 2 (so `c'` is 255 to 287 against 2,401); a path is charged 23
queries against 33; a node proof opens five trees, not six. Where it is low: the terminal
codeword's 8 leaves (2 to 16 by rate) are opening records the estimate does not list.

**Limits of the comparison.** (i) The node is the built one (2^22 AND rows, `l_max = 2^21`). A node
of other stated sizes is another shape with its own trees and messages and needs its own line; the
calculator's assumption for the largest node (six trees, `l_max = 2^(28 + rate)`) is not checked
for it here. Charging the measured records the calculator's path of 33 gives `552 + 1,160 x 33 =
38,832` (leaf slot) and `572 + 983 x 33 = 33,011` (merge slot), both below 40,416; that is a
formula, not a count of a larger node. (ii) `soundness/rev9_rows.py` run against the calculator as
it stands (revision 10.1) prints `DIFFERS` at three rows: the calculator now carries the padded
figures 74,940, 25,170 and 19,536 where `src/params.rs` carries revision 9's 74,010, 24,378 and
19,128 (query counts equal). (iii) The calculator's check of a reported line (`hashterm.check_report`)
refuses `N_msg` below `2 x 600` and `k_q` below `4 x 600 + 2 x` drawn positions: the true figures
(`N_msg` 254 to 286) are below the first floor, so these lines are refused until the floor reads
the listed rounds of the shape rather than the row budget.

## 6. Items 5 to 10

**Item 5, stream lengths.** Bytes the challenges of each verifier message read (`Event::Stream`
natively; the gadget's cursor in circuit), in order.

- Leaf, native (127 messages): 448, 64, 17 x 32, 128, 54 x 32, 256, 9 x 32, 256, 576, 40 x 32,
  800. The slot reads the same and then 11 x 32.
- Node (143 messages, native and slot alike): 640, 20 x 32, 608, 64, 22 x 32, 128, 60 x 32, 256,
  13 x 32, 288, 21 x 32, 800.
- Shortest 32 bytes (one field element), longest 800 = 32 + 4 x 192 (one element and the 192
  indices of the query message). So `b + e = 32`, `e = 0`. At the other rows the longest is `32 +
  4 q` or the largest element run (the lines' `stream_max`). The write-back always takes the
  stream's first 32 bytes, which are also the first challenge's bytes.

**Item 6, hash calls outside the four parts.**

- *Native verifier, per proof:* none. No file of `crates/verifier`, `crates/spartan-verifier`,
  `crates/iop`, `crates/ip` computes a digest outside `merkle_tree/scheme.rs` and the transcript
  (searched for SHA-256, BLAKE3, Keccak and `Digest` uses). A `VerifierTranscript` is created
  unbound and absorbs 85 bytes into a SHA-256 state that is dropped at `bind_statement` without
  being finalised: no evaluation.
- *Per circuit, when a key is made (not per proof):* (1) the verifying-key digest of a constraint
  system, `src/prove.rs:55`: with `blake3`, plain BLAKE3 (hash mode, no key, no context) of the
  serialised system (the field's comment says SHA-256; the identifier's constant
  `"hash-suite:sha256;"`, `src/prove.rs:81`, is unchanged too). Separation from leaves and nodes:
  BLAKE3's own mode flags (`derive_key` against hash mode). (2) The key digest of a stamped node,
  `src/stamp.rs:761` and `:747`: SHA-256 of `"YugenProofB2/stamped/v1[/private-first]"` or
  `".../padded"`, then fixed-width fields; it contains SHA-256 of main's serialised system with no
  prefix (`src/stamp.rs:763`). (3) The label of the batching step, `src/pbatch.rs:149`: SHA-256 of
  `"Yugen/B/node-batching/P-sh"`, version, schedule, claim counts; one constant of the node circuit.
  Separation from a challenge input (SHA-256 too): a challenge input begins `0x20 || "Yugen/spBCS/B/v1"`;
  (2) and (3) begin with `0x59` (`Y`); the unprefixed digest of (2) begins with the serialisation
  version of a constraint system (read as little-endian 10 by a survey of `crates/core`, not
  re-derived here): distinct from `0x20` today, with no tag of its own.
- *Final verifier's caller:* the statement digest it compares the public words with,
  `Cells::digest` through `src/native.rs:40` (`framed`): SHAKE256 of `59 67 00 id || body`, one a
  check (`recbench ufinal`). A stream point is SHAKE256 of `0x23 || key || salt`: first bytes differ.
- *Host circuit (a node's main), in circuit:* the statement hashes of the bundle, SHAKE256 of
  `59 67 00 id || body` (`src/sponge.rs:111`): the leaf public-input digest (`src/bundle.rs:145`),
  the list digest (`:250`), the node digest (`:309`). Their number a node was read in the source by
  a survey (one leaf digest a leaf, one list digest, one node digest a child and one for the node)
  and was **not established** by a counter here. Separation as above (`0x59` against `0x23`).
- *The slot circuits* hold the transcript gadget and the Merkle gadgets only.

**Item 7, `m_i` and the items of a challenge input.** Every prover message commits at most one
oracle: the leaf proof's seven roots precede verifier messages 0, 85, 109, 112, 115, 118, 120;
the node proof's six precede 0, 125, 128, 131, 134, 136. `m = 1`, `n_J = 0`. A prover message
contributes every byte it puts on the tape through `message()` to the one running input (field
elements, and a root as its 32 bytes: `crates/iop/src/merkle_channel.rs:293`, `crates/recursion/src/channel.rs:667`),
and each verifier message contributes its written-back 32 bytes. The digests in a challenge input
are therefore the roots (at most one a prover message) and the written-back digests (one a verifier
message): `c = N_msg max(1, m)` covers them. Cap layers, opened leaves and paths are read through
`decommitment()` (`crates/transcript/src/transcript.rs:100`) and are not absorbed: no cap entry is
an item. Every verifier message of the recorded proofs follows at least one item byte, so `|J_P| =
|J_V|` (the first prover message is counted with the public words the verifier observes before it).

**Item 8, no truncated comparison.** Native: `scheme.rs:204` (full vector), `:225` (cap layer
against the root), `:274` (path against the cap entry) compare `Output<blake3::Hasher>`, 32 bytes.
In circuit: `merkle.rs:246`, `:294`, `:380`, `:467` are `assert_eq_v` over the `DIGEST_WORDS = 4`
wires of a digest (`merkle.rs:161`; `crates/frontend/src/builder/mod.rs:1489` asserts each wire
whole): 256 bits. A key is never compared: it is the input of the stream (`spbcs.rs:297` to `:299`;
`challenger.rs:305`). The written-back digest is absorbed whole (`spbcs.rs:302`; `challenger.rs:332`,
four lanes). Roots are absorbed whole (item 7). The node main's comparisons of statement and key
digests are four whole words each (`src/node.rs:568`, `:588`, `:589`, `:611`, `:620`). No comparison
of fewer than 32 bytes was found.

**Item 9, samplers.** Two samplers. (1) A field element: 32 stream bytes read as the element
(`transcript.rs:167`; the 256-bit field's `deserialize` returns `Ok` on every pattern,
`crates/field/src/binary_field.rs:79`); in circuit four wires of eight bytes (`challenger.rs:284`).
Challenge set `2^256`, no rejection. (2) A query index: four stream bytes, little-endian, masked to
`index_bits` (`crates/transcript/src/fiat_shamir/sampling.rs:34`; `challenger.rs:289`): a set of
size `2^index_bits`, no modular reduction, no rejection; repeated indices are kept (opened once
natively). So `eps_ov = 0`. No grinding: `grinding_bits = 0` in every row and `check_build` refuses
another value (`src/params.rs:387`). A zero challenge is not rejected or redrawn by a verifier
(`crates/ip/src/mlecheck.rs:96`, `crates/iop/src/basefold/channel.rs:254`). Test on the code path:
`assert_sampler_shape` (every message reads whole 32-byte elements, the query message `4 q` bytes
more) on every native and recorded verifier, and the equality of the stream bytes of every message
between two proofs under different salts, between the four node proofs, and between the native
verifier and the slot.

**Item 10, distinct systems on one oracle.** Every challenge input is `0x20 || "Yugen/spBCS/B/v1"
|| salt (64) || BE32(len) || statement || items` (`spbcs.rs:251` to `:254`; `challenger.rs:232` to
`:249`). The statement is `StatementId::bytes()` (`src/prove.rs:76`): the identifier label with its
length, the pin, the circuit name with its length, the 32-byte key digest, the mode byte, the row's
bytes. Leaf: name `wallet/mode0`, key = digest of the wallet circuit's system, mode byte 3
(zero knowledge, the pin's wrapper layout). Node: name `bundle/node/mode0`, mode byte 0, key = the
stamped system's key digest; the level-0 node and the merge node share the name and differ in the
key (`K0`, `KM`). The public words follow the statement as the first items (`src/wiring.rs:410`,
`crates/verifier/src/zk_config.rs:289`). So a leaf's and a node's challenge inputs differ in the
statement (name, length, mode byte, key), the two node kinds' in the key, and each statement names
its circuit by name and key digest. The node main's inner transcript has a zero salt and `len = 0`
and absorbs the P-sh label first (`src/node.rs:532`, `src/pbatch.rs`): its inputs differ from every
proof's at the length field. **Not established here:** that the identifier's fixed fields make the
map from (circuit, row) to statement bytes injective beyond what `docs/transcript-binding.md`
states; and system A's label was not compared (another repository).

## 7. Tests

`tests/t1_hash_queries.rs` (build `cat1t,blake3`; every test under 3 GB of footprint, none through
the heavy slot):

| Test | Reads `target/u2` | Asserts |
|---|---|---|
| `the_reported_k_q_is_below_the_calculators` | no | the calculator's constants are its formula; the four reported figures are below 40,416 and consistent |
| `a_native_verifiers_calls_are_counted_and_bounded` | no | on a transparent wallet proof made in the test: counted calls = what the openings account for; both inequalities; shape-fixed counts under two salts |
| `the_leaf_slot_at_the_certified_row` | no | the leaf slot's figures of section 3; permutations; the native figures by formula |
| `recorded_leaf_proofs_under_the_native_verifier` (ignored) | yes | both leaf proofs: the figures of section 3; the slot's group circuit is the stored one |
| `recorded_node_proofs_under_the_native_verifier_and_the_merge_slot` (ignored) | yes | four node proofs and the merge slot: the figures of section 3; refusal under the other kind's key |
| `the_inner_batching_transcript_of_both_node_mains` (ignored) | yes | `n_max + 2` messages, 32 bytes each, no Merkle gadget |
| `the_other_rows_recorded_not_replayed` (ignored) | yes (`upad.bin`) | section 4; every `k_q` at or below the calculator's |

The ignored tests need the recorded chain (`bench/u-chain-20261120-p.sh`, directory `T1_DIR`,
default `target/u2`); run them with `--ignored`. All seven ran on 2026-11-20 (UTC) and passed (largest
footprint 2.96 GB); the result file was written by the four ignored tests with `T1_OUT` and
`T1_COMMIT=543c808`.
