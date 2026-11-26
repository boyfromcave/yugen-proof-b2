# Wallet-side memory of the leaf prover

Tasks L-2 to L-6, L-9 (`docs/statement-layout.md` section 8, `docs/parameters.md` section
2a.5) and D-7 (`docs/parameters.md` section 3.6.3). Branch `walletmem`, cut from `main` at
`a4ab129`; it does not contain vendored change 24 (task W-1), see section 6.

Everything here is at the pin's row (GF(2^128), 96-bit query level, rate 1/8, zero knowledge)
in the default build, with **the layout the wallet ships**: `ZkLeaf::setup`, the pin's wrapper
layout, `derive_public = true`. No size or count in the code is a constant of that row: the
rate and the query count come from `params::Row` inside the statement identifier, every length
from the verifier objects.

## 1. State of the measurements

The measurement run of this branch (`bench/walletmem.sh`: native under the guard and
`/usr/bin/time -l`, then wasm32-wasip1 under Node) **was not run**: from the moment the code
was complete the machine's load stayed above 8 (22 to 66, other teams' builds) and the script
refuses to start there. The numbers below are from two single runs made while developing,
both at load above 8 (9.9 and about 2.5 to 10). A memory footprint does not depend on load,
but neither run went through the gate, so each is marked **(dev run)**. Times from those runs
are not reported.

Not measured, and to be produced by one run of
`bench/walletmem.sh bench/results/walletmem-20261119.txt <key dir> <label>` at load under 8:

- the `/usr/bin/time -l` peak of the `prove` process on its own (the dev run verified in the
  same process afterwards, which raised its `time -l` figure to 1,081 MB; the in-process
  reading before the verifier was set up is what the table gives);
- everything for step c (mode `wallet`);
- every wasm32 figure. `walletbench.wasm` builds for `wasm32-wasip1`; it was never executed.

## 2. What `leafbench` measured before, and the shipped layout

`leafbench stages` and `leafbench artefact` call `Row::zk_verifier(cs, false)`, and
`leafbench wallet` deserializes a `ZKProver`, whose `deserialize` calls `ZKVerifier::setup`,
which is `setup_with_derivation(.., false)` with the query count of `SECURITY_BITS`. All three
therefore measured **committed derivation**, not the shipped layout; their proofs are
275,792 bytes at rate 1/8, the shipped layout's are 283,216. The figures of
`docs/statement-layout.md` section 7 ("618 MB after loading", "925 to 970 MB peak") are for
that other layout. `examples/walletbench.rs` uses the shipped layout in every mode
(`ZkLeaf::setup`, or `Row::zk_verifier(cs, true)` with `wrapper_derives_public = true` in the
identifier) and `leafbench` is left as it was.

## 3. Where the 1.27 GB goes (shipped layout, native, before any change)

`walletbench baseline 3`, four threads, with `WALLETBENCH_SPANS=1` **(dev run, load 9.9)**.
"Footprint" is the operating system's `phys_footprint` of the process read in process
(`proc_pid_rusage`), "live" is bytes allocated and not freed (counting global allocator),
"high" the largest live value inside the stage.

| Stage | Footprint | Live | High in stage |
|---|---|---|---|
| Start | 0.9 MB | 0 | 0 |
| Circuit built (406,269-gate builder graph, then compiled) | 220.5 MB (272.1 MB during) | 47.6 MB | 217.2 MB |
| Witness filled | 220.5 MB | 48.6 MB | 48.6 MB |
| `ZKVerifier` set up (wrapper circuit built by running the verifier symbolically) | not read | 322.2 MB | 395.1 MB |
| `ZKProver` set up | 704.0 MB | 606.5 MB | 670.5 MB |
| First proof | 1,058.7 MB | 845.1 MB | 944.4 MB |
| Second proof | 1,203.1 MB | 845.1 MB | 1,045.8 MB |
| Verified | 1,211.6 MB | 845.1 MB | 966.2 MB |
| Whole process, `/usr/bin/time -l` peak memory footprint | **1,270.5 MB** | | |

Causes, read from the code and the span marks:

1. **Verifier setup, +274 MB live.** A copy of the constraint system (32 MB), the wiring
   matrix (`WiringInfo`, 16 bytes a term), the compiled wrapper circuit held twice
   (`ConstraintSystemPadded` kept the unpadded system and a padded copy of its 524,288
   multiplication constraints: 120 bytes a constraint inline, about 63 MB a copy, before
   spilled operands), and the wrapper's layout (two hash maps, 594,439 and 98,354 entries).
2. **Prover setup, +284 MB live.** `ZKProver::setup_with_key_collection` cloned the inner
   verifier twice (constraint system and wiring matrix each time), cloned the padded wrapper
   system (both copies of the constraints), built the key collection, the two wiring
   transposes and the transform domain (9 MB).
3. **Proving, +338 MB transient, 239 MB of it kept.** Two full-size commitments, each a
   codeword (32 MB), leaf salts (32 MB) and a Merkle tree (64 MB); the mulcheck witness
   (24 MB); and, at the pin, a full clone of the padded wrapper system into a throw-away
   verifier **for every proof** (`ZKWrappedProverChannel::new`, to read the oracle schedule).
   The buffer pool keeps 239 MB after the proof, and the second proof's high-water is 101 MB
   above the first's: the pool's blocks are not all reused.
4. **Allocator and operating system, 100 to 360 MB.** Footprint minus live is 98 MB after
   setup, 214 MB after the first proof and 358 MB after the second.

## 4. The steps

| Step | Commit | Native, `prove`/`wallet` process | wasm32-wasip1 |
|---|---|---|---|
| Before (builder, `ZkLeaf::setup`, prove, verify in one process) | `a4ab129` | **1,270.5 MB** `time -l` (dev run) | not measured on this branch (834 MB of wasm memory at rate 1/2 in the earlier run of section 7 of `docs/statement-layout.md`, committed derivation) |
| a + b: stored prover key; one shared constraint system; no wiring matrix; wrapper constraints held once; no clone per proof | `d98193c` | **554.4 MB** footprint after two proofs, read in process; 232.9 MB after loading the key; live high-water 566.3 MB (dev run; the witness was read ready-made from a file) | not measured |
| c: witness filled from the stored evaluation form, no builder | `0b10217` | not measured | not measured |
| d, e, f | not built | | |

### Step a: the stored prover key (D-7, L-3) — `src/artefact.rs`

`write_prover_key(id, verifier, out)` (release side) writes one file: label, the statement
identifier's bytes, the constraint system in the library's own serialization, the key
collection, the compiled wrapper circuit before padding (4 bytes a wire), its layout, and the
oracle schedule. 77,752,730 bytes for the wallet leaf at rate 1/8 (the constraint system is
42 MB of it: the library writes 14 bytes a term).

`WalletProver::load(path, expected)` (wallet side) reads it as a stream through one 64 KB
buffer, twice, and never holds the file in memory. It builds the prover with
`ZKProver::from_parts` (vendored change 22): no `ZKVerifier`, no wrapper build, no wiring
matrix, no verifier compiler kept. A key is refused unless all three hold:

1. the SHA-256 of the file is `Expected::key_digest`, the digest the release publishes
   (checked over the whole file before a byte is interpreted, and again over what was parsed);
2. the identifier in the file equals `Expected::id.bytes()` byte for byte (circuit name,
   `cs_digest`, wrapper layout, row);
3. the SHA-256 of the constraint-system section equals `id.cs_digest`, the verifying key.

The verifying key the phone holds is `Expected`: the statement identifier and the key digest,
64 bytes and a row. A verifying key of tables for a node's verifier (the other half of D-7) is
not built here.

Nothing random is in the file. Masks, pads and salts are drawn during `prove` from
`rand::rng()` exactly as `ZkLeaf::prove` draws them; `docs/zero-knowledge.md` is unchanged.

Test `tests/wallet_key.rs`: a proof from the loaded key verifies under `ZkLeaf::setup`'s
verifier, has the ordinary prover's length (283,216 bytes at the pin's row, asserted), two
proofs of one witness differ, a changed public word is refused; and the loader refuses a wrong
file digest, a wrong `cs_digest`, row, wrapper layout or circuit name, a key whose constraint
system was altered and republished under its own digest, and a truncated key.

### Step b: one shared constraint system (L-2); operand storage (L-4)

- L-2, done (vendored change 20): `IOPVerifier` and `IOPProver` hold
  `Arc<ConstraintSystem>`; the prover's replay verifier is built with
  `new_deferring_wiring_shared`. The wallet process holds the inner system once. This also
  removes two copies and two wiring matrices from `ZKProver::setup`.
- The wrapper's system (vendored change 21): `ConstraintSystemPadded::new` moves the
  constraints instead of copying them, and the prover reads its oracle schedule with
  `oracle_schedule_of(&cs)`.
- L-4, **not done**. For the inner system a flat array saves the 24-byte vector header and
  the allocation slack of 338,130 operands, about 9 MB of 32 MB, at the price of changing
  `binius-core`'s `ConstraintSystem`, which every crate reads. For the wrapper's system it
  saves more: see row 2 of section 5.

### Step c: witness without the builder (L-6)

`binius_frontend::StoredEval` (vendored change 23) is the circuit's evaluation form as plain
data: layout, constants, bytecode. `artefact::WitnessGen` adds the flat positions of the
input words, in the order of `artefact::input_values`. `WitnessGen::fill(inputs, cs)` writes
the inputs, runs the bytecode, and checks the result against the constraint system of the
loaded prover key before returning it: a generator that is not this circuit's gives a
refusal, never a proof. The generator's bytes are refused unless their SHA-256 is the
release's. A circuit that calls hints is refused at release time (`to_bytes` asserts none):
the wallet circuit calls none.

Test `tests/wallet_witness_gen.rs`: for every vector of `vectors/statement.json` that decodes,
the stored generator and `witness::fill` agree (same public and non-public words, or both
refuse), and a changed input word is refused.

## 5. What remains against 512 MB

Native, after steps a and b (dev run): 554 MB footprint, 42 MB over. The parts, from the span
marks of that run (live bytes):

| # | Part | Size | Cause | Next step, buildable |
|---|---|---|---|---|
| 1 | Two commitments held to the query phase | 2 x 128 MB | codeword 32 MB, salts 32 MB (256 bits a leaf, 2^20 leaves), tree 64 MB (2^21 digests) | L-5a: do not store the tree's leaf layer (32 MB a commitment); the query phase rehashes the 116 opened leaves and their siblings from codeword and salt. Files: `iop-prover/src/merkle_tree`, `iop/src/fri` query path (the lead's area). Done when the proof is byte-identical for a fixed generator and the high-water falls by 64 MB |
| 2 | Loaded key | 227 MB | inner system 32 MB; key collection; wrapper constraints 120 bytes each plus spills; two wiring transposes; layout maps; transform domain 9 MB | L-4b: wrapper constraints as one `u32` wire array with offsets, in `spartan-frontend` and the three readers in `spartan-prover` (`prove_mulcheck`, `evaluate_wiring_mle_public`, `WiringTranspose::transpose`). L-4c: the layout's maps as sorted arrays (`sparse` assigns slots in ascending wire order). Done when `walletbench prove` shows under 150 MB after loading. Largely overtaken by vendored change 24, section 6 |
| 3 | The inner system and the key collection are the same terms twice | 32 MB | the AND operand columns are read row by row from the system, the shift reduction column by column from the key collection | L-4d: build the operand columns from the key collection by scattering; the prover then holds no row-major system. File: `prover/src/prove.rs` `build_operation_columns` |
| 4 | Buffer pool kept after a proof | 239 MB live | `BufferPool` never returns a block; the second proof does not reuse all of them | step d: a `ZKProver::prove` that draws from a pool created and dropped inside the call, and drops the trace codeword's message buffer after the commit. File: `prover/src/zk_config.rs` |
| 5 | Mulcheck witness and outer codeword live together | 24 + 32 MB | the wrapper's operand columns are built while both commitments are held | step e: instrument per phase with `WALLETBENCH_SPANS` (the marks exist), then build the operand columns after the private codeword's message is dropped |
| 6 | Footprint above live bytes | 80 to 90 MB after two proofs | allocator slack and freed pages not returned | follows rows 1 to 5; in wasm32 it is the whole high-water, because linear memory never shrinks |

wasm32: not measured. The high-water of live bytes (566 MB natively) is the floor of the
linear memory, so wasm32 is above 512 MB after steps a and b until rows 1, 2 and 4 are done.

Steps d, e and f (L-9, `simd128`) were not started.

## 6. Merging with vendored change 24 (W-1)

`main` now shrinks the wallet leaf's wrapper from 2^19 to 2^17 constraints and its public
segment from 2^20 to 2^11. Of the stored key, these depend on the wrapper's size and shrink
with it without a code change: the wrapper-constraint section of the file and the in-memory
constraints, the two wiring transposes, the layout's derived map (594,439 entries at the
pin), the public segment of the wrapper's witness, and the oracle schedule's lengths. The
inner constraint system, the key collection and the witness generator do not depend on it.
The key file changes, so its digest changes; a key written before the merge is refused by a
verifier-side identifier only if the identifier changes too, so **the release must rewrite
the key and publish the new digest after the merge** (the proof would otherwise fail to
verify, not leak). The assertion `proof.len() == 283_216` in `tests/wallet_key.rs` must be
set to the new proof length if change 24 moves it. `ConstraintSystemPadded::new` and
`ZKWrappedProverChannel::new` are touched by both branches' neighbourhoods: changes 21 and 24
should be checked together in `spartan-verifier/src/constraint_system.rs`.

## 7. Tests run

`bench/results/tests-20261119-wm.txt` (script `bench/vt-20261119-wm.sh`, under
`bench/guard.sh 5600`), 25 result lines, none failed:

- this repository, default build, after steps a and b: `wallet_key`, `wallet_prove`,
  `wallet_vectors`, `transcript_binding`, `zk_statistics`; after step c: `wallet_witness_gen`,
  `wallet_key`, `wallet_prove`, `wallet_vectors`;
- vendored, lib and tests: `binius-verifier`, `binius-prover`, `binius-spartan-frontend`,
  `binius-spartan-verifier`, `binius-spartan-prover` after changes 20 to 22;
  `binius-frontend` after change 23.

Not run: `transcript_binding` and `zk_statistics` after step c (step c touches neither the
prover nor the transcript); the `cat1` build; the vendored `binius-recursion` tests (the crate
is not touched, but it reads `IOPVerifier`); doc tests.

## 8. VENDOR.md rows to add

| # | Files | Change | Why | Still needed |
|---|---|---|---|---|
| 20 | `crates/verifier/src/verify.rs`, `crates/verifier/src/zk_config.rs`, `crates/prover/src/prove.rs`, `crates/prover/src/zk_config.rs` | `IOPVerifier` and `IOPProver` hold `Arc<ConstraintSystem>` (`constraint_system_arc`, `new_deferring_wiring_shared`; `into_constraint_system` copies only if shared). `ZKProver::setup_with_key_collection` builds its replay verifier without the wiring matrix and shares the system; the pin cloned the verifier, matrix included, twice. `IOPVerifier::{constraint_system, log_witness_elems, n_witness_elems, log_witness_words}`, `ZKVerifier::constraint_system` and `IOPProver::constraint_system` are no longer `const fn`. | Task L-2: one constraint system in the wallet's process. | Yes. |
| 21 | `crates/spartan-frontend/src/constraint_system.rs` (`take_mul_constraints`, `one_wire_index`), `crates/spartan-verifier/src/constraint_system.rs` (`ConstraintSystemPadded::new` moves the constraints; `circuit_mul_constraints`; one test), `crates/spartan-verifier/src/lib.rs` (`verify_with_wiring_on`, `oracle_schedule_of`), `crates/spartan-prover/src/wrapper/zk_wrapped_prover_channel.rs` | The padded wrapper system holds its constraints once. The prover reads the wrapper's oracle schedule from its own system; the pin cloned the whole padded system into a verifier for every proof. Test `the_schedule_read_from_a_borrowed_system_is_the_verifiers`. | About 63 MB resident and about 190 MB transient a proof at the wallet leaf's wrapper (2^19 constraints). | Yes. |
| 22 | `crates/prover/src/zk_config.rs` (`ZKProver::from_parts`, `outer_constraint_system`), `crates/prover/Cargo.toml` (dependency `binius-spartan-verifier`), `crates/spartan-frontend/src/constraint_system.rs` (`WitnessLayout::to_raw`, `from_raw`) | A zero-knowledge prover from stored parts: no `ZKVerifier` is set up, the wrapper circuit is not built. The caller authenticates the parts. | Tasks D-7 and L-3 (`src/artefact.rs`). | Yes. |
| 23 | `crates/frontend/src/eval_form/mod.rs` (`StoredEval`, `EvalForm::to_stored`), `crates/frontend/src/artifact/circuit.rs` (`Circuit::stored_eval`), `crates/frontend/src/ir/hints.rs` (`HintRegistry::names`, `contains`), `crates/frontend/src/lib.rs` (export) | The evaluation form as plain data, evaluated without a `Circuit`. | Task L-6: the witness is filled in a process that never constructs a `CircuitBuilder`. | Yes. |

Nothing under `vendor/binius64/crates/{iop/src/fri,recursion}` is touched.

## 9. Upstream defects, for the lead architect (not reported upstream)

1. `ZKWrappedProverChannel::new` clones the whole padded wrapper constraint system into a
   verifier on every proof, to read three oracle lengths.
2. `ConstraintSystemPadded` keeps the unpadded constraint list beside its padded copy; no
   accessor reads the unpadded one.
3. `ZKProver::setup_with_key_collection` clones the inner verifier twice, each with a wiring
   matrix the prover never reads.
4. `spartan_verifier::IOPVerifier::verify` copies all multiplication constraints into an
   `Rc<[_]>` on every verification.
5. `BufferPool` has no way to return memory, and a second proof on the same prover raises
   the high-water mark by 101 MB instead of reusing the first proof's blocks.
6. `Shift` serializes its amount (under 64) as a 32-bit integer and each variant as a byte:
   14 bytes a term for 8 in memory, 42 MB for the wallet leaf's constraint system.
