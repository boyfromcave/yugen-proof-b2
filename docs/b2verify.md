# b2verify: the System B node-proof verifier for the bundler

Library: `src/nodeverify.rs` (`Plan`, `NodeVerifier`, `RootVerifier`, `Kind`), the checks of
`recbench vstep` / `vfinal` moved out of the example. Proof bytes and statement identifiers are
unchanged (specification 0.5.1). No prover state is held.

## Build

    CARGO_TARGET_DIR=target cargo build -j 3 --release --features cat1t,blake3 --bin b2verify

The features fix the field and the parameter row; a verifier built without them refuses the plan
(`Plan::load` checks the build). Binary: `target/release/b2verify`.

## Inputs

- **Plan directory**: the verifying systems as `recbench vplan` writes them: `vpad.bin`,
  `slot.meta`, `slot.{cs,res.cs,grp.cs,lay}`, `vslot-{t0,t,i}.{cs,res.cs,grp.cs,lay}`. One plan
  serves every proof of one rate and one parameter set; the bundler keeps it and never rewrites it.
- **Statement**: the proof's public words, `.inout` file: little-endian u64 words, as the prover
  writes them. Words 0..4 are the node digest (`D` or `E`).
- **Proof**: the proof bytes as the prover writes them (`v-<step>.proof`).
- Rate (`2` in every recorded chain), mode byte (`auth_mode`, `0` or `1`), kind: `t0` top-0, `t`
  top (merge), `i` internal, `i0` internal-0. The leaf proofs inside are at rate 3.

## Calls

    b2verify node  <plan> <rate> <mode> <kind> <inout> <proof> [<digest hex>]
    b2verify root  <plan> <rate> <mode> <kind> <inout> <proof> [<digest hex>]
    b2verify batch <plan> <rate> <mode> <job file>

- `node`: the proof under its kind's statement identifier with its own wiring claim. Carried
  claims (leaf claims, the folded `W*` claim) are discharged by the parent's slot and at the root,
  not here: accepting a non-root node proof says the proof is a valid proof of its stated words.
- `root`: the final verifier: `node`, then the four key words, the leaf wiring and wrapper claims
  and the folded wiring claim (`uroot::check_root`). Kind `t` or `t0`.
- `<digest hex>` (64 hex characters): also require the public digest to equal it (the bundler's
  expected node digest).
- `batch`: one job a line, `node|root <kind> <inout> <proof> [<digest hex>]`, `#` comments; the
  systems are loaded once for the whole file (loading dominates a single call).

Output: one line a proof, `ACCEPT <label>` or `REJECT <label>: <reason>`, on stdout.
Exit code: `0` all accepted, `1` any rejected, `2` usage, plan or build error (nothing verified).

## Footprint

Run it as its own process. Measured (`/usr/bin/time -l`, peak memory footprint, N=2 K=2 rate 2
chain, `bench/results/b2verify-20261124.txt`):

| call | footprint | max resident |
|---|---|---|
| `node` (one kind loaded) | 5.25 GB | 6.6 GB |
| `root` (all four shapes, `W*`, leaf families) | 9.57 GB | 9.4 GB |
| `batch` with a root job (21 proofs, shapes held once) | 9.57 GB | 9.4 GB |

`batch` with no root job loads one `NodeVerifier` per kind used (each about the `node` figure). A
batch with any root job loads the root verifier, which serves every kind at the root's footprint.
Wall times from these runs are void (untimed admission). The `recbench vfinal` figure (11.9 GB)
includes the stacking checks at random points that `b2verify` does not run.

A plan is for one mode byte: `recbench vplan` writes mode-0 plans; `b2verify` with another mode
byte refuses the plan (exit 2) before verifying anything.

## Tests

`tests/nodeverify.rs` (light). Real proofs: `bench/b2verify-20261124.sh` (heavy slot, one run at a
time): accepts the four kinds and the root; rejects a flipped proof byte and a flipped public word
for each kind, each proof under another kind, the root under `t0`, an internal node as a root, a
wrong stated digest, and a mode-0 plan used as mode 1 (exit 2). Result: 5 accepted, 18
rejected as expected (`bench/results/b2verify-20261124.txt`). Mode-1 node proofs are not tested:
no mode-1 plan or chain exists (`vplan` builds mode 0).
