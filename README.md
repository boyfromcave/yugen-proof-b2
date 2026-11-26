# yugen-proof-b2

Yugen proof system B on Binius64: the mode-0 wallet statement of the Yugen specification
(section 11) as one circuit of 64-bit word constraints.

| Read | For |
|---|---|
| `docs/mode1.md`, `docs/wallet-memory.md`, `REFERENCES.md` | the mode-1 circuit; the wallet prover's memory and the stored key; sources and original contributions |
| `docs/statement-layout.md` | what is built: the circuit, where each constraint is, tests, the mutation pass, measurements, leaf tasks L-1 to L-8 |
| `docs/transcript-binding.md` | what the Fiat–Shamir transcript binds at the pin, and the statement identifier this repository adds |
| `docs/zero-knowledge.md` | review of Binius64's own zero-knowledge mode against the binary-field pitfalls; findings F-1 to F-5; the statistical test |
| `docs/parameters.md` | parameters as built; tasks for category 1 (A), recursion and the bundle statement (B), deferred claims (C), node verification (D) |
| `docs/parameters.md` section 3.1 | recursion over the zero-knowledge leaf proof: what is built in `vendor/binius64/crates/recursion/src/zk.rs`, what was verified, sizes, open tasks B-1a to B-1d |
| `VENDOR.md` | the Binius64 pin and every local change |

Layout: `src/native.rs` (definitions from the specification text), `src/lazy.rs` and `src/ntt.rs`
(arithmetic modulo 12289 without integer multiplication), `src/falcon.rs`, `src/sponge.rs`,
`src/statement.rs`, `src/witness.rs`, `src/prove.rs`, `src/cx.rs` (constraint groups);
`vectors/` (pinned at yugen-spec `01058da`, specification 0.3.2); `tests/`; `examples/leafbench.rs` and `bench/`
(every measurement runs through `bench/run.sh`: load check, memory guard, peak memory).

```
export CARGO_TARGET_DIR=$PWD/target
nice -n 10 bench/guard.sh 5600 cargo test --release -j 3 -- --test-threads=2
nice -n 10 cargo build --release -j 3 --example leafbench && bench/run.sh /dev/null prove 3 zk 7
```

Rust 1.98.1 (`rust-toolchain.toml`). Peak memory of the test run: 3.0 GB.

## Two builds: the pin's row and the category 1 row

- Default build: the pin's challenge field GF(2^128) and the 96-bit query rows; everything,
  node circuits included. `cargo test --release`.
- Category 1 build: `--no-default-features --features cat1`: the 256-bit challenge field and
  the category 1 rows (184 queries at rate 1/8). Leaf prover and verifier, transparent and zero
  knowledge; the node circuits are compiled out until the recursion crate is ported
  (`docs/parameters.md` section 2a.7).
- Rows are data: `src/params.rs`; certification: `soundness/cat1_row.py` (run with the
  calculator's environment, see the file's head).
