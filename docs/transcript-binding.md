# What the Fiat–Shamir transcript binds

Binius64 at the pin (`vendor/binius64`, `e0eca3f6`, VENDOR.md), read in the source; file and
line are relative to `vendor/binius64/crates/`. Requirement (yugen-spec §11.1): the verification
key, the circuit identifier and all public inputs are absorbed before any challenge.

## 1. What the library binds

| Item | Bound | Evidence |
|---|---|---|
| Public inputs (the 36 inout words) | Yes, before the first commitment is read and before any challenge | Transparent: `verifier/src/verify.rs:305` (`verify_statement` calls `channel.observe_words(inout)`, then `verify`). Zero-knowledge: `verifier/src/zk_config.rs:229`. Prover: `prover/src/prove.rs:114`, `prover/src/zk_config.rs:159`. `observe_words` writes the words into the challenger without putting them on the proof tape: `ip/src/channel.rs:292-295`; the wrapped zero-knowledge channel forwards to the same transcript: `spartan-verifier/src/wrapper/zk_wrapped_channel.rs:246-250` |
| Witness (trace) commitment | Yes, before the first challenge | `verifier/src/verify.rs:198` (`recv_oracle`) precedes `reduce_constraints` (`verify.rs:208`), where the first challenge is drawn (`verifier/src/reduction.rs:256` and the zerocheck challenges before it). The Merkle root is read with `transcript.message().read()` (`iop/src/merkle_channel.rs:213`), and `message()` is the reader "that observes the data read" (`transcript/src/transcript.rs:98-101`) |
| Zero-knowledge mode: the pad (precommit) oracle | Yes, before the first challenge | `spartan-verifier/src/wrapper/zk_wrapped_channel.rs:118` receives it at construction (`verifier/src/zk_config.rs:210-214`), before the statement is observed. Oracles between two challenges form one round with one commitment, read when the round's last oracle arrives (`iop/src/basefold/channel.rs:407-413`); a round ends exactly at the next challenge (`iop/src/channel/oracle_setup.rs:201-204`, `237-240`). So the pads and the trace are under one root, read at `verify.rs:198`, after the public words and before any challenge |
| Later commitments (wrapper private and mask oracles, FRI round oracles) | Each before the challenges that follow it | the same round rule; every prover message is read through `message()` |
| The constraint system (the verifying key), its digest, a circuit name | **No** | Nothing in `Verifier::verify` (`verify.rs:407-428`), `IOPVerifier::verify` (`verify.rs:162-290`) or `ZKVerifier::verify` (`zk_config.rs:201-267`) writes the system or anything derived from it into the transcript. The system enters only through what the verifier computes (constants, wiring evaluation, round counts) |
| Rate, query count, security level, hash suite, field | **No** | constants and setup arguments; not observed anywhere on those paths |
| A message chosen by the caller | Yes, first of all, if the caller uses the signature entry | `verifier/src/signature.rs:76-83` (`observe_message`: SHA-256 of the message is observed), called first in `ZKVerifier::verify_sig` (`zk_config.rs:273-281`) and `ZKProver::prove_sig` (`prover/src/zk_config.rs:205-214`) |

Not a transcript value at all: the first zerocheck coordinates are fixed constants of GF(2^8)
(`PROVER_SMALL_FIELD_ZEROCHECK_CHALLENGES`, `verify.rs:465-476`), the same for every proof. They
are not challenges in the Fiat–Shamir sense; their soundness role belongs to the parameter review
(`docs/parameters.md`, task A-3).

The secondary report of a missing public-input absorption (evaluation document §3.1) does not
apply at the pin: the words are observed first on all four paths above.

## 2. What was unbound, and what this repository does

The constraint system, the rate, the mode (transparent or zero-knowledge), the security level
and any name of the circuit are not absorbed by the library. `src/prove.rs` binds them in the
wrapper: before any other transcript interaction, prover and verifier observe the SHA-256 digest
of `StatementId::bytes()`:

```
LE32(len) "YugenProofB2/statement-id/v2" | Binius64 pin (40 hex characters) | "hash-suite:sha256;" |
LE32(len) circuit name | SHA-256(serialized constraint system) |
mode (1 byte: 0 transparent, 1 zero-knowledge with the pin's wrapper layout, 2 zero-knowledge with committed derivation; the wallet leaf is 1) |
row = "row/v1" | level (1 byte: 0 the pin's 96-bit row, 1 category 1) | LE16(round target, hundredths of a bit) |
      log_inv_rate (1 byte) | LE16(queries) | grinding bits (1 byte, 0) | LE16(digest bits) |
      field (1 byte: 0 GHASH, 1 GHASH[Y]/(Y^2+X*Y+X)) | LE16(field bits) | LE32(len) field name | LE32(tree bound in proofs)
```

The row (`src/params.rs`, `docs/parameters.md` section 2a) replaces version 1's rate byte and
`LE16(security bits)`: every parameter of a row that the library does not derive from the pin
is in the identifier, as specification 0.3.2 Appendix A requires.

- Zero-knowledge proofs pass these bytes as the message of `prove_sig` / `verify_sig`, the
  library's own first-position binding.
- Transparent proofs call the same `observe_message` on the transcript before `prove` / `verify`.
- The constraint-system digest is over `ConstraintSystem::serialize`: constants, counts and
  every constraint with its shifted operands. Two circuits with different constraints have
  different digests.

Order of the transcript of a leaf proof, as built: identifier digest; 36 public words; (zero
knowledge: pad oracle and) trace commitment; first challenge.

## 3. Tests (`tests/transcript_binding.rs`, run 2026-11-19)

| Test | Shows |
|---|---|
| `a_proof_is_bound_to_its_circuit` | Two circuits with the same public words and a witness that satisfies both (the statement, and the statement without the root check): each one's proof verifies under itself and is refused under the other, transparent and zero-knowledge |
| `a_proof_is_bound_to_every_field_of_the_identifier` | With the constraint system unchanged, changing only the circuit name, the digest, the mode byte or any one of the eight fields of the row (level, round target, rate, queries, grinding, digest length, field, tree bound) in the identifier makes the same proof fail; a proof made at another rate is refused; a proof made under a row with other queries is refused by this row's verifier, and this row's proof by that row's verifier even under a borrowed identifier |
| `a_proof_is_bound_to_every_public_word_and_to_its_bytes` | Each of the 36 public words changed in bit 0 or bit 63 is refused (transparent; bit 0 for zero-knowledge); a shortened statement is refused; 98 single-byte changes spread over each proof are refused |

Not tested: a proof under another hash suite or another Binius64 commit (both are constants of
the identifier, so they are bound by construction of the bytes).

## 4. For the layers above the leaf

A bundle or merge circuit that verifies a leaf proof in-circuit runs the same transcript as
wires, so it must start the in-circuit challenger with the same identifier digest (a constant of
the bundle circuit, one per mode) before the leaf's public words. This is task B-2 of
`docs/parameters.md`.

## Identifiers of node circuits, and what the identifier must still carry

A node circuit (`src/node.rs`) is a stamped system; its identifier is
`StatementId::from_digest(name, stamp::key_digest(..), rate)`: the digest covers the slot's
serialized constraint system, main's, the links and the capacity, which fix the whole system.
The level above holds the digest of the identifier's bytes as a constant of its slot circuit.

Specification 0.3.2 Appendix A requires the identifier to carry every category 1 row parameter
that the library does not derive from the pin. Since identifier version 2 it does, for leaf and
node identifiers alike (`StatementId::from_digest` takes the build's row at the node's rate).
