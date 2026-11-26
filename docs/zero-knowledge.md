# Zero knowledge of the wallet leaf proof: review of Binius64's own mode

Part of Yugen. Reviewed: Binius64 at the pin (`vendor/binius64`, `e0eca3f6`,
VENDOR.md) as used by `ZkLeaf` (`src/prove.rs:116-134`), against the Blueprint of 2026-11-16
(`yugen-b-eval/upstream/papers/binius64-spec.txt`, sections 6, 7, appendix D) and our earlier
analysis (`yugen-proofs/docs/zk-masked-sumcheck.md`, `zk-hiding-commitment.md`). Source paths are
relative to `vendor/binius64/crates/`.

Every claim carries a mark:

| Mark | Meaning |
|---|---|
| **S** | read in the source, file:line given |
| **D** | read in the named document, section given |
| **R** | our own reasoning in this review, from S and D facts; not checked by computation |
| **U** | not confirmed |

Read on 2026-11-19 from the lead architect's copies (full citations: `REFERENCES.md`): Diamond,
*Zero-Knowledge Polynomial Commitment in Binary Fields*, ePrint 2025/1015 (all ten pages; section
2.1a compares it with the code), and section 3.2 of Ben-Sasson, Chiesa, Spooner, *Interactive
Oracle Proofs*, ePrint 2016/116. Not read: Diamond and Posen, ePrint 2024/504 (not among the
supplied papers); VEIL, ePrint 2026/683; the inner protocol's provers line by line
(only their channel calls were searched); `m4-*`. No code was run for the first pass of this
review.

**Second pass (2026-11-19, by the agent that made the fixes).** The first pass was drafted by a
sub-agent and spot-checked. In the second pass these files were read in full against the claims
below: `iop/src/basefold/layout.rs`, `iop/src/merkle_channel.rs`, `iop/src/merkle_tree/scheme.rs`,
`iop-prover/src/merkle_channel.rs`, `iop-prover/src/fri/encode.rs`, `utils/src/rand.rs`,
`iop-prover/src/basefold/channel.rs` (commit and opening, lines 100 to 420 at the pin),
`verifier/src/zk_config.rs`, `spartan-verifier/src/wrapper/zk_wrapped_channel.rs`,
`spartan-verifier/src/wrapper/builder_channel.rs`, `spartan-verifier/src/lib.rs` (the wrapper's
verifier), `spartan-frontend/src/circuit_builder.rs` (`InstanceGenerator`),
`ip-prover/src/sumcheck/zk_mlecheck.rs` (`prove`), the prover's pad channel
(`zk_wrapped_prover_channel.rs:236-300`) and the dummy-constraint blinding
(`spartan-frontend/src/constraint_system.rs:366-410`, `spartan-prover/src/lib.rs:506-528`); and
`iop/src/fri/batch.rs:85-107`, `iop/src/fri/verify.rs:185-215`. Rows M1 to M8 and M10, sections
1.3, 2.1 (the layout argument), 3 (P2, P3) and 4 agree with the code. Not re-read in the second
pass: M9 and M12 beyond `prove` (`ip/src/mlecheck.rs`, `ip/src/libra.rs`), N3, N4. Corrections
made by the second pass are marked **(second pass)**; findings F-1, F-2, F-3 and F-5 (a) are
fixed or built, section 6.

Result in one paragraph. The construction is a proof composition: the Binius64 protocol runs as
an inner protocol whose prover messages are one-time padded; a second proof (IronSpartan, R1CS
over GF(2^128)) shows that the inner verifier accepts the plaintexts; one batched BaseFold opens
all committed vectors, each committed next to a uniform mask of the same length and carrying a
pad of one random coordinate per query. None of our three binary-field pitfalls applies: the
sumcheck mask sits inside an `eq` factor (P1), the pad is placed on the lowest coefficients of
the codeword, which hides on a linear domain without a coset (P2), and no round challenge is
excluded (P3); two blending challenges must be nonzero, with probability `2^-128` each of
failing. The written proof covers the masked check (Theorem 6.3) and gives the composed simulator
under one deferred lemma (Lemma 7.2); the code contains an elementary argument for that lemma for
its own layout. Five findings, none of which is a leak found in the code. Since the second pass
F-1, F-2 and F-3 are fixed in the vendored copy, F-4 in `src/prove.rs`, and F-5 (a) is a test at
the leaf's size; F-5 (b) is open.

---

## 1. What is masked

Notation: `K = GF(2^128)` (`Ghash128b`, S: `verifier/src/zk_config.rs:23`); `q = n_test_queries`
(S: `zk_config.rs:111`); a *round oracle* `M_r` is the one vector all oracles sent between two
challenges are merged into (S: `iop/src/basefold/layout.rs:76-96`).

### 1.1 Oracles and their order

| Round | Content of `M_r` | Evidence |
|---|---|---|
| 0 | the pad (precommit) segment `z_pre` and the inner trace oracle `pi`, plus the ZK pad | S: `zk_config.rs:117-137` (schedule), `spartan-prover/src/wrapper/zk_wrapped_prover_channel.rs:158-179` (`z_pre` committed at construction), `verifier/src/verify.rs:198` (the only inner `recv_oracle`, flagged witness-dependent); D: 7.3 "Oracles and rounds" |
| 1 | IronSpartan's private segment `z_wit` and the mask table `g'`, plus the ZK pad | S: `spartan-verifier/src/lib.rs:187-189`, `spartan-prover/src/lib.rs:262-264` |

### 1.2 The table

| # | Item | How it is hidden | Evidence |
|---|---|---|---|
| M1 | **Witness commitment** (and every other round oracle) | The committed codeword is the interleaving of `Enc(M_r)` and `Enc(w_r)`, `w_r` a fresh uniform vector of the same length; one Merkle leaf holds the two symbols at one position | S: `iop-prover/src/fri/encode.rs:107-162` (mask of equal length, `log_batch_size == 1`), `iop-prover/src/basefold/channel.rs:182-191, 205-210` (leaf size 2); D: 7.2 "ZK mask and commit phase" |
| M1a | **Leaf digests** (second pass, local change 4) | Each leaf of a zero-knowledge round oracle is hashed with a 256-bit salt: two uniform field elements per leaf from the channel's generator, sent with the leaf when it is opened | S: `iop-prover/src/basefold/channel.rs` (`commit_round_oracle`), `iop-prover/src/merkle_channel.rs` (`send_salted_merkle_commitment`, `send_openings`), `iop/src/merkle_channel.rs` (`recv_openings`); `iop/src/merkle_tree/mod.rs` (`LEAF_SALT_BITS`) |
| M2 | **Opened symbols of `Enc(M_r)`** | A ZK pad: the top `q` coordinates of `M_r`, outside every oracle's extent, filled with uniform elements; the round is committed relabeled so the pad becomes coefficients `0..q` of the codeword | S: `layout.rs:153-158` (`pad_len = n_test_queries`), `layout.rs:70-73`, `channel.rs:173-178` (fill and relabel), `layout.rs:103-105` (`zk_commit_index`); D: 7.2 "ZK pad" |
| M3 | Why `q` and not more | Each test query opens one leaf per input oracle, that is one position of `Enc(M_r)`; a smaller oracle is read at `index >> log_lift`, which can only merge positions. The folded codewords are separate commitments | S: `iop/src/fri/batch.rs:94-107`, `iop/src/fri/verify.rs:193-211`. The Blueprint states `q = 2 mu` for a first fold read from the committed codeword (D: 7.2); the code's count is `mu` because the first committed fold is the interleave fold (R) |
| M4 | **Opening: mask claim and fold** (since VENDOR.md change 25: `M_r^gamma = w_r + gamma M_r`, target `s' + gamma s`, the orientation of ePrint 2025/1015 Construction 4.1; section 8, item 3. The text of this row is the pin's) | Prover sends `s' = sum_r <w_r, T_r>`, verifier samples `gamma`, every later message is computed from `M_r^gamma = (1 - gamma) M_r + gamma w_r` | S: `channel.rs:312-336` (prover), `iop/src/basefold/channel.rs:234-237` (verifier); D: Protocol 7.1 |
| M5 | **Opening: sumcheck rounds, folded codewords, terminal codeword** | Sent in the clear; they are functions of the `M_r^gamma`, which are uniform for `gamma != 0` | S: `iop-prover/src/basefold/opening.rs:47`, `iop-prover/src/fri/fold.rs:288, 370`; D: 7.2 "Zero knowledge" |
| M6 | **Opened leaves** | A query reveals `Enc(M_r)[e]` (covered by the pad, M2) and `Enc(w_r)[e]`, which is `gamma^-1 (Enc(M_r^gamma)[e] - (1 - gamma) Enc(M_r)[e])` | D: 7.2; S: leaf content as in M1 |
| M7 | **Inner prover messages** (sumcheck round coefficients, claimed evaluations, layer claims) | One-time pad: `send_one` sends `m + k`, `k` the next key of `z_pre`; one key per message, never reused | S: `zk_wrapped_prover_channel.rs:246-255` (encrypt), `181-185` (key counter), `165-167` (keys uniform); verifier `spartan-verifier/src/wrapper/zk_wrapped_channel.rs:192-202`; circuit `builder_channel.rs:72-79`; D: 7.1 step 2 |
| M8 | **Inner query target** (the trace oracle's linear-query target) | Sent as `c = s + k`; the opening receives the relation `<pi, t> + <z_pre, e_k> = c` | S: `zk_wrapped_prover_channel.rs:323-346`, `zk_wrapped_channel.rs:300-348`; D: 7.1 equation (9) |
| M9 | **Wrapper constraint check** (the sumcheck of `a b - c` over the wrapper's constraints) | Masked multilinear-extension check: mask `g = sum_i g_i(X_i)`, each `g_i` of degree 2, coefficients in the committed table `g'`; prover sends the mask's claim, verifier samples a blend challenge, rounds carry `main + blend * mask` | S: `spartan-prover/src/lib.rs:236-267, 453`, `ip-prover/src/sumcheck/zk_mlecheck.rs:200-273`, `ip/src/mlecheck.rs:83-114`; D: 6.3.2, Protocol 6.2 |
| M10 | **Wrapper products `(a, b, c)`** sent in the clear | Two dummy multiplication constraints with uniform operands in **each** committed segment | S: `spartan-prover/src/lib.rs:465` (sent), `514-524` (dummy values), `spartan-frontend/src/constraint_system.rs:370-391`, `spartan-verifier/src/constraint_system.rs:62-77`; D: 6.4 (witness segment only) |
| M11 | **Precommit contribution `s_pre`** sent in the clear | A linear image of `z_pre` (the keys); covered by the precommit segment's own dummy constraints (M10) | S: `spartan-prover/src/lib.rs:299-302`, `spartan-verifier/src/lib.rs:215-217`; D: 6.2, 6.5.2 |
| M12 | **Mask evaluation `g(r)`** sent in the clear | Determined by the messages already sent and `f*`; simulated by programming the single query on `g'` | S: `zk_mlecheck.rs:266-269`; D: appendix D, simulator step 4 |

### 1.3 What is sent in the clear and why it is claimed safe

| Channel call | What travels | Witness-dependent | Evidence |
|---|---|---|---|
| `observe_words` | the public input words | no (public) | S: `zk_wrapped_prover_channel.rs:289-292`, `zk_config.rs:229` |
| `sample`, `sample_bits` | Fiat–Shamir challenges | no | S: `zk_wrapped_prover_channel.rs:269-273, 293-295` |
| `observe_one` | values the verifier already holds | no | S: `zk_wrapped_prover_channel.rs:264-267` |
| `send_public_claim` | the wiring evaluation, once per proof | no, see below | S: `prover/src/prove.rs:252`, `verifier/src/protocols/shift/verify.rs:308`; the only caller outside tests and `m4-*` (S: search of the tree) |

**The wiring claim** (`zk_config.rs:239-250`). The values that become public are: the claimed
evaluation `wiring_eval` and its input point, which is `r_segment`, the operand batch challenges,
`r_s_inner`, `r_v_inner`, `r_s_outer`, `r_v_outer`, `r_y`, `r_x` (S:
`shift/verify.rs:314-336`). The verifier recomputes the wiring multilinear of the constraint
system at that point and rejects unless it equals the claim (S: `shift/verify.rs:377-388`).
Argument that nothing about the witness is revealed (R): every input is read with
`public_value`, which returns a value only for a wire computed from constants, public inputs and
sampled challenges, and has none for anything that touched a key (S:
`zk_wrapped_channel.rs:37-45, 140-151`); the claimed value, in any accepted proof, equals a fixed
function of the constraint system and those challenges. The honest prover obtains it as
`monster_eval * shift_ind_eval^-1` (S: `prover/src/protocols/shift/phase_2.rs:309`), which is the
same function unless `shift_ind_eval = 0`, an event that depends on challenges only. The
Blueprint does not describe this message: 7.3 says all `N` non-oracle elements are padded (D).

**No other unmasked witness-dependent write was found** (S for the wrapper channel: every
`IPProverChannel` method either pads or is listed above, `zk_wrapped_prover_channel.rs:238-274`;
`send_many` is the trait default over `send_one`, `ip-prover/src/channel.rs:40-44`). The
wrapper's own messages (M9 to M12) and the opening's (M4, M5) go to the transcript unpadded by
design.

---

## 2. What is proven, and where

| Statement | Where | Model and bound | Status |
|---|---|---|---|
| **Theorem 6.3**: the masked multilinear-extension check (Protocol 6.2) is honest-verifier zero-knowledge; the same mask on a bare sumcheck is so only in odd characteristic | D: 6.3.2; proof in appendix D (Lemma D.1 and the simulator) | honest verifier, interactive; statistical distance `O(1)/|K|` (the event that the blend challenge is 0) | proven in the Blueprint |
| **Dummy-constraint masking**: the revealed `(a, b, c)` are independent of the real witness | D: 6.4 | stated as "uniform subject to `a b = c`", no proof | stated, not proven; see 2.2 |
| **Batched ZK BaseFold is HVZK** whenever the source protocol is | D: 7.2 "Zero knowledge" | honest verifier, interactive; distance `1/|K|` (the event `gamma = 0`); **under Lemma 7.2** | simulator given; rests on the deferred lemma |
| **Composed simulator**: pads, then IronSpartan's simulator, then the opening's | D: 7.3 "Security" | honest verifier; "after Fiat–Shamir a non-interactive zero-knowledge argument in the random oracle model" | three-layer description; the Fiat–Shamir step is asserted, not proven |

### 2.1 The deferred lemma

**Lemma 7.2 (Pad independence; proof deferred)** (D: 7.2). For a witness-dependent merged oracle
`M_r` with pad `P_r`, `|P_r| >= q`: for every set of at most `q` distinct codeword positions, the
functionals `M_r -> Enc(M_r)[e]`, restricted to the coordinates `P_r`, are linearly independent.
The Blueprint says these are "the codeword functionals that the analysis of Diamond [Dia25]
treats" (Diamond, *Zero-Knowledge Polynomial Commitment in Binary Fields*, ePrint 2025/1015),
that the lemma must hold for every opened set with no failure term, and that it "is not automatic
for arbitrary pad coordinates, so it constrains where the compiler places `P_r`".

What rests on it: the uniformity of every opened symbol of `Enc(M_r)` (M2, M6), for both round
oracles, hence the hiding of the trace, of the keys `z_pre` (and through them of every padded
inner message, M7, M8), of `z_wit` and of the mask table `g'`. Nothing in the folding phase
rests on it (that is the mask's job, M4, M5).

**ePrint 2025/1015 has been read (2026-11-19); section 2.1a below.** The Blueprint's Lemma 7.2
is a statement about arbitrary pad coordinates `P_r`; the paper proves one case of it (its
Lemma 4.4, a pad on the high novel-basis coefficients over a domain disjoint from the message
subspace) and the pin uses another layout, so the paper's proof does not cover the code as
written. What stands for the layout at the pin: the interpolation argument below (R), and the
rank computation through the real encoder at the leaf's real sizes (`tests/zk_pad_rank.rs`, M:
both zero-knowledge round oracles, length 2^17, rank 232 of 232 at rate 1/2 and 116 of 116 at
rate 1/8, at the positions `0..q` and at 6 random position sets each; rank 0 at `0..q` without
the relabeling). The rank test samples position sets; the interpolation argument is what covers
every set. Exactly this rests on the lemma and on nothing else: that the `q` opened symbols of
`Enc(M_r)` per round oracle are jointly uniform given the rest of `M_r`.

**The code proves it for its own layout** (S: `layout.rs:14-27`): the encoder reads entry `i` as
the coefficient of the novel-basis polynomial `X_rev(i)`; the relabeling `zk_commit_index`
(reverse and complement the index bits) puts coordinate `2^l - 1 - c` on coefficient `c`; the pad
is the top `q` coordinates, so it fills coefficients `0..q`, whose basis polynomials span the
polynomials of degree below `q`; evaluations of those at `q` distinct points are independent by
interpolation. We find the argument complete (R): `deg X_c = c`, and distinct positions are
distinct points of the domain. Tests at toy size: rank `q` at positions `0..q` and at 16 random
sets, and rank failure without the relabeling (S: `channel.rs:1559-1626`); every `Enc(M_r)`
symbol differs between two prover seeds (S: `channel.rs:1637-1681`); the index arithmetic (S:
`layout.rs:308-317`).

### 2.1a ePrint 2025/1015 against the code and against findings F-1 to F-3

Source: Benjamin E. Diamond, *Zero-Knowledge Polynomial Commitment in Binary Fields*, IACR ePrint
2025/1015 (read in full; marks **P** = stated in that paper at the place given). Provenance
labels as the briefing requires.

| Subject | What the paper says (P) | The code at the pin (S, D) | Label and verdict |
|---|---|---|---|
| Pad independence | Lemma 4.4: for fixed low coefficients and `kappa` distinct points of `S^(0)`, the map from the `kappa` high novel-basis coefficients `t_(2^l + j)` to the evaluations is a bijection. The proof factors the matrix as `diag(X_(2^l)(u_i))` times the Vandermonde of `X_0 .. X_(kappa-1)`; the diagonal is nonsingular because `S^(0) = beta_(l+R+1) + <beta_0 .. beta_(l+R)>` is disjoint from `<beta_0 .. beta_(l-1)>`, which costs one more dimension of the code (Construction 4.1, Setup: the code is `RS[2^(l+1+R), 2^(l+1)]`) | the pad is placed by `zk_commit_index` on novel-basis coefficients `0 .. q` of the merged oracle and the domain is the code's ordinary one (section 2.1) | **Adapted** (by the Binius64 developers; the adaptation is theirs, not ours). Changed: the pad sits on the low coefficients, so the diagonal factor is absent and no disjoint domain is needed; what remains is exactly the second factor of the paper's proof, the Vandermonde of `X_0 .. X_(kappa-1)`, which the paper calls standard and proves by the change of basis to monomials. Our interpolation argument in 2.1 is that step. **Lemma 7.2 for the pin's layout follows from the last paragraph of the proof of Lemma 4.4; it is not Lemma 4.4 itself.** N1 is closed with this citation |
| How many pad coordinates | `kappa = gamma * 2^theta`: the number of points of an oracle the verifier opens, queries times the coset size (Construction 4.1, Setup) | pad `q` = the row's query count; a leaf of a zero-knowledge round oracle holds one symbol of `Enc(M_r)` and one of `Enc(w_r)` (`docs/parameters.md` section 3.2, "leaf 2 elements + salt"), so a query reveals one point of `Enc(M_r)` | consistent with the paper while a query opens one point of each witness-dependent codeword; a layout that opened a coset of `2^theta` points of `Enc(M_r)` a query would need `q * 2^theta` pad coordinates. The rank test (`tests/zk_pad_rank.rs`) measures the rank at `q` positions, which is this case |
| The mask | Construction 4.1 steps 1 to 4, after Aurora (the paper cites [Ben+19, section 5.1]): a second, purely random polynomial as long as the padded input; folding and the sumcheck run on `alpha * f + f'`, the challenge multiplying the **witness** oracle. Theorem 4.3: the real and simulated views are **identical** (no failure term) | the pin folds `(1 - gamma) * M + gamma * mask` (S: `iop-prover/src/basefold/channel.rs:355-359`, `extrapolate_line(message, mask, gamma)`; `iop/src/basefold/channel.rs:246`; D: 7.2 gives distance `1/|K|` for `gamma = 0`) | **Adapted** by the Binius64 developers. With the paper's form a zero challenge reveals `f'` only and nothing is lost; with the pin's form a zero challenge sends the unmasked messages, which is finding F-3. Our fix (VENDOR.md change 5: the prover stops) is **Original (the Ycash developers, 2026)** as a patch of the pin, and is consistent with the paper: for `gamma != 0` the pin's combination is `gamma` times the paper's with `alpha = (1 - gamma) / gamma`, and `gamma -> alpha` is a bijection from the nonzero elements onto the elements other than `-1`, so the pin's verifier never draws the paper's `alpha = -1` and otherwise draws `alpha` uniformly (R). The paper's form would need no guard; changing the pin to it is a protocol change we did not make |
| Salted leaves | Section 4.1: in the explicitly programmable random-oracle model the standard BCS transform is **not** zero-knowledge for this scheme (a distinguisher holding the witness backfills the pad from the opened evaluations by Lemma 4.4 and recomputes the Merkle root); the zero-knowledge variant of [BCS16, section 3.2] must be used. Ben-Sasson, Chiesa, Spooner, ePrint 2016/116, section 3.2 (read): leaf `i` stores `rho(v_i ‖ r_i)` with `r_i` uniform in `{0,1}^(2 lambda)`, and the path carries `r_i` | at the pin a leaf of a zero-knowledge round is `H(Enc(M_r)[e], Enc(w_r)[e])` with no salt (finding F-1) | finding F-1 is the departure the paper's section 4.1 warns of, softened at the pin only by the 128-bit mask symbol in the same leaf. Our fix (VENDOR.md change 4, a 256-bit salt in every leaf of a zero-knowledge round, carried in the opening) is **Published**: it is the construction of ePrint 2016/116 section 3.2 at `lambda = 128`, as ePrint 2025/1015 section 4.1 prescribes. Fold-round oracles are unsalted here; the paper's simulator answers those queries honestly (proof of Theorem 4.3, step 6), so they need no hiding |
| Randomness | pad and mask coefficients are sampled uniformly and independently (Construction 4.1, Commit step 2 and P step 1) | finding F-2: `par_rand` derived seeds as `base XOR i` | our fix (VENDOR.md change 3) restores what the construction assumes; **Original** as a patch |
| Model | Definition 3.3: honest verifier, IOP model, identical distributions; section 4.1: computational zero knowledge in the explicitly programmable random-oracle model after the salted transform | as the Blueprint | same model as section 2's table |
| Outside the paper | Section 5: "it doesn't handle ring-switching or small-field commitment", and no higher-level PIOP | the ring switch, the wrapper (IronSpartan), the masked check and the batching of two round oracles in one opening | the paper supports the opening only. Theorem 6.3 and the dummy-constraint masking are the Blueprint's; N3 stays open |

For the mixed form adopted for category 1 (rule Z: every mask is sampled in the 256-bit field):
the paper samples `t'_j` uniformly in `L`, the field the challenge `alpha` is drawn from
(Construction 4.1, P step 1 and step 3). A mask confined to a subfield is not the paper's
construction, and its Lemma 4.5 (the surjectivity of the mask's evaluation onto `L`) fails for
it. Rule Z is what the paper states.

### 2.2 Not proven anywhere we could find

| # | Gap | Detail |
|---|---|---|
| N1 | Lemma 7.2 in a paper | closed (2.1a): ePrint 2025/1015 Lemma 4.4 proves the high-end layout over a disjoint domain; the pin's low-end layout rests on the Vandermonde step of that proof, which is the argument of 2.1 |
| N2 | The encoder's coefficient order | the argument needs "entry `i` is the coefficient of `X_rev(i)`"; it is stated in a comment (S: `layout.rs:14-16`) and exercised through the real encoder at one toy size (S: `channel.rs:1570`) and, since the second pass, at the leaf's size (`tests/zk_pad_rank.rs`, M) |
| N3 | `(a, b, c)` with the code's check | the code checks `a b - c = eval` (S: `spartan-verifier/src/lib.rs:352`), not `a b = c`, and blinds both segments; the comment claims "statistically close to uniform" for two constraints (S: `spartan-frontend/src/constraint_system.rs:384-390`). Our sketch (R): the two constraints' shares are `(al1 a1 + al2 a2, al1 b1 + al2 b2, al1 a1 b1 + al2 a2 b2)`; given the first two, the third is `c1 (a1 - u)(b1 - v) + const` with `c1 = al1 (1 + al1/al2)`, a product of two independent uniform elements, at distance about `1/|K|` from uniform when `al1`, `al2` are nonzero and different. No written proof (U) |
| N4 | The mask in the code's form | the code uses `g = sum_i g_i(X_i)` with constants, `n(d+1)` coefficients (S: `ip/src/libra.rs:5-8`); the Blueprint uses `g_c + sum_j g_j(X_j) X_j`, `1 + nd` coefficients (D: 6.3.1). The message map is onto in both; Lemma D.1's bijection becomes a surjection (R) |
| N5 | Hiding of the hash commitment (at the pin; fixed by local change 4, finding F-1) | no salt on any leaf (S: `spartan-frontend/src/constraint_system.rs:400-402` "the leaves carry no salt"; no salt found in `iop*/src/merkle_tree`). The Blueprint's one sentence: every opened leaf "also carries a symbol of the uniform mask, which already salts it" (D: 7.2). For **unopened** leaves there is no statement. See finding F-1 |
| N6 | The public wiring claim | not in the Blueprint; argued in 1.3 (R) |
| N7 | Fiat–Shamir | HVZK to non-interactive zero knowledge in the random oracle model is asserted (D: 7.2, 7.3); the transcript order it needs (mask claims before their challenges) is as required (S: `channel.rs:320-321`, `zk_mlecheck.rs:210-213`) |
| N9 | The wrapper circuit is built with every word zero (second pass) | `IronSpartanBuilderChannel::sample_bits` returns `Word::ZERO` and its `subset_sum` and `select` are evaluated on whatever word they are given, which at build time is zero (S: `spartan-verifier/src/wrapper/builder_channel.rs`); the verifier's wrapped channel evaluates them on the real word (S: `zk_wrapped_channel.rs`). The two agree only if the inner verifier, run through the wrapper, never selects by a word. This is a completeness and soundness condition of the wrapper, not a zero-knowledge one. Evidence that it holds for the two shapes built here (M): the in-circuit wrapper channel of local change 6 panics on either call, and the toy statement and the wallet leaf both record without reaching it. Not established for every circuit shape (U). **Closed 2026-11-19 (third agent, VENDOR.md change 8):** the builder channel's words are `BuilderWord::{Fixed, Unknown}`; a statement or sampled word is `Unknown` and `select` / `subset_sum` by it stop the build, so a wrapper circuit exists only for a verifier that never selects by such a word (S; tests `a_verifier_that_selects_by_a_sampled_word_does_not_build`, `a_verifier_that_sums_by_a_statement_word_does_not_build`, run). The same change set offers committed derivation (the wrapper's derived wires become constrained private wires). Its effect on zero knowledge (R, not checked by computation): the values moved are functions of public values only, so nothing secret moves into or out of a committed segment; the private segment's blinding is sized by the query count as before (`BlindingInfo::for_fri_queries`), and the second round oracle is 2^20 wires in place of 2^17. The statistical test (`tests/zk_statistics.rs`) runs on the committed layout; the pad-rank test (`tests/zk_pad_rank.rs`) runs on the pin's layout only (memory) |
| N10 | Upstream's comment on unopened leaves (second pass) | `BlindingInfo::for_fri_queries` adds one dummy wire and says "the spare degree of randomness keeps an unopened leaf unguessable, as a salt would" (S: `spartan-frontend/src/constraint_system.rs:398-403`). One coordinate of the message does not reach every codeword symbol on a linear domain (section 3, P2) and is one value shared by all leaves; what hid an unopened leaf at the pin was its mask symbol (F-1). Superseded by the salts |
| N8 | `s_pre`, `s_wit` | the simulator "simulates the segment-query targets" (D: 7.3) without detail; depends on N3 for the precommit segment |

Differences between code and Blueprint that do not weaken the construction (S, D): each
committed segment also carries `q + 1` dummy wires in no constraint
(`constraint_system.rs:402-407`) and the mask table has `q + 1` spare entries
(`spartan-verifier/src/constraint_system.rs:93-95`); with the round-level pad these are redundant.

---

## 3. The three pitfalls

### P1: Libra's mask in characteristic 2

Ours (`zk-masked-sumcheck.md`, summary and section 2): "Libra's mask `a0 + sum_i g_i(x_i)` does
not hide a sumcheck over `{0,1}^n` in characteristic 2"; inside an `eq` factor it is perfect
(section 3.4, Corollary B).

Binius64: **avoided.** The only masked sumcheck on the proving path is the wrapper's constraint
check, and it is the `eq`-weighted form: the round relation is `s = (1 - z) R(0) + z R(1)` and
the prover sends the coefficients of degree at least 1 (S: `ip/src/mlecheck.rs:116-174`,
`zk_mlecheck.rs:250-254`); the mask's round polynomial is `g_i(X) + constant`, so the sent
coefficients carry `g_i`'s own coefficients with factor 1 (S: `zk_mlecheck.rs:105-133`). This is
our Corollary B. The code says so itself (S: `ip/src/mlecheck.rs:77-80`), and the Blueprint has
the failure as section 6.3.1 "Libra and Its Failure in Characteristic 2" with the rank
computation in Lemma D.1 (rank `1 + d`, the same number as ours) (D). The inner protocol's
sumchecks are plain sums and are not masked at all; they are one-time padded (M7), which needs
no algebra. The opening's sumcheck runs on `M_r^gamma` (M5).

### P2: linear evaluation domain

Ours (`zk-hiding-commitment.md`, summary and Lemma E, section 3.1): random coefficients appended
to a lane hide opened rows "only if the evaluation domain is a coset that avoids the zero set of
the randomness' basis polynomial"; on the linear subspace a rate-sized fraction of rows is a
function of the witness alone.

Binius64: **avoided, by a different route.** The domain is a linear subspace containing 0 (S:
`layout.rs:16`; Gao–Mateer basis, `iop/src/fri/verify.rs:151-154`), no coset. The pitfall is
named in the code (S: `layout.rs:14-19`: a symbol at a position in `U_k` reads only low
coefficients, and "no pad outside the extents reaches them") and removed by putting the pad on
coefficients `0..q` instead of above the message (S: `layout.rs:21-27`, `channel.rs:173-178`). In
the terms of our Lemma E the randomness' basis polynomial is then `X_0 = 1`, whose zero set is
empty (R). The unrelabeled layout is shown to fail at position 0 (S: `channel.rs:1620-1626`).
Second layer: each leaf's other symbol is the mask's, so the folding phase never sees `M_r`.
The Blueprint does not describe the relabeling; it only says the lemma "constrains where the
compiler places `P_r`" (D: 7.2).

### P3: a mask that fails at a particular challenge

Ours (`zk-masked-sumcheck.md`, summary and section 3.5): the weighted mask "is correct only
outside the event some `r_k = 1`".

Binius64: **no excluded round challenge; two excluded blend values.** The message map of the
masked check is onto for every `z` and every round challenge (D: Lemma D.1 "with no condition on
the challenges"; S for the round form: `zk_mlecheck.rs:105-133`; our Corollary B covers `tau_j`
in `{0, 1}`). The construction does fail when the blend challenge of the masked check is 0 (the
rounds are then sent unmasked: `zk_mlecheck.rs:213, 250-251`) or when `gamma = 0` (the opening
then runs on `M_r` itself: `channel.rs:321-336`). Both are acknowledged (D: Theorem 6.3 "the
event alpha = 0", 7.2 "condition on gamma != 0"), each has probability `2^-128`, and the prover
does not test for them (S: no check at either place). After Fiat–Shamir the challenge is computed
by the prover, not chosen by a verifier. Finding F-3.

---

## 4. Randomness

| Value | Drawn at | From |
|---|---|---|
| One-time-pad keys | `zk_wrapped_prover_channel.rs:165-167` | the caller's `rng`, by `&mut` (`prover/src/zk_config.rs:153`) |
| Precommit segment's dummy wires and dummy constraints | `spartan-prover/src/lib.rs:510-524` via `zk_wrapped_prover_channel.rs:169-176` | the caller's `rng` |
| Private segment's dummy wires and constraints | `spartan-prover/src/lib.rs:252-259, 510-524` | the caller's `rng` (moved into `finish`, `zk_config.rs:195`) |
| Mask table `g'` (all of it) | `spartan-prover/src/lib.rs:246` | the caller's `rng` |
| ZK pads | `iop-prover/src/basefold/channel.rs:174-176` | the channel's `StdRng`, seeded once from the caller's `rng` (`channel.rs:160`, `zk_config.rs:147`) |
| Masks `w_r` | `iop-prover/src/fri/encode.rs:137-138` | per packed element, a fresh `StdRng`. At the pin its seed was one base seed XORed with the element's index; since local change 3 each seed is 32 fresh bytes of the channel's `StdRng` (`utils/src/rand.rs`) |
| Leaf salts (local change 4) | `iop-prover/src/basefold/channel.rs`, `commit_round_oracle` | the channel's `StdRng`, two elements per leaf |

S: `ZKProver::prove` takes `rng: impl CryptoRng` (`prover/src/zk_config.rs:130-135`); the trait
bound is `CryptoRng` at every step above. `StdRng` is the `rand` 0.10 standard generator
(workspace `Cargo.toml:75`; ChaCha12 from memory, not checked in the vendored registry, U).

Fixed seeds: the only one outside test modules is `StdRng::seed_from_u64(0)` in
`create_channel_without_zk` (S: `iop-prover/src/basefold/compiler.rs:127-144`), which asserts that
no round is zero-knowledge and is not reached from `ZKProver::prove`. Search: `seed_from_u64`,
`from_seed`, `SmallRng`, `OsRng`, `rand::rng()` over the non-test parts of `prover`,
`spartan-prover`, `iop-prover`, `ip-prover`, `hash-prover`, `math`, `transcript`, `utils` (S).

Our callers pass `rand::rng()` (S: `tests/wallet_prove.rs:44`, `examples/leafbench.rs:79`);
`ZkLeaf::prove` accepted any `CryptoRng` when this review was written; it now draws from `rand::rng()` itself (S: `src/prove.rs`). Finding F-4, fixed.

Unmasked witness-dependent transcript writes: none found; see 1.3.

---

## 5. Checklist

Form of `zk-implementation-checklist.md`. That list is written for the W-I and W-M openings; the
rows below are the properties it tests, restated for this construction.

| # | Item | Result |
|---|---|---|
| C1 | Opened rows are independent of the witness for every set of at most `q` positions (our A1/B1, by pad placement instead of a coset) | confirmed in code: `layout.rs:14-27, 153-158`, `channel.rs:173-178`; toy test `channel.rs:1570`; through-the-code check at the leaf's size: not determined (N2) |
| C2 | At most `q` distinct positions of each masked codeword are opened | confirmed: `batch.rs:94-107`, `verify.rs:193-196` |
| C3 | Salted leaves (our A2/B2) | **finding F-1**, fixed: 256-bit salt per leaf of every zero-knowledge round oracle (local change 4) |
| C4 | Every sumcheck outside the opening is masked or padded (A4/B4) | confirmed: inner padded (`zk_wrapped_prover_channel.rs:246-255`), wrapper masked (`zk_mlecheck.rs:200-273`) |
| C5 | Libra's mask only inside an `eq` factor | confirmed: `ip/src/mlecheck.rs:77-80, 166-174` |
| C6 | Mask claim before its challenge | confirmed: `zk_mlecheck.rs:210-213`, `channel.rs:320-321` |
| C7 | One fresh mask per sumcheck; mask degree covers the main round polynomial | confirmed: one masked check per proof; assertion `zk_mlecheck.rs:242-248`; degree 2 `spartan-prover/src/lib.rs:238` |
| C8 | Revealed evaluations carry their own randomness (A8/B8) | confirmed for `(a, b, c)` and `s_pre` in code (`constraint_system.rs:370-391`); proof: not determined (N3) |
| C9 | Opening's mask is uniform on every slot (B9) | confirmed: `encode.rs:133-139` |
| C10 | Mask and oracle in the same leaf; fold before every other round (B10) | confirmed: `encode.rs:142-159`, `channel.rs:312-336` |
| C11 | One key per padded value, never reused | confirmed: `zk_wrapped_prover_channel.rs:181-185, 332-334` |
| C12 | Keys committed before any challenge | confirmed: `docs/transcript-binding.md` row 3 |
| C13 | Generator: cryptographic, fresh per proof (A14/B13) | confirmed for the bound (`CryptoRng`); mask seeding: **finding F-2**, fixed (local change 3); caller's source: **finding F-4**, fixed |
| C14 | Wire audit: every value sent is padded, masked or public (A15/B14) | section 1.2 and 1.3; public wiring claim argued, not in the Blueprint (N6) |
| C15 | No excluded challenge | **finding F-3**: `gamma` has no excluded value since change 25 (section 8 item 3); the blend challenge 0 of the masked check stays excluded, and the prover releases no proof there (local change 5) |
| C16 | Through-the-code simulator (A16/B15) | **finding F-5**: (a) the rank test at leaf size is built; (b) no simulator exists |
| C17 | Statistical test on real proofs | section 7 |

---

## 6. Findings

Status after the second pass (2026-11-19; the text of each finding below is the first pass's):

| Finding | Was it a leak | Status | Test that fails on the pinned code |
|---|---|---|---|
| F-1 | No leak demonstrated. The hiding of every unopened leaf rested on 128 bits where our Lemma M asks 256 | fixed, lead architect's decision: option (b), 256-bit salts (VENDOR.md change 4). Measured: a proof verifies; flipping any byte of the first opened leaf's salt is rejected; a verifier expecting no salt rejects a salted proof and the reverse; the opening grows by `salt x queries` bytes (`salted_commitment_round_trip_and_tamper`). The wallet proof grows by `2 x q x 32` bytes | `no_leaf_digest_of_a_zk_round_is_the_hash_of_its_symbols_alone` (`iop-prover`): with the salting switched off it fails on the first leaf |
| F-2 | No leak demonstrated; an assumption beyond the generator's security | fixed (change 3) | `seeds_of_different_indices_are_not_related` and `seeds_are_sequential_outputs_of_the_callers_generator` (`utils`): both fail on the pinned function (run) |
| F-3 | A leak with probability 2^-127 per proof | fold challenge `gamma`: **removed, not guarded** (change 25, section 8 item 3: no challenge is excluded; test `a_zero_fold_challenge_opens_the_mask`). Blend challenge of the masked check: fixed by change 5, the prover panics and releases nothing; `ZkLeaf::prove` does not catch the panic, the wallet proves again | `a_zero_blend_challenge_stops_the_prover`, `a_zero_fold_challenge_stops_the_prover`: at the pin both calls return a proof (by reading; the pinned code was not run with the programmed channels) |
| F-4 | Misuse hazard | fixed in the first pass (`src/prove.rs`) | |
| F-5 | Not a leak: missing evidence | (a) built: `tests/zk_pad_rank.rs`, fails without the relabeling (rank 0 of `q`); (b) the opening's simulator is **not built** | |

The statistical test (section "Statistical test on real proofs") covers the salts without a
change: it tests every bit of the proof, and the salts of the opened leaves are proof bytes.
It was re-run after the fixes and passes (`bench/results/tests-20261119-b.txt`).

1. **F-1. Unopened leaves have no salt; their hiding is an unproven one-line claim.** A leaf is
   the pair `(Enc(M_r)[e], Enc(w_r)[e])` hashed without a salt. For an opened leaf nothing more
   is needed. For an unopened leaf the digest travels in authentication paths; someone who can
   guess the whole committed vector `M_r` (trace and pad) can test the guess only by also
   guessing the 128-bit mask symbol of that leaf, one hash evaluation per candidate (R). That is
   128 bits against a classical search and about `2^64` Grover iterations per candidate and leaf,
   where our Lemma M (`zk-hiding-commitment.md` section 4) is written for 256-bit salts.
   *Fix (either):* (a) write the lemma for this commitment, in `docs/`, in the random-oracle
   model with the mask symbol as the salt, state the bound for classical and quantum queries and
   have the lead architect accept the number; or (b) add a 32-byte salt per leaf to the two
   masked input oracles in the vendored Merkle scheme, opened with the leaf, and record it in
   VENDOR.md. Acceptance for (b): a proof verifies; a proof with a changed salt is rejected; the
   size increase equals `2 x q x 32` bytes.
2. **F-2. Mask seeds are related keys.** `par_rand` gives element `i` the seed `base XOR i`
   (`utils/src/rand.rs:25-37`), so the uniformity of `w_r` rests on the generator being secure
   under related seeds, an assumption stronger than the one a single generator needs. *Fix:* in
   the vendored `par_rand`, draw each chunk's seed from the base generator in sequence (or use
   one key with the index as the stream number); acceptance: a test that two indices' seeds are
   outputs of the generator, and the existing proofs still verify.
3. **F-3. No guard for the two excluded challenges.** With the blend challenge 0 the wrapper's
   round polynomials go out unmasked; with `gamma = 0` the opening runs on `M_r`. Probability
   `2^-127` per proof in total. *Fix:* add to the vendored prover a check after each of the two samples that restarts the
   proof with fresh randomness when the value is 0; acceptance: a unit test with a programmed
   challenger that returns 0 once and sees a second, valid proof. The lead architect may accept
   the `2^-127` event instead; then it is recorded here as accepted.
4. **F-4. Our API lets the caller choose the generator.** `ZkLeaf::prove(values, rng)` accepts
   any `CryptoRng`, including a seeded one; the wallet must never prove with a reproducible
   stream, since two proofs with the same stream and different witnesses reuse every key and
   mask. *Fix:* make the public entry `ZkLeaf::prove(values)` draw from the operating system's
   generator itself, keep the `rng` form crate-private for tests; acceptance: no call site outside
   `tests/` passes a generator, and a test shows two proofs of one witness differ in every
   ciphertext.
5. **F-5. No witness-free simulator and no pad ledger in code.** The zero-knowledge claim is
   backed by documents and two toy tests, not by a simulator run through the prover's code (our
   checklist items A16/B15). *Fix:* build, in this repository's `tests/`, (a) the rank test of
   `channel.rs:1570` at the leaf's real round sizes and query count for both round layouts, and
   (b) a simulator for the opening as written in the Blueprint 7.2 (sample `M_r^gamma`, compute
   `s'` by equation (10), run the honest opening, sample the opened `Enc(M_r)` symbols) that
   yields accepting openings under a programmed challenger; acceptance: both pass, and (a) fails
   when the relabeling is removed.

Stale comments, no action beyond a note in VENDOR.md if touched: the field comment on
`precommit_oracle` in `zk_wrapped_prover_channel.rs` says the keys are "to be wired up in a
follow-up" while `send_one` already encrypts with them; `BlindingInfo::for_fri_queries` says `q`
random wires make every opened symbol uniform, which on a linear domain is true only for the
round-level pad of `layout.rs`.

Outside this review but seen: `SECURITY_BITS = 96` fixes `q` (S: `verifier/src/verify.rs:37`,
`zk_config.rs:111`); raising the query count for category 1 raises the pad with it, since both
read `n_test_queries` (S: `iop/src/basefold/compiler.rs:65, 73`). It belongs to
`docs/parameters.md`.

### Open for the lead architect

- F-1: accept 128-bit mask symbols as the leaves' salt with a written lemma, or add 256-bit
  salts.
- F-3: guard the two zero challenges, or accept `2^-127` per proof.
- Lemma 7.2 against ePrint 2025/1015: read and compared (2.1a). For the external reviewer: the
  pin's pad layout and its blend with the challenge on the mask both differ from the paper's
  Construction 4.1.
- Whether N3 (the distribution of `(a, b, c)` under the code's check) is to be proven on paper
  or checked by exact computation over a small field in the style of `zk-lemma/`.
- The honest-verifier model: the Blueprint proves nothing for a verifier who picks challenges;
  our use is non-interactive, so the proofs' model matches the deployment.

---

## Statistical test on real proofs

`tests/zk_statistics.rs`, run 2026-11-19 (load 6.3, rate 1/2, 17 s).

- Two witnesses for the same public inputs (`valid-shape-0`: one real spend, one dummy): the
  second replaces the dummy's whole unused opening (`nk`, `rho`, `rcm`, `salt`, `rkh`, `pos`, 60
  siblings). 16,077 of the committed witness words differ.
- 96 zero-knowledge proofs of each (394,288 bytes each at the pin; with the salts of local change 4 the length grows by 2 x 232 x 32 = 14,848 bytes, computed, and the figures below are the first run's, not re-recorded; the length is the same in every proof).
  For each of the 3,154,304 bit positions, the two-sample statistic `z^2 = (a - b)^2 / (2 N p (1 - p))`
  with `a`, `b` the number of proofs with the bit set.
- Result (**M**): no bit is constant; mean `z^2` = 1.00429 against 1.00524 expected under
  independence (`2N / (2N - 1)`), standard deviation of the mean 0.00080; largest `z^2` 27.1
  (a bit fixed under one witness and fair under the other would give 192).
- Control (**M**): the transparent proof is deterministic and 181,766 of its 182,480 bytes
  differ between the two witnesses.

What it shows: no proof bit is a deterministic or biased function of the changed witness
words at the resolution of 96 samples. It is not a proof of zero knowledge, it does not see
leakage that is not a per-bit bias (for example a linear relation among several opened
symbols), and it does not replace finding F-5 (a witness-free simulator and a rank test at leaf
size). After this review `ZkLeaf::prove` no longer takes a generator from the caller (F-4 fixed
in `src/prove.rs`).

---

## 8. Third pass (2026-11-19): the citation audit's corrections, applied

Source of the list: `yugen-proofs/docs/CITATION-AUDIT.md` (findings C-2, C-4, C-5, C-8 and the
smaller corrections). Each citation below was read again for this pass in the text layer of the
reference copy (the page renderer is not installed, so
formulas were read as extracted text): ePrint 2025/1015 pages 4 to 8; ePrint 2026/391 Lemma 3.29
and Appendix B, Lemma B.2; ePrint 2016/116 Theorem 7.1, Lemma 7.5, Section 3.2 with Lemma 3.4;
ePrint 2019/317 Section 4.1; ePrint 2024/504 Construction 3.1 and the statement of Theorem 3.5.
Full entries: `REFERENCES.md`.

1. **N1 is settled by citation. Published.** The code's pad layout (pad on novel-basis
   coefficients `0..q`, linear domain) is the encoding of Chiesa, Fenzi, Weissenberg,
   "Zero-Knowledge IOPPs for Constrained Interleaved Codes", ePrint 2026/391 (revision of
   2026-11-16), Lemma 3.29: `fhat(X) = sum_{j in [t]} r_j X^(j-1) + sum_i v_i X^(t+i-1)` evaluated
   on the domain is a strong `t`-query zero-knowledge encoding with error 0 (there for monomials
   over a ring with a strong sampling set; in the novel basis `deg X_c = c`, so the span of
   `X_0..X_(q-1)` is the polynomials of degree below `q` and the statement is the same). It is
   also the last step of the proof of Lemma 4.4 of Diamond, "Zero-Knowledge Polynomial Commitment
   in Binary Fields", ePrint 2025/1015: "the Vandermonde associated with `X_0(X), .., X_(kappa-1)(X)`
   is also nonsingular. This fact is standard". Lemma 4.4 itself is the high-coefficient layout on
   a domain disjoint from the message subspace and is not what the code uses. The argument of
   section 2.1 (R) is therefore a restatement of a published lemma, not ours.
2. **Origin of the mask fold. Published, adapted by the Binius64 developers.** Committing a
   second, uniform polynomial of the same length and opening a random combination is
   Construction 4.1 of ePrint 2025/1015 (which cites Aurora for the idea). Its soundness is
   Theorem 4.2 there, a **proof sketch**: both events ("with high probability over alpha" by the
   Reed-Solomon proximity gap, and "except with low probability over alpha" for the claim) are
   stated without an explicit error. The count `n + 1` of `docs/parameters.md` 2a.4 is ours
   (Original, the Ycash developers, 2026: one line of `n` exceptional challenges by BCIKS20
   Theorem 4.1 and one root for the claim; unreviewed). Zero knowledge is Theorem 4.3 there:
   identical real and simulated views.
3. **F-3: the fold is now in the paper's orientation; no challenge is excluded** (VENDOR.md
   change 25). Construction 4.1 steps 3 and 4 use `f^(0) = alpha f + f'` and `s_0 = alpha s + s'`:
   the challenge multiplies the witness oracle and the mask is unscaled, so the folded message is
   uniform for every `alpha`, zero included. The pin's `(1 - gamma) M + gamma w` is the identity on
   `M` at `gamma = 0`. Built: a leaf holds `(Enc(w)[e], Enc(M)[e] + Enc(w)[e])`, the unchanged
   interleave fold gives `Enc(w) + gamma Enc(M)`, the prover folds to `w + gamma M`, the target
   is `s' + gamma s`. Label: **Published** construction; **Adapted** (the Ycash developers, 2026)
   in how it is realised (the order of the interleaved pair, so that no FRI code changes, and the
   `gamma` scaling of a round without a mask, which the one-oracle paper does not have). The
   prover's guard on `gamma` (change 5) is removed; the guard on the blend challenge of the
   wrapper's masked check stays (Blueprint Theorem 6.3 excludes that event). An opened leaf
   reveals the same two symbols as before (`Enc(M)[e] = v_0 + v_1`), so M2, M3, M6 and the pad
   count are unchanged. Error term: unchanged for the leaf and the nodes; `n + 2` for an opening
   that mixes masked and unmasked rounds (none here; VENDOR.md row 25).
4. **F-1 / N10: the salted compilation is required, not optional. Published.** ePrint 2025/1015
   Section 4.1: in the explicitly programmable random-oracle model the standard BCS transform of
   this scheme is not zero knowledge (a distinguisher holding the witness backfills the pad from
   the opened evaluations by Lemma 4.4, recomputes the Merkle tree and compares the root), and
   "we must use that transformation's zero-knowledge variant, given in [BCS16, section 3.2]".
   The alternative that N10's upstream comment points at, an unpredictable symbol in place of a
   salt, is ePrint 2026/391 Lemma B.2: distance at most `T 2^-kappa` for `T` oracle queries when
   every unopened symbol has min-entropy `kappa`. With a 128-bit mask symbol that is `T / 2^128`,
   not enough at a 128-bit target; with a 256-bit mask symbol (the `cat1` builds) it is
   `T / 2^256`, but the lemma is stated for leaves `H(x, f(x))` of one symbol and its use here
   would need the analogue of that appendix's Lemma B.1 for the fold: not claimed. The salts stay.
5. **N7: Fiat-Shamir, with the theorem's conditions.** Ben-Sasson, Chiesa, Spooner, "Interactive
   Oracle Proofs", ePrint 2016/116: Theorem 7.1 compiles a **public-coin** IOP (soundness from
   restricted state-restoration soundness); Lemma 7.5: if the IOP has `z`-statistical
   **honest-verifier** zero knowledge then the compiled proof has `z'`-statistical zero knowledge
   **in the explicitly-programmable random oracle model** with
   `z' = z + p(x) 2^(-lambda/4 + 2)`, `p` the proof length, through the Merkle tree with privacy of
   Section 3.2 (Lemma 3.4: `n 2^(-lambda/4 + 2)`, against a distinguisher of unbounded power,
   leaves salted with `2 lambda` bits; the salt length is as the audit's C-4 reads Section 3.2,
   the string was not legible in the text layer read here). What holds for this construction:
   the protocol is public coin; the IOP's honest-verifier zero knowledge is the Blueprint's
   (sections 2, 2.2: N3 open); the salts are 256 bits = `2 lambda` at `lambda = 128`. What does
   not: the exponent `lambda/4` gives no useful number at `lambda = 128`, so the quantitative
   bound used is the query-bounded `q N / 2^s` (Lemma M of `yugen-proofs`, the form of ePrint
   2026/391 Lemma B.2), **U** until written for this tree. **Quantum zero knowledge at 256-bit
   salts has no source** (audit C-8: CMS19's statement is for unbounded distinguishers and
   inherits the `lambda/4` exponent). Built for that: **the salt length is a field of the
   parameter row** (`Row::salt_bits`: 256, 384, 512, 576; VENDOR.md change 26), part of the
   statement identifier, tested at each length (`the_salt_length_is_a_parameter_of_the_layout`:
   verifies, a tampered claim is refused, the proof grows by exactly the added salt of the opened
   leaves, a verifier of another length refuses). Cost per opened leaf of a zero-knowledge round:
   32, 48, 64 or 80 bytes at the pin's field (two leaves a query: 2 x q x that); in a 256-bit
   field the salt is whole 32-byte elements: 32, 64, 64, 96 bytes.
6. **N4: Libra's mask. Published.** Xie, Zhang, Zhang, Papamanthou, Song, "Libra: Succinct
   Zero-Knowledge Proofs with Optimal Prover Computation", ePrint 2019/317, Section 4.1,
   Construction 1: `g = a_0 + g_1(x_1) + .. + g_l(x_l)`, `g_i(x_i) = a_(i,1) x_i + .. + a_(i,d) x_i^d`,
   the verifier's `rho` drawn from the **nonzero** elements, sumcheck on `f + rho g`. The code's
   mask (constants in every `g_i`, `n(d+1)` coefficients) and the Blueprint's (`1 + nd`) are both
   variants of it; the excluded blend value 0 is the paper's own `rho in F*`.
7. **Pad guard (audit C-5). Built.** The paper's pad is `kappa = gamma 2^theta`: repetitions times
   the points of the oracle one repetition opens (Construction 4.1, Setup). The pin's
   `pad_len = n_test_queries` is that count only while a leaf of a zero-knowledge round holds one
   symbol of `Enc(M_r)`, that is `log_batch_size == 1`. Now `pad_len = zk_pad_len(q,
   log_batch_size) = q 2^(log_batch_size - 1)` and both channels refuse a round whose pad is
   shorter (`RoundLayout::check_zk_pad`). Tests: `the_pad_is_queries_times_symbols_opened_per_query`,
   `a_pad_sized_for_one_symbol_is_refused_when_a_leaf_holds_two`,
   `a_pad_sized_for_fewer_queries_is_refused` (layout);
   `a_pad_shorter_than_the_opened_symbols_stops_the_prover` (a prover whose layout has one pad
   coordinate too few releases nothing).

### 8.1 The mixed form T (`cat1t`) against this review (task Z-3)

Form T as built (VENDOR.md change 27, `docs/parameters.md` section 8.2) keeps every oracle's
alphabet in the 256-bit field `K`; only the packing changes (two words a cell, upper half zero).
Consequences for sections 1 to 6, each by reading the diff, not by a new proof:

- Every mask is sampled in `K`: fold masks, one-time-pad keys, dummy wires and operands, the
  mask table, pads, salts. Rule Z of `binius-extension-challenges.md` section 6.2 holds because
  no value is sampled in the subfield at all; the failure of its section 6.1 (a base-field mask
  under an extension challenge) cannot occur. The construction is ePrint 2025/1015's as it
  stands there (mask and challenge in one field `L`).
- Tasks Z-1 and Z-2 (a `K` mask beside an `L` symbol; keys in two `L` slots) are not needed and
  not built. They belong to a 16-byte first-oracle symbol, which form T as built does not have.
- M1 to M12, C1 to C17, F-1 to F-5: as for the all-256-bit build. The opened symbol of
  `Enc(M_0)` is not confined to the subfield (the keys and the pad are `K`-valued), so nothing
  about the trace is learned from its `Y`-coordinate beyond what the pad already hides: the pad
  argument (item 1) is over `K`.
- Tests run in the `cat1t` build: section 8.3 of `docs/parameters.md`.

