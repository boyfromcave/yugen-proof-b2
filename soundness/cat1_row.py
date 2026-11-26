"""Certification of the category 1 row of src/params.rs with the calculator of yugen-proofs.

RECORD (2026-11-20): this script states the convention before the calculator's revision 9
(t >= k_q, one need of 152.52 bits) and the counts 368, 225/226, 184, 168. The rows of
src/params.rs are revision 9's since (385, 235, 192, 174; soundness/rev9_rows.py), so this
script no longer agrees with the constants and is kept as the record of the earlier rows.

Run (read-only use of the calculator's environment):

    ../yugen-proofs/soundness/.venv/bin/python soundness/cat1_row.py

The calculator's own Binius64 rows (`yugen-soundness --current`) assume 512 rounds outside the
opening and a tree of 17,477 proofs. This script feeds the calculator's target and its Binius64
round model the figures counted from the code (docs/parameters.md section 2a):

  * the tree bound of specification 0.3.2, 20,000 proofs;
  * a round budget of 600 verifier challenges a proof on average (the union bound is a sum over
    proofs of 1 + k_i; counted: 182 for a leaf, under 700 for any node, the largest tree's sum
    under 20,000 * 601);
  * the 256-bit challenge field.

It prints the bits every round must reach, the smallest query count at each rate, and the field
each algebraic round needs, and fails if src/params.rs disagrees.
"""

import math
import re
import sys
from pathlib import Path

from yugen_soundness import binius64 as b64
from yugen_soundness.compose import FsParams
from yugen_soundness.shipping import tree_target
from yugen_soundness.targets import CAT1

TREE_PROOFS = 20_000
ROUND_BUDGET = 600  # average verifier challenges a proof (k), see the module text
K_LEAF = 182  # 181 sampled field elements + the query round (measured, bench/results/cat1-20261119.txt)
K_NODE_MAX = 700  # bound for any node proof with its in-circuit batching transcript (section 2a)
LEAVES_MAX = 2**14

fs = FsParams(digest_bits=256)
target = tree_target(CAT1, other_rounds=0, proofs=TREE_PROOFS)
need = target.need_bits(ROUND_BUDGET, fs)
print(f"target: {target.name}, {TREE_PROOFS:,} proofs, k <= {ROUND_BUDGET} a proof on average")
print(f"bits every round must reach: {need:.3f} ({target.binding(ROUND_BUDGET, fs)} binds)")

# The union bound as a sum: the largest tree's total of (1 + k_i) against the budget.
total = LEAVES_MAX * (1 + K_LEAF) + (TREE_PROOFS - LEAVES_MAX) * (1 + K_NODE_MAX)
budget = TREE_PROOFS * (1 + ROUND_BUDGET)
print(f"sum over the largest tree of (1 + k_i): {total:,} = 2^{math.log2(total):.2f} <= budget {budget:,} = 2^{math.log2(budget):.2f}: {total <= budget}")
assert total <= budget

src = Path(__file__).resolve().parents[1].joinpath("src/params.rs").read_text()
queries = [int(x) for x in re.search(r"CAT1_QUERIES: \[u16; 5\] = \[([0-9, ]+)\]", src).group(1).split(",")]
centibits = int(re.search(r"CAT1_ROUND_CENTIBITS: u16 = ([0-9_]+);", src).group(1).replace("_", ""))
ok = True
print(f"src/params.rs: round target {centibits / 100:.2f} bits, queries {queries[1:]} at rates 1/2 to 1/16")
if centibits / 100 < need - 0.005:
    ok = False
    print("  FAIL: the row's round target is below the calculator's")
for rate in (1, 2, 3, 4):
    per_query = -math.log2((1 + 2.0**-rate) / 2)
    q = math.ceil((centibits / 100) / per_query)
    q_calc = math.ceil(need / per_query)
    line = f"  rate 1/{2**rate}: {per_query:.6f} bits a query; row {queries[rate]}, smallest for the row's target {q}, for the calculator's need {q_calc}; query round reaches {queries[rate] * per_query:.2f} bits"
    if queries[rate] != q or queries[rate] < q_calc:
        ok = False
        line += "  FAIL"
    print(line)

# Field: every algebraic round of the calculator's round model, for the measured leaf and for the
# largest node shape the tree can hold (2^31 committed 256-bit elements is beyond any node here).
for name, zk, logs, rate in (("leaf (round oracles 2^17 and 2^19 elements, M)", True, [17, 19], 3), ("largest node (2^31 elements, bound)", False, [31], 3)):
    for bits in (128, 256):
        p = b64.B64Proof(name, zk, list(logs), rate, bits, queries[rate])
        rs = b64.rounds(p)
        worst = min((r for r in rs if r.name != "query"), key=lambda r: r.effective_bits)
        meets = worst.effective_bits >= need
        print(f"  {name}, GF(2^{bits}): weakest algebraic round {worst.name} {worst.effective_bits:.1f} bits; field needed {b64.min_field_bits(p, target_k := tree_target(CAT1, other_rounds=ROUND_BUDGET - len(rs), proofs=TREE_PROOFS))} bits; meets: {meets}")
        if bits == 256 and not meets:
            ok = False
        if bits == 128 and meets:
            ok = False

print("CERTIFIED" if ok else "NOT CERTIFIED")
sys.exit(0 if ok else 1)
