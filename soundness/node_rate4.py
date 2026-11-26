"""System B node proofs at rate 1/4, category 1: the unique-decoding query count from the

RECORD (2026-11-20): this script states the convention before the calculator's revision 9
(t >= k_q, one need of 152.52 bits) and the counts 368, 225/226, 184, 168. The rows of
src/params.rs are revision 9's since (385, 235, 192, 174; soundness/rev9_rows.py), so this
script no longer agrees with the constants and is kept as the record of the earlier rows.
calculator's own functions (yugen-proofs/soundness, revision 7, read-only).

Run:  ../yugen-proofs/soundness/.venv/bin/python soundness/node_rate4.py

The calculator prints system B node rows at rates 1/8 (184 queries) and 1/16 (168) only
(`yugen-soundness --rev7 --category 1`). This script computes the rate-1/4 row with the same
target (`tree_target(CAT1, proofs=20,000)`, 600 challenges a proof on average, section 2a.2 of
docs/parameters.md), the calculator's `queries_for` and its Binius64 round model, for node
traces of 2^23 to 2^27 elements (one to sixteen blocks). To be added to the calculator by its
maintainers; until then this count is "computed with the calculator's functions", not a printed row.
"""

import math

from yugen_soundness import binius64 as b64
from yugen_soundness.compose import FsParams
from yugen_soundness.shipping import tree_target
from yugen_soundness.targets import CAT1

fs = FsParams(digest_bits=256)
target = tree_target(CAT1, other_rounds=0, proofs=20_000)
need = target.need_bits(600, fs)
for rate in (2, 3):
    q = b64.queries_for(need, rate)
    per_query = -math.log2((1 + 2.0**-rate) / 2)
    print(f"rate 1/{2**rate}: need {need:.3f} bits; {per_query:.6f} bits a query; queries {q}; query round {q * per_query:.3f} bits; margin {q * per_query - need:+.3f}; one query fewer: {(q - 1) * per_query - need:+.3f}")
    for log_elems in (23, 24, 25, 26, 27):
        p = b64.B64Proof(f"node 2^{log_elems}", False, [log_elems], rate, 256, q)
        rs = b64.rounds(p)
        worst = min((r for r in rs if r.name != "query"), key=lambda r: r.effective_bits)
        print(f"  node of 2^{log_elems} elements: {len(rs)} rounds listed; weakest algebraic round {worst.name} {worst.effective_bits:.1f} bits (meets: {worst.effective_bits >= need})")
