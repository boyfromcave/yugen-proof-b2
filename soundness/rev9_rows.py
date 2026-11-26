"""System B's rows of src/params.rs against the calculator's revision 9 (counting convention
"every t"; yugen-proofs/docs/decision-qrom-counting.md, yugen-proofs/soundness/CHANGELOG.md).

Run (read-only use of the calculator; nothing is written):

    PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=../yugen-proofs/soundness/src \
        ../yugen-proofs/soundness/.venv/bin/python soundness/rev9_rows.py

For every row this repository builds it prints the calculator's row (its own functions:
`category.b_row` for unique decoding at rates 1/2 to 1/16, `dkt26.row` for the candidate rows at
m = 10) and compares the query count, k_q and the need with `CAT1_QUERIES`, `CAT1_KQ`,
`CAT1_ROUND_CENTIBITS`, `JOHNSON_QUERIES_RATE_8/16`, `JOHNSON_KQ`, `JOHNSON_ROUND_CENTIBITS`.
It fails if a row differs. `soundness/cat1_row.py` and `soundness/node_rate4.py` are the record
of the convention before revision 9 (t >= k_q, 152.52 bits) and no longer match the constants.
"""

import math
import re
import sys
from pathlib import Path

from yugen_soundness import category, dkt26

src = Path(__file__).resolve().parents[1].joinpath("src/params.rs").read_text()


def table(name):
    return [int(x.replace("_", "")) for x in re.search(name + r": \[u\d+; \d\] = \[([0-9_, ]+)\]", src).group(1).split(",")]


def scalar(name):
    return int(re.search(name + r": u16 = ([0-9_]+);", src).group(1).replace("_", ""))


queries, kqs, cents = table("CAT1_QUERIES"), table("CAT1_KQ"), table("CAT1_ROUND_CENTIBITS")
j_queries = [scalar("JOHNSON_QUERIES_RATE_8"), scalar("JOHNSON_QUERIES_RATE_16")]
j_kq, j_cents = table("JOHNSON_KQ"), table("JOHNSON_ROUND_CENTIBITS")

profile = next(p for p in vars(category).values() if isinstance(p, dict) and isinstance(p.get(1), category.Profile))[1]  # the category 1 profile as built
ok = True


def line(name, q_calc, kq_calc, need_calc, q, kq, cb):
    global ok
    same = q == q_calc and kq == kq_calc and cb == math.ceil(need_calc * 100 - 1e-9)
    ok &= same
    print(f"{name}: calculator {q_calc} queries, k_q {kq_calc:,}, need {need_calc:.3f}; params.rs {q}, {kq:,}, {cb / 100:.2f}: {'same' if same else 'DIFFERS'}")


for rate in (1, 2, 3, 4):
    per = -math.log2((1 + 2.0**-rate) / 2)
    q, need, kq = category.b_fixed_point(profile, rate, per)
    line(f"unique decoding, rate 1/{2**rate}", q, kq, need, queries[rate], kqs[rate], cents[rate])
    print(f"    query round {q * per:.3f} bits, margin {q * per - need:+.3f}; one query fewer against its own need: {(q - 1) * per - category.b_need_at(profile, q - 1, rate)[0]:+.3f}")
for index, rate in enumerate((3, 4)):
    r = dkt26.row(f"Johnson m = 10, rate 1/{2**rate}", "dkt", rate, 10)
    line(f"candidate (DKT26 preprint), m = 10, rate 1/{2**rate}", r.queries, r.extra_kq, r.need, j_queries[index], j_kq[index], j_cents[index])
    print(f"    query round {r.query_bits:.3f} bits; list size {r.list_size} (DKT26 (38); params.rs carries the conservative (m + 1/2) / sqrt(rho))")
print("SAME AS THE CALCULATOR'S REVISION 9" if ok else "DIFFERS")
sys.exit(0 if ok else 1)
