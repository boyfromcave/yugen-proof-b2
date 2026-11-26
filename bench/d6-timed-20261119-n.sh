#!/bin/sh
# Fourteenth agent: TIMED evaluations of the node wiring shapes as a reader reads them (one
# group, one residue, main), level 1 and level 0, chain of target/q5; plain heavy slot (load
# under 8), four threads. Results: bench/results/d6-timed-20261119-n.txt
cd "$(dirname "$0")/.." || exit 1
P=$PWD; R=bench/results/d6-timed-20261119-n.txt
one() {
  out=$(${HEAVY_SLOT:-heavy-slot.sh} run b2-n-d6 -- /usr/bin/time -l env RAYON_NUM_THREADS=4 RECBENCH_GROUPED=1 RECBENCH_DIRECT=1 $P/target/release/examples/recbench "$@" 2>&1); rc=$?
  { echo "=== $(date -u +%FT%TZ) TIMED (rc $rc) recbench $* ; $(uptime | sed 's/.*load/load/')"; echo "$out" | grep -a -E 'QSHAPE|QEVAL|QBATCH|heavy slot|peak memory|refus|busy|panicked'; } >> $R
}
one qslot 1 $P/target/q5 3 1 1
one qleaf $P/target/q5 3
