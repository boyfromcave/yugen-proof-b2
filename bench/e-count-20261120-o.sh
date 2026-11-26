#!/bin/sh
# Fifteenth agent: counts of the leaf slots at the candidate rows (task E; parameters section
# 16.6): the candidate leaf slot at rate 1/8 (111 queries) as a single circuit and with groups,
# the candidate leaf slot at rate 1/16 (82 queries) with groups and as a single circuit, the
# certified leaf slot as a single circuit. Counted, not replayed; UNTIMED heavy slot.
# Results: bench/results/ecount-20261120-o.txt
cd "$(dirname "$0")/.." || exit 1
X=${X:-target/release/examples/recbench-c1}; OUT=bench/results/ecount-20261120-o.txt; D=target/q6
run() { label=$1; shift; tries=0
  while :; do
    out=$(HEAVY_UNTIMED=1 ${HEAVY_SLOT:-heavy-slot.sh} run "$label" -- /usr/bin/time -l env RAYON_NUM_THREADS=3 "$@" 2>&1); rc=$?
    if [ $rc -eq 75 ] || [ $rc -eq 76 ]; then tries=$((tries + 1)); [ $tries -gt 90 ] && { echo "=== NOT RUN: $*" >> $OUT; return 2; }; sleep 20; continue; fi
    { echo "=== $(date -u +%FT%TZ) UNTIMED (rc $rc): $*"; echo "$out" | grep -a -E '^Q|STAT|peak memory|KILLED|panicked' | cut -c1-600; } >> $OUT
    return $rc
  done
}
for step in "$@"; do
  case "$step" in
    j8-groups) for u in 2 4 5; do run b2-o-e RECBENCH_QUERIES=111,5 RECBENCH_UNIT=$u $X qleaf $D 3; done ;;
    j8-single) run b2-o-e RECBENCH_SINGLE=1 RECBENCH_QUERIES=111,5 $X qleaf $D 3 ;;
    j16-groups) for u in 2 4; do run b2-o-e RECBENCH_QUERIES=82,5 RECBENCH_UNIT=$u $X qleaf $D 4; done ;;
    j16-single) run b2-o-e RECBENCH_SINGLE=1 RECBENCH_QUERIES=82,5 $X qleaf $D 4 ;;
    j8-single-caps) for c in 6 7 8; do run b2-o-e RECBENCH_SINGLE=1 RECBENCH_QUERIES=111,$c $X qleaf $D 3; done ;;
    c8-single) run b2-o-e RECBENCH_SINGLE=1 $X qleaf $D 3 ;;
  esac
done
echo "DONE $* $(date -u +%FT%TZ)" >> $OUT
