#!/bin/sh
# Thirteenth agent: query groups (parameters section 14), category 1 (cat1t,blake3). A plain run
# is a TIMED run (heavy slot, load under 8, 4 threads); UNTIMED=1 runs through the untimed slot on
# 3 threads and its record says so (counts, sizes and pass or fail only: no timing of such a
# record is a result).
# Usage: [UNTIMED=1] bench/qg-20261119-m.sh <step ..>     results: bench/results/qg-20261119-m.txt
# Build first: cargo build -j 3 --release --features cat1t,blake3 --example recbench
cd "$(dirname "$0")/.." || exit 1
R=bench/results/qg-20261119-m.txt; D=${DIR:-target/c1}
X=target/release/examples
F='^Q|BR-|STAT|KEYS|BATCH|OUTER|VERIFY|BUILD|FOOTPRINT|peak memory|maximum resident|heavy slot|KILLED|refused|panicked|rror|real |UNTIMED|D6|MERGE'
run() { # run <label> [VAR=value ..] -- <command ..>
  label=$1; shift; threads=4; kind=TIMED; [ "${UNTIMED:-0}" = 1 ] && { threads=3; kind=UNTIMED; }
  envs="RAYON_NUM_THREADS=$threads"
  while [ "$1" != "--" ]; do envs="$envs $1"; shift; done; shift
  tries=0
  while :; do
    out=$(HEAVY_UNTIMED=${UNTIMED:-0} ${HEAVY_SLOT:-heavy-slot.sh} run "$label" -- /usr/bin/time -l env $envs "$@" 2>&1); rc=$?
    if [ $rc -eq 75 ] || [ $rc -eq 76 ]; then
      tries=$((tries + 1))
      if [ $tries -gt ${TRIES:-20} ]; then echo "=== $(date -u +%FT%TZ) NOT RUN (refused $tries times; last: $(echo "$out" | tail -1)): $label" >> $R; return 2; fi
      sleep 30; continue
    fi
    { echo "=== $(date -u +%FT%TZ) $kind $label (rc $rc, after $tries refusals):$envs $* ; $(uptime | sed 's/.*load/load/')"; echo "$out" | grep -a -E "$F"; } >> $R
    return $rc
  done
}
for step in "$@"; do
  case "$step" in
    # The level-L slot recorded with query groups over the plain chain of target/c1 (K = 1
    # everywhere): counts, the replay, the node shape's evaluation and batching.
    q1) run qslot1 RECBENCH_DIRECT=1 RECBENCH_QCHECK=1 -- $X/recbench qslot 1 $D 3 1 1 ;;
    q2) run qslot2 RECBENCH_DIRECT=1 -- $X/recbench qslot 2 $D 3 1 1 1 ;;
    q3) run qslot3 RECBENCH_DIRECT=1 -- $X/recbench qslot 3 $D 3 1 1 1 1 ;;
    q1x4) run qslot1-a4 RECBENCH_DIRECT=1 -- $X/recbench qslot 1 $D 3 1 4 ;;
    q1x8) run qslot1-a8 RECBENCH_DIRECT=1 -- $X/recbench qslot 1 $D 3 1 8 ;;
    q1p) run qslot1-proven RECBENCH_DIRECT=1 RECBENCH_QPROVE=1 -- $X/recbench qslot 1 $D 3 1 1 ;;
    q0) run qleaf RECBENCH_DIRECT=1 -- $X/recbench qleaf $D 3 ${K0:-1} ;;
    d6) run d6 RECBENCH_DIRECT=1 -- $X/recbench d6 $D 3 ;;
    *) echo "unknown step $step" ;;
  esac
done
echo "DONE $* $(date -u +%FT%TZ)" >> $R
