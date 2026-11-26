#!/bin/sh
# Eleventh agent: the TIMED measurements of category 1 (cat1t,blake3; form T, BLAKE3, spBCS, 184
# queries at rate 1/8). Every step is a plain `heavy-slot.sh run` (admitted only at a 1-minute
# load under 8); a refused step is retried every 30 s, 40 times, then recorded as NOT RUN.
# Node proofs go through the consuming prover with direct mapping (section 12.2).
# Usage: bench/timed-20261119-k.sh [step ..]     results: bench/results/timed-20261119-k.txt
# Build first: cargo build -j 3 --release --features cat1t,blake3 --example recbench --example leafbench --example csbench
cd "$(dirname "$0")/.." || exit 1
R=bench/results/timed-20261119-k.txt; D=target/c1
X=target/release/examples
F='LEAF|PROVE|VERIFY|SIZE|proof |SETUP|SPAN|CS |BATCH|OUTER|BUILD|FOOTPRINT|peak memory|maximum resident|heavy slot|KILLED|refused|panicked|rror|real '
timed() { # timed <threads> <label> [VAR=value ..] -- <command ..>
  threads=$1; label=$2; shift 2; envs="RAYON_NUM_THREADS=$threads"
  while [ "$1" != "--" ]; do envs="$envs $1"; shift; done; shift
  tries=0
  while :; do
    out=$(${HEAVY_SLOT:-heavy-slot.sh} run "$label" -- /usr/bin/time -l env $envs "$@" 2>&1); rc=$?
    if [ $rc -eq 75 ] || [ $rc -eq 76 ]; then
      tries=$((tries + 1))
      if [ $tries -gt 40 ]; then echo "=== $(date -u +%FT%TZ) NOT RUN (refused 40 times; last: $(echo "$out" | tail -1)): $label" >> $R; return 2; fi
      sleep 30; continue
    fi
    { echo "=== $(date -u +%FT%TZ) TIMED $label (rc $rc, after $tries refusals):$envs $* ; $(uptime | sed 's/.*load/load/')"; echo "$out" | grep -a -E "$F"; } >> $R
    return $rc
  done
}
[ $# -eq 0 ] && set -- leaf slot node0 levels k
for step in "$@"; do
  case "$step" in
    leaf) for t in 1 4 10; do timed $t leaf-t$t -- $X/leafbench prove 3 zkpub 5; done ;;
    slot) for t in 1 4; do timed $t slot-t$t CSBENCH_SPANS=1 CSBENCH_DIRECT=1 -- $X/csbench $D/slot.cs $D/slot-0.wit 3; done ;;
    node0) timed 4 node0-1 RECBENCH_DIRECT=1 RECBENCH_ONCE=1 -- $X/recbench node0 1 $D 3 2 ;;
    levels)
      timed 4 lnode1 RECBENCH_DIRECT=1 RECBENCH_ONCE=1 -- $X/recbench lnode 1 $D 3 1 1
      timed 4 lnode2 RECBENCH_DIRECT=1 RECBENCH_ONCE=1 -- $X/recbench lnode 2 $D 3 1 1 1
      timed 4 lnode3 RECBENCH_DIRECT=1 RECBENCH_ONCE=1 -- $X/recbench lnode 3 $D 3 1 1 1 1 ;;
    k) # capacity above 1: K = 2 and 3 at rate 1/8, K = 4 at rate 1/4 (keys built in the proof)
      timed 4 node0-2 RECBENCH_DIRECT=1 RECBENCH_ONCE=1 -- $X/recbench node0 2 $D 3 2
      timed 4 node0-3 RECBENCH_DIRECT=1 RECBENCH_ONCE=1 -- $X/recbench node0 3 $D 3 2
      timed 4 node0-4-r4 RECBENCH_DIRECT=1 RECBENCH_KEYS=build -- $X/recbench node0 4 target/c1r2 2 2 ;;
  esac
done
echo "ALLDONE $(date -u +%FT%TZ)" >> $R
