#!/bin/sh
# After VENDOR.md change 24 (W-1) and task C-4: the wallet leaf, the leaf-verifier slot, level-0
# nodes of 1 and 2 slots, the level-1 slot and level-1 nodes of 2 slots (merge and lift), and the
# level-1 batching prover with the stamped family against the expanded one.
# Every step waits for load under 8 (bench/run.sh refuses, bench/heavy-retry.sh retries).
# Usage: bench/w1-20261119.sh [first step]     results: bench/results/w1-20261119.txt
cd "$(dirname "$0")/.." || exit 1
R=bench/results/w1-20261119.txt; D=target/w1; mkdir -p $D
B=target/release/examples
from=${1:-1}
step() { [ "$1" -ge "$from" ]; }
light() { # <tries> <command...>: a run under 6 GB, when load allows
  tries=$1; shift; i=0
  while [ $i -lt "$tries" ]; do
    i=$((i + 1))
    load=$(sysctl -n vm.loadavg | awk '{print int($2)}')
    if [ "$load" -lt 8 ]; then
      { echo "=== $(date -u +%FT%TZ) $* (threads ${RAYON_NUM_THREADS:-all}); $(uptime | sed 's/.*load/load/')"
        nice -n 10 bench/guard.sh 5600 /usr/bin/time -l "$@" 2>&1 | grep -a -E "STAT|STAGE|ROW |PROVE|WRAPPER|SETUP|PROOFS|SLOT|CENSUS|guard|peak memory|panicked|rror"; } >> $R
      return 0
    fi
    sleep 60
  done
  echo "=== $(date -u +%FT%TZ) not started (load): $*" >> $R; return 2
}
heavy() { label=$1; shift; bench/heavy-retry.sh 60 "$label" $R /usr/bin/time -l "$@"; }
if step 1; then for t in 1 4 10; do RAYON_NUM_THREADS=$t light 60 $B/leafbench prove 3 zkpub 5 || exit 2; done; fi
if step 2; then light 60 $B/recbench proofs 4 3 $D || exit 2; light 60 $B/recbench census 3 pub; fi
if step 3; then heavy b2-w1-slot $B/recbench slot 3 $D 4 || exit 3; light 60 $B/recbench slotmeta 3 $D || exit 2; fi
if step 4; then heavy b2-w1-node0-1 $B/recbench node0 1 $D 3 4 verify || exit 4; heavy b2-w1-node0-2 $B/recbench node0 2 $D 3 4 verify || exit 4; fi
if step 5; then heavy b2-w1-mslot $B/recbench mslot 1 3 $D || exit 5; fi
if step 6; then
  heavy b2-w1-node1-1 $B/recbench node1 1 1 3 $D 3 || exit 6
  heavy b2-w1-node1-1x $B/recbench node1 1 1 3 $D 3 expanded
  heavy b2-w1-node1-2 $B/recbench node1 2 1 3 $D 3 || exit 6
  heavy b2-w1-node1-2l $B/recbench node1 2 1 3 $D 3 lift
fi
echo "=== $(date -u +%FT%TZ) done" >> $R
