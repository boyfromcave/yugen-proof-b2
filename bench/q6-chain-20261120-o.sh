#!/bin/sh
# Fifteenth agent: the chain on slots with query groups at the revision 9 rows (192 queries at
# rate 1/8, cap layer 5), levels 0 to 3, category 1 build (parameters section 16). Every step
# UNTIMED (three threads; light steps under the 5.8 GB guard, heavy steps through the untimed
# heavy slot): counts, sizes, pass or fail only. The timed step is bench/d6-final-20261120-o.sh.
# Usage: bench/q6-chain-20261120-o.sh <step ..>
#   steps: node0k2 node0k3 (capacity 2 and 3 at level 0, for the footprint) proofs qleaf node0 verify0 qslot1 lnode1 lverify1 qslot2 lnode2 qslot3 lnode3 lverify3
# DIR (default target/q6), RATE (the node proofs' log_inv_rate, default 3), LEAF_RATE (default 3), UNIT (queries a group of a node slot; default the build's),
# X (the binary; default target/release/examples/recbench-c1: a copy, so that a cargo test run
# with other features does not replace it). Log: target/logs/q6-chain.log
cd "$(dirname "$0")/.." || exit 1
D=${DIR:-target/q6}; R=${RATE:-3}; X=${X:-target/release/examples/recbench-c1}; L=${LOG:-target/logs/q6-chain.log}
[ -n "$UNIT" ] && export RECBENCH_UNIT=$UNIT
mkdir -p $D target/logs
F='^Q|BR-|STAT|KEYS|BATCH|OUTER|VERIFY|BUILD|FOOTPRINT|SLOT|NODE|LEAF|REFUSED|FINAL|WROTE|peak memory|heavy slot|KILLED|refused|panicked|rror|guard'
light() { { echo "=== $(date -u +%FT%TZ) light: $* ; $(uptime | sed 's/.*load/load/')"; RAYON_NUM_THREADS=3 RECBENCH_GROUPED=1 RECBENCH_DIRECT=1 bench/guard.sh 5800 nice -n 10 /usr/bin/time -l "$@" 2>&1 | grep -a -E "$F" | cut -c1-700; } >> $L; }
heavy() { label=$1; shift; tries=0
  while :; do
    out=$(HEAVY_UNTIMED=1 ${HEAVY_SLOT:-heavy-slot.sh} run "$label" -- /usr/bin/time -l env RAYON_NUM_THREADS=3 RECBENCH_GROUPED=1 RECBENCH_DIRECT=1 RECBENCH_KEYS=slot "$@" 2>&1); rc=$?
    if [ $rc -eq 75 ] || [ $rc -eq 76 ]; then tries=$((tries + 1)); [ $tries -gt 90 ] && { echo "=== NOT RUN (slot refused 90 times): $*" >> $L; return 2; }; sleep 20; continue; fi
    { echo "=== $(date -u +%FT%TZ) UNTIMED heavy (rc $rc, after $tries refusals): $* ; $(uptime | sed 's/.*load/load/')"; echo "$out" | grep -a -E "$F" | cut -c1-700; } >> $L
    return $rc
  done
}
for step in "$@"; do
  case "$step" in
    proofs) light $X proofs 2 ${LEAF_RATE:-3} $D ;;
    qleaf) light $X qleaf $D ${LEAF_RATE:-3} 2 ;;
    node0) heavy b2-o-node0 $X node0 1 $D $R 2 ;;
    verify0) heavy b2-o-verify0 $X node0 1 $D $R 2 verifyonly ;;
    qslot1) heavy b2-o-qslot1 env RECBENCH_QWRITE_ONLY=1 $X qslot 1 $D $R 1 1 ;;
    lnode1) heavy b2-o-lnode1 $X lnode 1 $D $R 1 1 ;;
    lverify1) heavy b2-o-lverify1 $X lverify 1 $D $R 1 1 ;;
    qslot2) heavy b2-o-qslot2 env RECBENCH_QWRITE_ONLY=1 $X qslot 2 $D $R 1 1 1 ;;
    lnode2) heavy b2-o-lnode2 $X lnode 2 $D $R 1 1 1 ;;
    qslot3) heavy b2-o-qslot3 env RECBENCH_QWRITE_ONLY=1 $X qslot 3 $D $R 1 1 1 1 ;;
    lnode3) heavy b2-o-lnode3 $X lnode 3 $D $R 1 1 1 1 ;;
    lverify3) heavy b2-o-lverify3 $X lverify 3 $D $R 1 1 1 1 ;;
    node0k2) heavy b2-o-node0k2 $X node0 2 $D $R 2 ;;
    node0k3) heavy b2-o-node0k3 $X node0 3 $D $R 2 ;;
    *) echo "unknown step $step" >> $L ;;
  esac || { echo "STOPPED at $step $(date -u +%FT%TZ)" >> $L; exit 1; }
done
echo "DONE $* $(date -u +%FT%TZ)" >> $L
