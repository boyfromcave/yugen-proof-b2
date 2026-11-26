#!/bin/sh
# Fourteenth agent: the chain on slots with query groups at cap layer 5 (parameters section 15),
# category 1 build, directory target/q5. Every step UNTIMED (three threads; light steps under the
# 5.8 GB guard, node proving through the untimed heavy slot): counts, sizes, pass or fail only.
# Usage: bench/q5-chain-20261119-n.sh <step ..>     steps: proofs qleaf node0 verify0 qslot1
# Log: target/logs/q5-chain.log
cd "$(dirname "$0")/.." || exit 1
D=target/q5; X=target/release/examples/recbench; L=target/logs/q5-chain.log
F='^Q|BR-|STAT|KEYS|BATCH|OUTER|VERIFY|BUILD|FOOTPRINT|SLOT|NODE|LEAF|REFUSED|peak memory|heavy slot|KILLED|refused|panicked|rror|guard'
light() { { echo "=== $(date -u +%FT%TZ) light: $* ; $(uptime | sed 's/.*load/load/')"; RAYON_NUM_THREADS=3 RECBENCH_GROUPED=1 RECBENCH_DIRECT=1 bench/guard.sh 5800 nice -n 10 /usr/bin/time -l "$@" 2>&1 | grep -a -E "$F" | cut -c1-600; } >> $L; }
heavy() { label=$1; shift; tries=0
  while :; do
    out=$(HEAVY_UNTIMED=1 ${HEAVY_SLOT:-heavy-slot.sh} run "$label" -- /usr/bin/time -l env RAYON_NUM_THREADS=3 RECBENCH_GROUPED=1 RECBENCH_DIRECT=1 RECBENCH_KEYS=slot "$@" 2>&1); rc=$?
    if [ $rc -eq 75 ] || [ $rc -eq 76 ]; then tries=$((tries + 1)); [ $tries -gt 90 ] && { echo "=== NOT RUN (slot refused 90 times): $*" >> $L; return 2; }; sleep 20; continue; fi
    { echo "=== $(date -u +%FT%TZ) UNTIMED heavy (rc $rc, after $tries refusals): $* ; $(uptime | sed 's/.*load/load/')"; echo "$out" | grep -a -E "$F" | cut -c1-600; } >> $L
    return $rc
  done
}
for step in "$@"; do
  case "$step" in
    proofs) light $X proofs 2 3 $D ;;
    qleaf) light $X qleaf $D 3 2 ;;
    node0) heavy b2-n-q5-node0 $X node0 1 $D 3 2 ;;
    verify0) heavy b2-n-q5-verify0 $X node0 1 $D 3 2 verifyonly ;;
    qslot1) heavy b2-n-q5-qslot1 $X qslot 1 $D 3 1 1 ;;
    *) echo "unknown step $step" >> $L ;;
  esac
done
echo "DONE $* $(date -u +%FT%TZ)" >> $L
