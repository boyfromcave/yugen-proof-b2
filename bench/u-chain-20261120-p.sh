#!/bin/sh
# Sixteenth agent: the chain on the one merge shape (parameters section 17), category 1 build,
# 192 queries at rate 1/8, leaf slot in groups of two, merge slot in groups of five. Every step
# UNTIMED through the untimed heavy slot (three threads): counts, sizes, pass or fail only. The
# timed steps are bench/u-timed-20261120-p.sh.
# Usage: bench/u-chain-20261120-p.sh <step ..>
#   steps: leaf (leaf proofs and the leaf slot) plan node0 final0 wit1 node1 final1 wit2 node2 final2 wit3 node3 final3
#          cross3 (test PB-T5: the level-3 roots of DIR and of OTHER, default target/u1, refuse each other's verifier)
# DIR (default target/u1), RATE (default 3), K0 and A (capacities, default 1 and 1), X (the binary;
# default target/release/examples/recbench-c1, a copy). Log: target/logs/u-chain.log
cd "$(dirname "$0")/.." || exit 1
D=${DIR:-target/u1}; R=${RATE:-3}; X=${X:-target/release/examples/recbench-c1}; L=${LOG:-target/logs/u-chain.log}
mkdir -p $D target/logs
F='^Q|^U|BR-|STAT|KEYS|BATCH|OUTER|VERIFY|BUILD|FOOTPRINT|SLOT|NODE|LEAF|REFUSED|FINAL|WROTE|PROOFS|peak memory|heavy slot|KILLED|refused|panicked|rror|guard'
light() { { echo "=== $(date -u +%FT%TZ) light: $* ; $(uptime | sed 's/.*load/load/')"; RAYON_NUM_THREADS=3 RECBENCH_GROUPED=1 RECBENCH_DIRECT=1 bench/guard.sh 5800 nice -n 10 /usr/bin/time -l "$@" 2>&1 | grep -a -E "$F" | cut -c1-900; } >> $L; }
heavy() { label=$1; shift; tries=0
  while :; do
    out=$(HEAVY_UNTIMED=1 ${HEAVY_SLOT:-heavy-slot.sh} run "$label" -- /usr/bin/time -l env RAYON_NUM_THREADS=3 RECBENCH_GROUPED=1 RECBENCH_DIRECT=1 RECBENCH_KEYS=slot "$@" 2>&1); rc=$?
    if [ $rc -eq 75 ] || [ $rc -eq 76 ]; then tries=$((tries + 1)); [ $tries -gt 90 ] && { echo "=== NOT RUN (slot refused 90 times): $*" >> $L; return 2; }; sleep 20; continue; fi
    { echo "=== $(date -u +%FT%TZ) UNTIMED heavy (rc $rc, after $tries refusals): $* ; $(uptime | sed 's/.*load/load/')"; echo "$out" | grep -a -E "$F" | cut -c1-900; } >> $L
    return $rc
  done
}
for step in "$@"; do
  case "$step" in
    leaf) light $X proofs 2 3 $D && light $X qleaf $D 3 2 ;;
    plan) heavy b2-p-uplan $X uplan $D $R ${K0:-1} ${A:-1} ;;
    node0) heavy b2-p-unode0 $X unode0 $D $R ;;
    wit[1-9]) heavy b2-p-u$step $X uwit $D $R ${step#wit} ;;
    node[1-9]) heavy b2-p-u$step $X unode $D $R ${step#node} ;;
    final[0-9]) heavy b2-p-u$step $X ufinal $D $R ${step#final} ;;
    cross[1-9]) heavy b2-p-u$step $X ucross $D ${OTHER:-target/u1} $R ${step#cross} ;;
    *) echo "unknown step $step" >> $L ;;
  esac || { echo "STOPPED at $step $(date -u +%FT%TZ)" >> $L; exit 1; }
done
echo "DONE $* $(date -u +%FT%TZ)" >> $L
