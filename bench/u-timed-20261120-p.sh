#!/bin/sh
# Sixteenth agent: the TIMED steps on the one merge shape with parallel-round batching (parameters
# section 17): final verification of a root (decision D-6) and the proving steps the N = 1,500
# model reads. Each step through the plain heavy slot (it refuses above a 1-minute load of 8),
# four threads, one process at a time; a refused step is retried every 30 s, TRIES times
# (default 40), then recorded as NOT RUN.
# Usage: bench/u-timed-20261120-p.sh <step ..>   steps: final0 final3 node0 node1 node2 node3 wit1 wit2 leaf qleaf
# DIR (default target/u2), RATE (default 3), X (default target/release/examples/recbench-c1).
# Results: bench/results/u-timed-20261120-p.txt
cd "$(dirname "$0")/.." || exit 1
D=${DIR:-target/u2}; R=${RATE:-3}; X=${X:-target/release/examples/recbench-c1}; O=${RESULTS:-bench/results/u-timed-20261120-p.txt}
F='^Q|^U|KEYS|BATCH|OUTER|BUILD|FOOTPRINT|FINAL|PROOFS|LEAF|peak memory|heavy slot|KILLED|panicked|rror'
timed() { label=$1; shift; tries=0
  while :; do
    out=$(${HEAVY_SLOT:-heavy-slot.sh} run "$label" -- /usr/bin/time -l env RAYON_NUM_THREADS=4 RECBENCH_GROUPED=1 RECBENCH_DIRECT=1 RECBENCH_KEYS=slot "$@" 2>&1); rc=$?
    if [ $rc -eq 75 ] || [ $rc -eq 76 ]; then tries=$((tries + 1)); [ $tries -gt ${TRIES:-40} ] && { echo "=== $(date -u +%FT%TZ) NOT RUN (the slot refused $tries times; $(uptime | sed 's/.*load/load/')): $*" >> $O; return 2; }; sleep 30; continue; fi
    { echo "=== $(date -u +%FT%TZ) TIMED (rc $rc, after $tries refusals): $* ; after the run $(uptime | sed 's/.*load/load/')"; echo "$out" | grep -a -E "$F" | cut -c1-900; } >> $O
    return $rc
  done
}
for step in "$@"; do
  case "$step" in
    final[0-9]) timed b2-p-t-$step $X ufinal $D $R ${step#final} ;;
    node0) timed b2-p-t-node0 $X unode0 $D $R ;;
    node[1-9]) timed b2-p-t-$step $X unode $D $R ${step#node} ;;
    wit[1-9]) timed b2-p-t-$step $X uwit $D $R ${step#wit} ;;
    leaf) timed b2-p-t-leaf $X leaf 3 ;;
    qleaf) timed b2-p-t-qleaf $X qleaf $D 3 2 ;;
    *) echo "unknown step $step" >> $O ;;
  esac
done
echo "DONE $* $(date -u +%FT%TZ)" >> $O
