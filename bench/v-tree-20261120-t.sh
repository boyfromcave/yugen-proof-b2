#!/bin/sh
# The virtual tree with merge levels past the first (parameters 27): i0L, t0, then for each level
# l = 1..LEVELS the internal and top nodes (iL, t, iL2, t2, ...), then the root (the level-LEVELS
# top) verified (D-6). Same rules as bench/v-tree-20261120-s.sh (nice 19, three threads, the
# heavy slot one step at a time, retried while busy or loaded). BC-3 bounds a child's depth by 2 at
# 16/16/3 (LEVELS <= 3) and by 4 under shape445 (LEVELS <= 5; parameters 28).
# Usage: DIR=target/v6 RATE=2 N=2 K=2 LEVELS=3 sh bench/v-tree-20261120-t.sh
set -e
: "${DIR:=target/v6}" "${RATE:=2}" "${N:=2}" "${K:=2}" "${LEVELS:=3}" "${RECBENCH_PAD_LOG:=23,22,24}"
export RECBENCH_PAD_LOG RAYON_NUM_THREADS=3 RECBENCH_GROUPED=1 RECBENCH_DIRECT=1 RECBENCH_KEYS=slot
X=${X:-$HOME/.cache/cargo-target-s045-c1/release/examples/recbench}
LOG=${LOG:-target/logs/v-tree-levels.log}
mkdir -p "$(dirname "$LOG")"
run() {
  i=0
  while :; do
    i=$((i + 1))
    echo "== $* ; $(uptime | sed 's/.*load/load/')" >> "$LOG"
    set +e
    ${HEAVY_SLOT:-heavy-slot.sh} run "v-$2-$6" -- /usr/bin/time -l nice -n 19 "$X" "$@" >> "$LOG" 2>&1
    rc=$?
    set -e
    if [ $rc -ne 75 ] && [ $rc -ne 76 ]; then [ $rc -eq 0 ] || { echo "step $* failed rc $rc" >> "$LOG"; exit $rc; }; return 0; fi
    [ $i -ge 40 ] && { echo "not started: $*" >> "$LOG"; exit 75; }
    sleep 60
  done
}
[ -f "$DIR/vpad.bin" ] || run vplan "$DIR" "$RATE"
steps="i0L t0"; l=1
while [ $l -le "$LEVELS" ]; do s=""; [ $l -gt 1 ] && s=$l; steps="$steps iL$s t$s"; l=$((l + 1)); done
for s in $steps; do [ -f "$DIR/v-$s.proof" ] || run vstep "$DIR" "$RATE" "$N" "$K" "$s"; done
RES=${RES:-bench/results/v-tree-levels-vfinal-$(date -u +%Y%m%dT%H%MZ).txt}
RECBENCH_ROOT_LEVEL=$LEVELS run vfinal "$DIR" "$RATE" "$N" "$K"
{ echo "# vfinal of $DIR (N=$N K=$K RATE=$RATE LEVELS=$LEVELS PAD=$RECBENCH_PAD_LOG, 3 threads, nice 19), head $(git rev-parse --short HEAD), log $LOG sha256 $(shasum -a 256 "$LOG" | cut -d' ' -f1)"; grep -E "^== vfinal|^VFINAL" "$LOG" | tail -6; } > "$RES"
