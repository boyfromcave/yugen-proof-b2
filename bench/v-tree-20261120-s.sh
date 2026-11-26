#!/bin/sh
# The virtual tree on the one shape with the 21-word head and the one folded wiring place (parameters section 24): plan, the
# nodes of a published merge of K copies of a sub-bundle of N leaves, the root verified (D-6).
# Run from the worktree. Each step a process, under nice 19, three threads, peak memory by
# /usr/bin/time -l, through the shared heavy slot (${HEAVY_SLOT:-heavy-slot.sh}, 12 GB). Only at a 1-minute load under 5 (the lead architect's rule); a prove is
# about 10 to 12.4 GiB at rate 1/4 (section 21.2), so one step at a time.
# Usage: DIR=target/v4 RATE=2 N=2 K=2 sh bench/v-tree-20261120-s.sh
set -e
: "${DIR:=target/v4}" "${RATE:=2}" "${N:=2}" "${K:=2}" "${RECBENCH_PAD_LOG:=23,22,24}"
export RECBENCH_PAD_LOG RAYON_NUM_THREADS=3 RECBENCH_GROUPED=1 RECBENCH_DIRECT=1 RECBENCH_KEYS=slot
X=${X:-target/release/examples/recbench}
LOG=${LOG:-target/logs/v-tree.log}
mkdir -p "$(dirname "$LOG")"
run() { echo "== $* ; $(uptime | sed 's/.*load/load/')" | tee -a "$LOG"; ${HEAVY_SLOT:-heavy-slot.sh} run "v-$2-$6" -- /usr/bin/time -l nice -n 19 "$X" "$@" 2>&1 | tee -a "$LOG" | grep -E "^(VPLAN|VWITNESS|VBATCH|OUTER|WROTE|VFINAL|FOOTPRINT)| maximum resident"; }
[ -f "$DIR/vpad.bin" ] || run vplan "$DIR" "$RATE"
steps="i0L"; [ "$N" -gt 2 ] && steps="$steps i0R"; steps="$steps t0 iL"; [ "$K" -gt 2 ] && steps="$steps iR"; steps="$steps t"
for s in $steps; do [ -f "$DIR/v-$s.proof" ] || run vstep "$DIR" "$RATE" "$N" "$K" "$s"; done
RES=${RES:-bench/results/v-tree-vfinal-$(date -u +%Y%m%dT%H%MZ).txt}
run vfinal "$DIR" "$RATE" "$N" "$K"
{ echo "# vfinal of $DIR (N=$N K=$K RATE=$RATE PAD=$RECBENCH_PAD_LOG, 3 threads, nice 19), head $(git rev-parse --short HEAD), log $LOG sha256 $(shasum -a 256 "$LOG" | cut -d' ' -f1)"; grep -E "^== vfinal|^VFINAL" "$LOG" | tail -4; } > "$RES"
