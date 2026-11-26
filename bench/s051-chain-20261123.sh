#!/bin/sh
# Specification 0.5.1 (parameters 32): the four node kinds proven and verified with real proofs,
# every proof claimed by its own script (RECBENCH_RECS): vplan, i0L, t0, iL, t, then the root (the
# top of a merge of K sub-bundles of N leaves) verified natively (vfinal), then the BC-6
# negatives on the real Internal proofs (RECBENCH_FORGE: witness only, nothing proven).
# One step at a time in the heavy slot, three threads, nice 19. UNTIMED by default (admitted up to
# load 30; timings void): TIMED=1 asks for timed admission (load under 8).
# Build first: cargo build -j 3 --release --features cat1t,blake3 --example recbench
# Inputs: DIR holds leaf-*.bin, slot-*.wit and slot.* of two leaves (from an earlier chain's
# directory; the leaf circuit is unchanged by 0.5.1).
# Usage: DIR=target/v51 sh bench/s051-chain-20261123.sh
set -e
: "${DIR:=target/v51}" "${RATE:=2}" "${N:=2}" "${K:=2}" "${RECBENCH_PAD_LOG:=23,22,24}"
export RECBENCH_PAD_LOG RAYON_NUM_THREADS=3 RECBENCH_GROUPED=1 RECBENCH_DIRECT=1 RECBENCH_KEYS=slot RECBENCH_RECS=1
[ "${TIMED:-0}" = 1 ] || export HEAVY_UNTIMED=1
X=${X:-target/release/examples/recbench}
LOG=${LOG:-target/logs/s051-chain.log}
mkdir -p "$(dirname "$LOG")"
run() {
  i=0
  while :; do
    i=$((i + 1))
    echo "== $* ; $(uptime | sed 's/.*load/load/')" >> "$LOG"
    set +e
    ${HEAVY_SLOT:-heavy-slot.sh} run "s051-$1-${6:-plan}" -- /usr/bin/time -l nice -n 19 "$X" "$@" >> "$LOG" 2>&1
    rc=$?
    set -e
    if [ $rc -ne 75 ] && [ $rc -ne 76 ]; then [ $rc -eq 0 ] || { echo "step $* failed rc $rc" >> "$LOG"; exit $rc; }; return 0; fi
    [ $i -ge 40 ] && { echo "not started: $*" >> "$LOG"; exit 75; }
    sleep 60
  done
}
[ -f "$DIR/vpad.bin" ] || run vplan "$DIR" "$RATE"
for s in i0L t0 iL t; do [ -f "$DIR/v-$s.proof" ] || run vstep "$DIR" "$RATE" "$N" "$K" "$s"; done
RECBENCH_ROOT_LEVEL=1 run vfinal "$DIR" "$RATE" "$N" "$K"
for s in t0 t; do RECBENCH_FORGE=1 run vstep "$DIR" "$RATE" "$N" "$K" "$s"; done
for s in i0L t0 iL t; do echo "SIZE $s $(wc -c < "$DIR/v-$s.proof")" >> "$LOG"; done
echo "DONE $(date -u +%FT%TZ) head $(git rev-parse --short HEAD)" >> "$LOG"
