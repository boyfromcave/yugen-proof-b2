#!/bin/sh
# Parameters 30 (C-18): top and top-0 with and without the payout record (bundle mining), one
# vstep each from the depth-5 chain's lower proofs (target/v7), then, if the 1-minute load is
# under 5, the timed depth-5 chain and D-6 in a fresh DIR. Rules as v-tree-20261120-t.sh.
set -e
export RECBENCH_PAD_LOG=23,22,24 RAYON_NUM_THREADS=3 RECBENCH_GROUPED=1 RECBENCH_DIRECT=1 RECBENCH_KEYS=slot
XN=$HOME/.cache/cargo-target-s045-c1/release/examples/recbench
XB=$HOME/.cache/cargo-target-s045-bm/release/examples/recbench
LOG=${LOG:-target/logs/bm-30.log}
mkdir -p target/logs
run() {
  lbl=$1; shift; i=0
  while :; do
    i=$((i + 1))
    echo "== $lbl $* ; $(uptime | sed 's/.*load/load/')" >> "$LOG"
    set +e
    ${HEAVY_SLOT:-heavy-slot.sh} run "bm-$lbl" -- /usr/bin/time -l nice -n 19 "$@" >> "$LOG" 2>&1
    rc=$?; set -e
    if [ $rc -ne 75 ] && [ $rc -ne 76 ]; then [ $rc -eq 0 ] || { echo "step $lbl failed rc $rc" >> "$LOG"; exit $rc; }; return 0; fi
    [ $i -ge 40 ] && { echo "not started: $lbl" >> "$LOG"; exit 75; }
    sleep 60
  done
}
for v in nf bm; do
  D=target/v30$v; rm -rf "$D"; mkdir -p "$D"; cp target/v7/* "$D"/; rm -f "$D"/v-t0.* "$D"/v-t.*
done
run t0-nf "$XN" vstep target/v30nf 2 2 2 t0
run t0-bm "$XB" vstep target/v30bm 2 2 2 t0
run t-nf "$XN" vstep target/v30nf 2 2 2 t
RECBENCH_HOST_REC=1 run t-bm "$XB" vstep target/v30bm 2 2 2 t
for p in t0 t; do for v in nf bm; do echo "SIZE $p $v $(wc -c < target/v30$v/v-$p.proof)" >> "$LOG"; done; done
load=$(sysctl -n vm.loadavg | awk '{print $2}')
if awk "BEGIN{exit !($load<5)}"; then
  D=target/v30c; rm -rf "$D"; mkdir -p "$D"; cp target/v7/leaf-* target/v7/slot* "$D"/
  echo "== chain at load $load" >> "$LOG"
  DIR=$D LEVELS=5 X=$XN LOG=target/logs/v-tree-30.log RES=bench/results/v-tree-levels-vfinal-30.txt sh bench/v-tree-20261120-t.sh
else
  echo "== chain NOT RUN: load $load" >> "$LOG"
fi
echo "DONE $(date -u +%FT%TZ)" >> "$LOG"
