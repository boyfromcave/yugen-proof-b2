#!/bin/sh
# Parameters 28: the chain on the 0.4 leaf (D-2; 44 public words, 345-byte pi) under the 4/4/5 shape
# (build cat1t,blake3,shape445): two 0.4 leaf proofs, the grouped leaf slot, then
# bench/v-tree-20261120-t.sh to LEVELS (5: the depth-5 root, D-6 measured there).
# Usage: DIR=target/v7 LEVELS=5 sh bench/v-tree-20261120-u.sh
set -e
: "${DIR:=target/v7}" "${LEVELS:=5}"
X=${X:-$HOME/.cache/cargo-target-s045-c1/release/examples/recbench}
LOG=${LOG:-target/logs/v-tree-u.log}
export LOG X DIR LEVELS
mkdir -p "$DIR" "$(dirname "$LOG")"
[ -f "$DIR/leaf-3-1.bin" ] || { echo "== proofs ; $(uptime | sed 's/.*load/load/')" >> "$LOG"; RAYON_NUM_THREADS=3 /usr/bin/time -l nice -n 19 "$X" proofs 2 3 "$DIR" >> "$LOG" 2>&1; }
[ -f "$DIR/slot-1.wit" ] || { echo "== qleaf ; $(uptime | sed 's/.*load/load/')" >> "$LOG"; RAYON_NUM_THREADS=3 RECBENCH_GROUPED=1 RECBENCH_DIRECT=1 /usr/bin/time -l nice -n 19 "$X" qleaf "$DIR" 3 2 >> "$LOG" 2>&1; }
sh bench/v-tree-20261120-t.sh
echo "DONE $(date -u +%FT%TZ)" >> "$LOG"
