#!/bin/sh
# b2verify on real 0.5.1 node proofs (docs/b2verify.md). Builds the chain of target/v51b if absent
# (leaf proofs, qleaf, then bench/s051-chain-20261123.sh), then runs every accept/reject case of
# b2verify, each in the heavy slot (UNTIMED), one at a time.
# Build first: cargo build -j 3 --release --features cat1t,blake3 --bin b2verify --example recbench
# Usage: sh bench/b2verify-20261124.sh   Log: target/logs/b2verify.log
cd "$(dirname "$0")/.." || exit 1
D=${DIR:-target/v51b}; X=target/release/examples/recbench; B=target/release/b2verify; L=target/logs/b2verify.log
mkdir -p "$D" target/logs
export HEAVY_UNTIMED=1 RAYON_NUM_THREADS=3
heavy() { label=$1; shift; tries=0
  while :; do
    "${HEAVY_SLOT:-heavy-slot.sh}" run "$label" -- /usr/bin/time -l "$@" >> $L 2>&1; rc=$?
    if [ $rc -eq 75 ] || [ $rc -eq 76 ]; then tries=$((tries + 1)); [ $tries -gt 90 ] && { echo "NOT RUN $label" >> $L; return 2; }; sleep 30; continue; fi
    echo "== $label rc $rc" >> $L; return $rc
  done
}
[ -f "$D/leaf-3-1.bin" ] || heavy b2v-proofs $X proofs 2 3 "$D" || exit 1
[ -f "$D/slot.meta" ] || RECBENCH_GROUPED=1 RECBENCH_DIRECT=1 heavy b2v-qleaf $X qleaf "$D" 3 2 || exit 1
DIR=$D LOG=$L sh bench/s051-chain-20261123.sh || exit 1
# Tampered copies: a proof byte, a public word.
for s in i0L t0 iL t; do
  python3 -c "import sys;b=bytearray(open(sys.argv[1],'rb').read());b[len(b)//2]^=1;open(sys.argv[2],'wb').write(b)" "$D/v-$s.proof" "$D/bad-$s.proof"
  python3 -c "import sys;b=bytearray(open(sys.argv[1],'rb').read());b[0]^=1;open(sys.argv[2],'wb').write(b)" "$D/v-$s.inout" "$D/bad-$s.inout"
done
J=$D/jobs.txt
{ echo "# expect ACCEPT"
  echo "node i0 $D/v-i0L.inout $D/v-i0L.proof"; echo "node t0 $D/v-t0.inout $D/v-t0.proof"
  echo "node i $D/v-iL.inout $D/v-iL.proof"; echo "node t $D/v-t.inout $D/v-t.proof"
  echo "root t $D/v-t.inout $D/v-t.proof"
  echo "# expect REJECT"
  for s in "i0 i0L" "t0 t0" "i iL" "t t"; do set -- $s
    echo "node $1 $D/v-$2.inout $D/bad-$2.proof"; echo "node $1 $D/bad-$2.inout $D/v-$2.proof"; done
  echo "node i $D/v-i0L.inout $D/v-i0L.proof"; echo "node t $D/v-t0.inout $D/v-t0.proof"
  echo "node t0 $D/v-t.inout $D/v-t.proof"; echo "node i0 $D/v-iL.inout $D/v-iL.proof"
  echo "root t $D/bad-t.inout $D/v-t.proof"; echo "root t $D/v-t.inout $D/bad-t.proof"
  echo "root t0 $D/v-t.inout $D/v-t.proof"; echo "root i $D/v-iL.inout $D/v-iL.proof"
  echo "node t $D/v-t.inout $D/v-t.proof 0000000000000000000000000000000000000000000000000000000000000000"
} > $J
heavy b2v-batch $B batch "$D" 2 0 "$J"
# Single node, one kind loaded (footprint of the per-kind form), and mode byte 1 refusing a mode-0 proof.
heavy b2v-node-t $B node "$D" 2 0 t "$D/v-t.inout" "$D/v-t.proof"
heavy b2v-root-t $B root "$D" 2 0 t "$D/v-t.inout" "$D/v-t.proof"
heavy b2v-mode1 $B node "$D" 2 1 t "$D/v-t.inout" "$D/v-t.proof"
echo "DONE $(date -u +%FT%TZ) head $(git rev-parse --short HEAD)" >> $L
