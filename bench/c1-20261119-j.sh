#!/bin/sh
# Tenth agent: the category 1 leaf slot (form T, BLAKE3, spBCS, 512-bit salts on every tree of
# the leaf proof, cap layer 7, terminal check by evaluation), level 0 and the general mode up to
# level 3, every proof verified natively. UNTIMED: each heavy step runs under
# `HEAVY_UNTIMED=1 heavy-slot.sh` with 3 threads; the timings these runs print are void. Sizes,
# row counts, footprints and pass/fail are the results.
# Usage: bench/c1-20261119-j.sh <step> [k0]      results: bench/results/c1-20261119-j.txt
# Build first: cargo build -j 3 --release --features cat1t,blake3 --example recbench
cd "$(dirname "$0")/.." || exit 1
R=bench/results/c1-20261119-j.txt; D=target/c1; mkdir -p $D
B=target/release/examples/recbench
export RAYON_NUM_THREADS=3
K=${2:-1}
F='test |test result|ZKSTAT|STAT|BUILD|SLOT|DEFERRED|WITNESS|PROOFS|CENSUS|BATCH|OUTER|VERIFY|REFUSED|BR-|CHILD|guard|peak memory|maximum resident|heavy slot|KILLED|refused|panicked|rror|rc '
light() { { echo "=== $(date -u +%FT%TZ) light: $* ; $(uptime | sed 's/.*load/load/')"; bench/guard.sh 5800 nice -n 10 "$@" 2>&1 | grep -a -E "$F"; } >> $R; }
heavy() { # one untimed heavy run; a refusal (load above 30, memory, slot busy) is retried every 20 s, 90 times
  label=$1; shift; tries=0
  while :; do
    out=$(HEAVY_UNTIMED=1 ${HEAVY_SLOT:-heavy-slot.sh} run "$label" -- /usr/bin/time -l "$@" 2>&1); rc=$?
    if [ $rc -eq 75 ] || [ $rc -eq 76 ]; then
      tries=$((tries + 1))
      if [ $tries -gt 90 ]; then echo "=== $(date -u +%FT%TZ) NOT RUN (slot refused 90 times): $*" >> $R; return 2; fi
      sleep 20; continue
    fi
    { echo "=== $(date -u +%FT%TZ) UNTIMED heavy (rc $rc, after $tries refusals): $* ; $(uptime | sed 's/.*load/load/')"; echo "$out" | grep -a -E "$F"; } >> $R
    return $rc
  done
}
case "$1" in
  proofs) light $B proofs 2 3 $D; light $B census 3 pub ;;
  slot) heavy b2-c1-slot $B slot 3 $D 2; light $B slotmeta 3 $D ;;
  node0) heavy b2-c1-node0-$K $B node0 $K $D 3 2 verify ;;
  lverify3) heavy b2-c1-lverify3 $B lverify 3 $D 3 $K 1 1 1 ;;
  l1) heavy b2-c1-lslot1 $B lslot 1 $D 3 $K; heavy b2-c1-lnode1 $B lnode 1 $D 3 $K 1; heavy b2-c1-lverify1 $B lverify 1 $D 3 $K 1 ;;
  l2) heavy b2-c1-lslot2 $B lslot 2 $D 3 $K 1; heavy b2-c1-lnode2 $B lnode 2 $D 3 $K 1 1; heavy b2-c1-lverify2 $B lverify 2 $D 3 $K 1 1 ;;
  l3) heavy b2-c1-lslot3 $B lslot 3 $D 3 $K 1 1; heavy b2-c1-lnode3 $B lnode 3 $D 3 $K 1 1 1; heavy b2-c1-lverify3 $B lverify 3 $D 3 $K 1 1 1 ;;
  tests) # the three tests the 5.8 GB guard killed in the ninth agent's pass (cat1t,blake3)
    for t in zk_recursion_leaf zk_statistics zk_pad_rank; do
      nice -n 10 cargo test -j 3 --release --features cat1t,blake3 --test $t --no-run 2>&1 | grep -E '^error'
      bin=$(ls -t target/release/deps/$t-* | grep -v '\.d$' | head -1)
      heavy b2-c1-test-$t $bin --test-threads 1 --include-ignored
    done ;;
  *) echo "step: proofs | slot | node0 [k] | l1 [k] | l2 [k] | l3 [k]"; exit 2 ;;
esac
tail -40 $R
