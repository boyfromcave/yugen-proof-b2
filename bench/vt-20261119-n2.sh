#!/bin/sh
# Fourteenth agent, second run: the full suites after vendored changes 42 and 43 and the cap layer at 5; as vt-20261119-n.sh, with
# --no-fail-fast so that one failing binary does not hide the others. Light steps under the 5.8 GB guard, three cargo jobs,
# two test threads; heavy steps (more than 6 GB) through the untimed heavy slot, three threads.
# Usage: bench/vt-20261119-n2.sh [step ..]   steps: vendored own own-c1 heavy   (default: all)
# Results: bench/results/tests-20261119-n2.txt
cd "$(dirname "$0")/.." || exit 1
ROOT=$PWD; R=$ROOT/bench/results/tests-20261119-n2.txt
export CARGO_TARGET_DIR="$PWD/target"
F='^test result|Running|panicked|^error|guard|FAILED|failed|peak memory|heavy slot|KILLED|refused|NOT RUN'
light() { { echo "=== $(date -u +%FT%TZ) light: $* ; $(uptime | sed 's/.*load/load/')"; $ROOT/bench/guard.sh 5800 nice -n 10 "$@" 2>&1 | grep -a -E "$F"; } >> $R; }
heavy() { # one untimed heavy run, retried every 20 s while the slot refuses, 60 times
  label=$1; shift; tries=0
  while :; do
    out=$(HEAVY_UNTIMED=1 RAYON_NUM_THREADS=3 ${HEAVY_SLOT:-heavy-slot.sh} run "$label" -- /usr/bin/time -l "$@" 2>&1); rc=$?
    if [ $rc -eq 75 ] || [ $rc -eq 76 ]; then
      tries=$((tries + 1))
      if [ $tries -gt 60 ]; then echo "=== $(date -u +%FT%TZ) NOT RUN (slot refused 60 times): $*" >> $R; return 2; fi
      sleep 20; continue
    fi
    { echo "=== $(date -u +%FT%TZ) UNTIMED heavy (rc $rc, after $tries refusals): $* ; $(uptime | sed 's/.*load/load/')"; echo "$out" | grep -a -E "$F|^test "; } >> $R
    return $rc
  done
}
[ $# -eq 0 ] && set -- vendored own own-c1 heavy
for step in "$@"; do
  case "$step" in
    vendored)
      ( cd vendor/binius64 && light cargo test -j 3 --release -p binius-compute -p binius-prover -p binius-verifier -p binius-iop -p binius-iop-prover -p binius-recursion --no-fail-fast --lib --tests -- --test-threads 2 ) ;;
    own) light cargo test -j 3 --release --no-fail-fast --lib --tests -- --test-threads 2 ;;
    own-c1) light cargo test -j 3 --release --no-fail-fast --features cat1t,blake3 --lib --tests -- --test-threads 2 ;;
    heavy)
      ( cd vendor/binius64 && nice -n 10 cargo test -j 3 --release -p binius-prover --features binius-field/challenge256 --test prove_verify --no-run 2>&1 | grep -E '^error' )
      bin=$(ls -t $ROOT/target/release/deps/prove_verify-* | grep -v '\.d$' | head -1)
      heavy b2-n2-prove-verify-256 $bin --test-threads 1
      for t in zk_recursion_leaf zk_statistics; do
        nice -n 10 cargo test -j 3 --release --features cat1t,blake3 --test $t --no-run 2>&1 | grep -E '^error'
        bin=$(ls -t target/release/deps/$t-* | grep -v '\.d$' | head -1)
        heavy b2-n2-c1-$t $bin --test-threads 1 --include-ignored
      done
      echo "=== zk_pad_rank in cat1t,blake3: NOT RUN (12.67 GiB, section 11.5: over this machine's limit)" >> $R ;;
  esac
done
echo "ALLDONE $* $(date -u +%FT%TZ)" >> $R
