#!/bin/sh
# The wallet leaf under the mixed form T (cat1t build: 128-bit cells, 256-bit challenges; VENDOR.md
# change 27) against the all-256-bit build (cat1) and the pin's row, after changes 24 to 27.
# Builds are made by the caller (three copies of leafbench, see "build" below); this script only
# runs. Every timed run goes through ${HEAVY_SLOT:-heavy-slot.sh} (it refuses at load above 8);
# a run that cannot start is recorded as not run.
# Usage: bench/formt-20261119.sh build | run        results: bench/results/formt-20261119.txt
cd "$(dirname "$0")/.." || exit 1
R=bench/results/formt-20261119.txt; B=target/release/examples
if [ "${1:-run}" = build ]; then
  set -e
  nice -n 10 cargo build -j 3 --release --example leafbench
  cp $B/leafbench $B/leafbench-pin
  nice -n 10 cargo build -j 3 --release --no-default-features --features cat1 --example leafbench
  cp $B/leafbench $B/leafbench-cat1
  nice -n 10 cargo build -j 3 --release --no-default-features --features cat1t --example leafbench
  cp $B/leafbench $B/leafbench-cat1t
  exit 0
fi
run() { # <tries> <binary> <threads> <args...>: one timed run through the heavy slot
  tries=$1; bin=$2; th=$3; shift 3; i=0
  while [ $i -lt "$tries" ]; do
    i=$((i + 1))
    out=$(RAYON_NUM_THREADS=$th "${HEAVY_SLOT:-heavy-slot.sh}" run "b2-formt-$bin" -- /usr/bin/time -l $B/$bin "$@" 2>&1); rc=$?
    if [ $rc -ne 75 ] && [ $rc -ne 76 ]; then
      { echo "=== $(date -u +%FT%TZ) $bin $* (threads $th); exit $rc"
        echo "$out" | grep -a -E "ROW (Cat1|Pin96)|PROVE|WRAPPER|SETUP|heavy slot|KILLED|maximum resident|peak memory|panicked|rror"; } >> $R
      return 0
    fi
    sleep 30
  done
  echo "=== $(date -u +%FT%TZ) not run (slot busy or load): $bin $*" >> $R; return 2
}
T=${TRIES:-40}
for bin in leafbench-cat1t leafbench-cat1 leafbench-pin; do
  [ -x $B/$bin ] || { echo "=== missing $bin (run: $0 build)" >> $R; continue; }
  run $T $bin 1 prove 3 zkpub 5
  run $T $bin 4 prove 3 zkpub 5
  run $T $bin 10 prove 3 zkpub 5
  run $T $bin 4 prove 3 plain 5
done
for rate in 1 2 4; do run $T leafbench-cat1t 1 prove $rate zkpub 3; done
echo "=== $(date -u +%FT%TZ) done" >> $R
