#!/bin/sh
# The wallet leaf at the category 1 row (cat1 build: 256-bit field) against the pin's row, same
# binary source, same machine. Each run waits for a 1-minute load under 8.
cd "$(dirname "$0")/.."
out=bench/results/cat1-20261119.txt
wait_load() { while [ "$(uptime | sed 's/.*load averages*: //' | cut -d' ' -f1 | cut -d. -f1)" -ge 8 ]; do sleep 20; done; }
run() { # <binary> <threads> <args...>
  bin=$1; th=$2; shift 2; wait_load
  echo "=== $(date -u +%FT%TZ) $bin $* (threads $th); $(uptime | sed 's/.*load/load/')"
  RAYON_NUM_THREADS=$th nice -n 10 bench/guard.sh 5800 /usr/bin/time -l target/release/examples/$bin "$@" 2>&1 \
    | grep -E "ROW|PROVE|WRAPPER|SETUP|FRI|guard|maximum resident|peak memory|panicked|rror"
}
{
for bin in leafbench-cat1 leafbench-pin; do
  for rate in 3 1; do
    run $bin 1 prove $rate zkpub 5
    run $bin 4 prove $rate zkpub 5
  done
  run $bin 10 prove 3 zkpub 5
  run $bin 4 prove 3 plain 5
done
run leafbench-cat1 1 prove 2 zkpub 3
run leafbench-cat1 1 prove 4 zkpub 3
wait_load
echo "=== $(date -u +%FT%TZ) wasm32-wasip1 in $(node --version), one thread, no SIMD flags, cat1; $(uptime | sed 's/.*load/load/')"
for mode in plain zkpub; do
  nice -n 10 bench/guard.sh 5800 node bench/run-wasi-cat1.mjs prove 3 $mode 3 2>&1 | grep -E "ROW Cat1|PROVE|WASI|guard|rror"
done
echo done
} > $out 2>&1
