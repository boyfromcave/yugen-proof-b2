#!/bin/sh
# A node-size circuit (the stored leaf-verifier slot of the pin's field, 4.23 M AND rows and
# 0.79 M BMUL rows, with a stored witness) proven by the pin's build and by the cat1 build.
cd "$(dirname "$0")/.."
out=bench/results/cat1-node-20261119.txt
wait_load() { while [ "$(uptime | sed 's/.*load averages*: //' | cut -d' ' -f1 | cut -d. -f1)" -ge 8 ]; do sleep 20; done; }
{
for bin in csbench-pin csbench-cat1; do
  for th in 10 4; do
    wait_load
    echo "=== $(date -u +%FT%TZ) $bin slot.cs slot-0.wit rate 1/8 (threads $th); $(uptime | sed 's/.*load/load/')"
    RAYON_NUM_THREADS=$th nice -n 10 bench/guard.sh 5800 /usr/bin/time -l target/release/examples/$bin target/slot/slot.cs target/slot/slot-0.wit 3 2>&1 \
      | grep -E "CS|ROW|PROVE|SETUP|VERIFY|guard|maximum resident|peak memory|panicked|rror"
  done
done
echo done
} > $out 2>&1
