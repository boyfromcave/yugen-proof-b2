#!/bin/sh
# The node-size circuit of bench/cat1-node-20261119.sh once more, each build under the heavy
# slot, with verification settled by the grouped wiring evaluator. Usage: <pin|cat1> <threads>
cd "$(dirname "$0")/.."
until [ "$(uptime | sed 's/.*load averages*: //' | cut -d' ' -f1 | cut -d. -f1)" -lt 8 ]; do sleep 10; done
echo "=== $(date -u +%FT%TZ) heavy slot: csbench-$1 slot.cs slot-0.wit rate 1/8 (threads $2), verification with the grouped wiring evaluator; $(uptime | sed 's/.*load/load/')"
RAYON_NUM_THREADS=$2 ${HEAVY_SLOT:-heavy-slot.sh} run b2-node-$1 -- /usr/bin/time -l target/release/examples/csbench-$1 target/slot/slot.cs target/slot/slot-0.wit 3 2>&1 \
  | grep -E "refused|busy|TABLES|PROVE|VERIFY|KILLED|peak memory|panicked|rror"
