#!/bin/sh
# Measurements of the mode-1 leaf, as bench/run.sh makes them for mode 0: refuses to start above
# load 8, prints uptime, runs under the memory guard (5600 MB) and /usr/bin/time -l.
# Usage: bench/mode1.sh <result file> <leafbench1 args...>   (RAYON_NUM_THREADS from the environment)
cd "$(dirname "$0")/.." || exit 1
out=$1; shift
load=$(uptime | sed 's/.*load averages*: //' | cut -d' ' -f1 | cut -d. -f1)
if [ "$load" -ge 8 ]; then echo "load $load >= 8: not started" | tee -a "$out"; exit 2; fi
{
  echo "=== $(date -u +%FT%TZ) leafbench1 $* (threads ${RAYON_NUM_THREADS:-all}); $(uptime | sed 's/.*load/load/')"
  nice -n 10 bench/guard.sh 5600 /usr/bin/time -l target/release/examples/leafbench1 "$@" 2>&1 \
    | grep -E "STAT|ROW|PROVE|SETUP|FRI|guard|maximum resident|peak memory|panicked|rror"
} | tee -a "$out"
