#!/bin/sh
# Every measurement goes through here: refuses to start above load 8, prints uptime, runs the
# command under the memory guard (5600 MB) and /usr/bin/time -l (peak resident size).
# Usage: bench/run.sh <result file> <leafbench args...>   (RAYON_NUM_THREADS from the environment)
cd "$(dirname "$0")/.." || exit 1
out=$1; shift
load=$(uptime | sed 's/.*load averages*: //' | cut -d' ' -f1 | cut -d. -f1)
if [ "$load" -ge 8 ]; then echo "load $load >= 8: not started" | tee -a "$out"; exit 2; fi
{
  echo "=== $(date -u +%FT%TZ) leafbench $* (threads ${RAYON_NUM_THREADS:-all}); $(uptime | sed 's/.*load/load/')"
  nice -n 10 bench/guard.sh 5600 /usr/bin/time -l target/release/examples/leafbench "$@" 2>&1 \
    | grep -E "STAT|STAGE|ROW|PROVE|WRAPPER|ZKLEAF|OUTER|SETUP|FRI|REC|BUILD|ARTEFACT|guard|maximum resident|peak memory|panicked|rror"
} | tee -a "$out"
