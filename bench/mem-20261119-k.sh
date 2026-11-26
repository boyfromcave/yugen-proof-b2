#!/bin/sh
# Eleventh agent: memory anatomy of the node prover at category 1 (cat1t,blake3), UNTIMED.
# Each run goes through `HEAVY_UNTIMED=1 heavy-slot.sh` with 3 threads; timings are void.
# Usage: bench/mem-20261119-k.sh <label> [VAR=value ..] -- <command ..>
#   results: bench/results/mem-20261119-k.txt (MEM, BIG, FOOTPRINT, CS, PROVE, OUTER, peak lines)
# Build first: cargo build -j 3 --release --features cat1t,blake3 --example csbench --example recbench
cd "$(dirname "$0")/.." || exit 1
R=bench/results/mem-20261119-k.txt
label=$1; shift
envs=""
while [ "$1" != "--" ]; do envs="$envs $1"; shift; done
shift
: "${RAYON_NUM_THREADS:=3}"; export RAYON_NUM_THREADS
F='^test |test result|F2|FRI|MERKLE|STAT|SLOT|INFO|MEM|BIG|FOOTPRINT|^CS|PROVE|SETUP|BUILD|BATCH|OUTER|VERIFY|REFUSED|BR-|STAMP|LAW|peak memory|maximum resident|heavy slot|KILLED|refused|panicked|rror'
tries=0
while :; do
  out=$(HEAVY_UNTIMED=1 ${HEAVY_SLOT:-heavy-slot.sh} run "$label" -- /usr/bin/time -l env $envs "$@" 2>&1); rc=$?
  if [ $rc -eq 75 ] || [ $rc -eq 76 ]; then
    tries=$((tries + 1))
    if [ $tries -gt 90 ]; then echo "=== $(date -u +%FT%TZ) NOT RUN (slot refused 90 times): $label" >> $R; exit 2; fi
    sleep 20; continue
  fi
  { echo "=== $(date -u +%FT%TZ) UNTIMED heavy $label (rc $rc, after $tries refusals, threads $RAYON_NUM_THREADS):$envs $* ; $(uptime | sed 's/.*load/load/')"; echo "$out" | grep -a -E "$F"; } >> $R
  echo "$out" | grep -a -E "$F"
  exit $rc
done
