#!/bin/sh
# Fifteenth agent: decision D-6 TIMED. The final verifier of a level-L root of the chain with
# query groups (recbench lfinal): every table built first, then the whole verification five
# times, four threads. Plain heavy slot: refused above a 1-minute load of 8, so a result here is
# a timing. Retries every 30 s while the slot refuses, up to TRIES (default 40) times.
# Usage: bench/d6-final-20261120-o.sh <L> [<L> ..]     DIR (default target/q6), RATE (default 3)
# Results: bench/results/d6-final-20261120-o.txt
cd "$(dirname "$0")/.." || exit 1
D=${DIR:-target/q6}; R=${RATE:-3}; X=${X:-target/release/examples/recbench-c1}; OUT=bench/results/d6-final-20261120-o.txt
for l in "$@"; do
  caps=$(i=0; while [ $i -le $l ]; do printf '1 '; i=$((i + 1)); done)
  tries=0
  while :; do
    out=$(${HEAVY_SLOT:-heavy-slot.sh} run b2-o-d6 -- /usr/bin/time -l env RAYON_NUM_THREADS=4 RECBENCH_GROUPED=1 RECBENCH_DIRECT=1 $X lfinal $l $D $R $caps 2>&1); rc=$?
    if [ $rc -eq 75 ] || [ $rc -eq 76 ]; then tries=$((tries + 1)); [ $tries -gt ${TRIES:-40} ] && { echo "=== $(date -u +%FT%TZ) NOT RUN (refused $tries times, load $(uptime | sed 's/.*load averages: //')): lfinal $l" >> $OUT; break; }; sleep 30; continue; fi
    { echo "=== $(date -u +%FT%TZ) TIMED (rc $rc, after $tries refusals) $X lfinal $l $D $R $caps; $(uptime | sed 's/.*load/load/')"; echo "$out" | grep -a -E 'FINAL|heavy slot|peak memory|panicked|rror'; } >> $OUT
    break
  done
done
echo "DONE $* $(date -u +%FT%TZ)" >> $OUT
