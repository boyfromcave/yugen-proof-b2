#!/bin/sh
# Twentieth agent (zkpub: the pin's wrapper layout, the production setting of ZkLeaf::setup): as leaf04-20261120-r.sh through the timed heavy slot (the cat1t leaf passes 5.6 GB).
cd "$(dirname "$0")/.." || exit 1
R=bench/results/leaf04-20261120-r.txt
F='STAT|PROVE|SETUP|ROW |peak memory|heavy slot|KILLED|refused|panicked'
for v in 0.3 0.4; do
  tries=0
  while :; do
    out=$(YUGEN_STATEMENT=$v RAYON_NUM_THREADS=4 ${HEAVY_SLOT:-heavy-slot.sh} run b2-r-leaf$v -- /usr/bin/time -l target/release/examples/leafbench prove 3 zkpub 3 2>&1); rc=$?
    if [ $rc -eq 75 ] || [ $rc -eq 76 ]; then tries=$((tries+1)); [ $tries -gt 120 ] && break; sleep 30; continue; fi
    { echo "=== $(date -u +%FT%TZ) TIMED heavy statement $v (rc $rc): $(uptime | sed 's/.*load/load/')"; echo "$out" | grep -a -E "$F"; } >> $R; break
  done
done
echo "ALLDONE heavy2 $(date -u +%FT%TZ)" >> $R
