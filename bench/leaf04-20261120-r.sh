#!/bin/sh
# Twentieth agent: the 0.4 leaf against the 0.3.2 leaf, one binary (cat1t,blake3 at b4f6c42),
# zero knowledge, rate 1/8, four threads, three proofs each. Waits for a 1-minute load under 8.
# Results: bench/results/leaf04-20261120-r.txt
cd "$(dirname "$0")/.." || exit 1
R=bench/results/leaf04-20261120-r.txt
while :; do
  l=$(uptime | sed 's/.*load averages*: //' | cut -d' ' -f1 | cut -d. -f1)
  [ "$l" -lt 8 ] && break; sleep 30
done
export RAYON_NUM_THREADS=4
bench/run.sh $R prove 3 zk 3
YUGEN_STATEMENT=0.4 bench/run.sh $R prove 3 zk 3
echo "ALLDONE $(date -u +%FT%TZ)" >> $R
