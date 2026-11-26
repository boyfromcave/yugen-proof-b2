#!/bin/sh
# Runs one command in the heavy slot (${HEAVY_SLOT:-heavy-slot.sh}), retrying every 90 s while
# the slot is busy (exit 75) or refuses for load or memory (exit 76), for at most <tries> tries.
# Usage: bench/heavy-retry.sh <tries> <label> <result file> <command...>
tries=$1; label=$2; out=$3; shift 3
i=0
while [ $i -lt "$tries" ]; do
  i=$((i + 1))
  "${HEAVY_SLOT:-heavy-slot.sh}" run "$label" -- "$@" > "$out.tmp" 2>&1
  rc=$?
  if [ $rc -ne 75 ] && [ $rc -ne 76 ]; then
    { echo "=== $(date -u +%FT%TZ) $label: $* (try $i, exit $rc)"; grep -a -E "PASSES|SLOT|CHECK|VERIFY|BATCH|LEAF|LEAVES|CHILD|NODE|DROPPED|test result|peak memory footprint|maximum resident|BUILD|STAT|WITNESS|DEFERRED|REFUSED|OUTER|heavy slot|KILLED|peak|panicked|ZKREC-STAGE|rror" "$out.tmp" | cut -c1-600; } >> "$out"
    rm -f "$out.tmp"; exit $rc
  fi
  sleep 90
done
{ echo "=== $(date -u +%FT%TZ) $label: not started in $tries tries: $(tail -1 "$out.tmp")"; } >> "$out"
rm -f "$out.tmp"; exit 75
