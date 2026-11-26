#!/bin/sh
# Memory guard (rule: no process above 6 GB resident). Runs a command in its own process group
# and, ten times a second, samples the resident size of every process in that group. If any
# single process passes the limit the whole group is killed.
# Usage: guard.sh <limit MB> <command...>     (limit used in this repository: 5800)
# Prints the 1-minute load before the run and the largest single-process peak after it.
limit=$1; shift
echo "guard: $(uptime | sed 's/.*load averages*: //') load before; limit ${limit} MB"
set -m 2>/dev/null
"$@" &
pid=$!
peak=0
while kill -0 $pid 2>/dev/null; do
  max=$(ps -axo pgid=,rss= | awk -v g=$pid '$1==g && $2>m {m=$2} END {print int(m/1024)}')
  [ -n "$max" ] || max=0
  [ "$max" -gt "$peak" ] && peak=$max
  if [ "$max" -gt "$limit" ]; then
    kill -9 -$pid 2>/dev/null; kill -9 $pid 2>/dev/null
    echo "guard: KILLED at ${max} MB (limit ${limit} MB)"
    exit 137
  fi
  sleep 0.1
done
wait $pid
code=$?
echo "guard: peak ${peak} MB (largest single process, sampled 10/s); exit $code"
exit $code
