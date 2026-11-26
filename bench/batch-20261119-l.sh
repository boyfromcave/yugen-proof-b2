#!/bin/sh
# Twelfth agent: the batching prover (C-4), category 1 (cat1t,blake3). Steps `old1 old2 old3`
# run the batching of a level-1/2/3 node of one child with the prover as found, with its profile;
# `new1 new2 new3` the phased prover (section 13). A plain run is a TIMED run (heavy slot, load
# under 8, 4 threads); UNTIMED=1 runs through the untimed slot on 3 threads and its record says so
# (shares and counts only: no timing of such a record is a result).
# Usage: [UNTIMED=1] bench/batch-20261119-l.sh <step ..>     results: bench/results/batch-20261119-l.txt
# Build first: cargo build -j 3 --release --features cat1t,blake3 --example recbench
cd "$(dirname "$0")/.." || exit 1
R=bench/results/batch-20261119-l.txt; D=${DIR:-target/c1}
X=target/release/examples
F='KEYS|BATCH|OUTER|VERIFY|BUILD|FOOTPRINT|peak memory|maximum resident|heavy slot|KILLED|refused|panicked|rror|real |UNTIMED'
run() { # run <label> [VAR=value ..] -- <command ..>
  label=$1; shift; threads=4; kind=TIMED; [ "${UNTIMED:-0}" = 1 ] && { threads=3; kind=UNTIMED; }
  envs="RAYON_NUM_THREADS=$threads"
  while [ "$1" != "--" ]; do envs="$envs $1"; shift; done; shift
  tries=0
  while :; do
    out=$(HEAVY_UNTIMED=${UNTIMED:-0} ${HEAVY_SLOT:-heavy-slot.sh} run "$label" -- /usr/bin/time -l env $envs "$@" 2>&1); rc=$?
    if [ $rc -eq 75 ] || [ $rc -eq 76 ]; then
      tries=$((tries + 1))
      if [ $tries -gt ${TRIES:-20} ]; then echo "=== $(date -u +%FT%TZ) NOT RUN (refused $tries times; last: $(echo "$out" | tail -1)): $label" >> $R; return 2; fi
      sleep 30; continue
    fi
    { echo "=== $(date -u +%FT%TZ) $kind $label (rc $rc, after $tries refusals):$envs $* ; $(uptime | sed 's/.*load/load/')"; echo "$out" | grep -a -E "$F"; } >> $R
    return $rc
  done
}
for step in "$@"; do
  case "$step" in
    old1) run old-lnode1 RECBENCH_DIRECT=1 RECBENCH_BATCH_ONLY=1 RECBENCH_BATCH_PROFILE=1 RECBENCH_BATCH_OLD=1 -- $X/recbench lnode 1 $D 3 1 1 ;;
    old2) run old-lnode2 RECBENCH_DIRECT=1 RECBENCH_BATCH_ONLY=1 RECBENCH_BATCH_PROFILE=1 RECBENCH_BATCH_OLD=1 -- $X/recbench lnode 2 $D 3 1 1 1 ;;
    old3) run old-lnode3 RECBENCH_DIRECT=1 RECBENCH_BATCH_ONLY=1 RECBENCH_BATCH_PROFILE=1 RECBENCH_BATCH_OLD=1 -- $X/recbench lnode 3 $D 3 1 1 1 1 ;;
    new1) run new-lnode1 RECBENCH_DIRECT=1 RECBENCH_BATCH_ONLY=1 RECBENCH_BATCH_PROFILE=1 -- $X/recbench lnode 1 $D 3 1 1 ;;
    new2) run new-lnode2 RECBENCH_DIRECT=1 RECBENCH_BATCH_ONLY=1 RECBENCH_BATCH_PROFILE=1 -- $X/recbench lnode 2 $D 3 1 1 1 ;;
    new3) run new-lnode3 RECBENCH_DIRECT=1 RECBENCH_BATCH_ONLY=1 RECBENCH_BATCH_PROFILE=1 -- $X/recbench lnode 3 $D 3 1 1 1 1 ;;
    new1x4) run new-lnode1-4children RECBENCH_DIRECT=1 RECBENCH_BATCH_ONLY=1 RECBENCH_BATCH_PROFILE=1 -- $X/recbench lnode 1 $D 3 1 4 ;;
    old1x4) run old-lnode1-4children RECBENCH_DIRECT=1 RECBENCH_BATCH_ONLY=1 RECBENCH_BATCH_PROFILE=1 RECBENCH_BATCH_OLD=1 -- $X/recbench lnode 1 $D 3 1 4 ;;
    # Shift keys of one slot standing for every copy (VENDOR.md change 40): level-0 nodes of K
    # slots at rate 1/8 (3) or 1/4 (2), each proof then verified in a process of its own.
    keys1|keys2|keys3|keys4) k=${step#keys}; run node0-$k-slotkeys RECBENCH_DIRECT=1 RECBENCH_KEYS=slot -- $X/recbench node0 $k $D 3 2
      run node0-$k-verify RECBENCH_DIRECT=1 -- $X/recbench node0 $k $D 3 2 verifyonly ;;
    keys4r4) run node0-4-rate4-slotkeys RECBENCH_DIRECT=1 RECBENCH_KEYS=slot -- $X/recbench node0 4 target/c1r2 2 2
      run node0-4-rate4-verify RECBENCH_DIRECT=1 -- $X/recbench node0 4 target/c1r2 2 2 verifyonly ;;
    built2) run node0-2-keys-built RECBENCH_DIRECT=1 RECBENCH_KEYS=build -- $X/recbench node0 2 $D 3 2 ;;
    # The chain with the phased batching and the slot's keys, each node proof verified in a
    # process of its own. target/c1l holds links to the inputs of target/c1 and the new proofs.
    chain1) run lnode1-slotkeys RECBENCH_DIRECT=1 RECBENCH_KEYS=slot RECBENCH_BATCH_PROFILE=1 -- $X/recbench lnode 1 target/c1l 3 1 1
      run lnode1-verify RECBENCH_DIRECT=1 -- $X/recbench lverify 1 target/c1l 3 1 1 ;;
    chain2) run lnode2-slotkeys RECBENCH_DIRECT=1 RECBENCH_KEYS=slot RECBENCH_BATCH_PROFILE=1 -- $X/recbench lnode 2 target/c1l 3 1 1 1
      run lnode2-verify RECBENCH_DIRECT=1 -- $X/recbench lverify 2 target/c1l 3 1 1 1 ;;
    chain3) run lnode3-slotkeys RECBENCH_DIRECT=1 RECBENCH_KEYS=slot RECBENCH_BATCH_PROFILE=1 -- $X/recbench lnode 3 target/c1l 3 1 1 1 1
      run lnode3-verify RECBENCH_DIRECT=1 -- $X/recbench lverify 3 target/c1l 3 1 1 1 1 ;;
    *) echo "unknown step $step" ;;
  esac
done
echo "DONE $* $(date -u +%FT%TZ)" >> $R
