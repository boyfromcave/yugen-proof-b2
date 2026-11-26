#!/bin/sh
# Wallet memory runs (docs/wallet-memory.md). Refuses to start above load 8; every native run
# under the memory guard and /usr/bin/time -l ("peak memory footprint").
# Usage: bench/walletmem.sh <result file> <key dir> <label>
cd "$(dirname "$0")/.." || exit 1
out=$1; dir=$2; label=$3
load=$(uptime | sed 's/.*load averages*: //' | cut -d' ' -f1 | cut -d. -f1)
if [ "$load" -ge 8 ]; then echo "load $load >= 8: not started" | tee -a "$out"; exit 2; fi
F='STAGE|FILL|SPAN|TOP|MAKE|VERIFIED|WASI|guard|maximum resident|peak memory|panicked|rror'
run() { echo "--- $*"; nice -n 10 bench/guard.sh 5600 /usr/bin/time -l "$@" 2>&1 | grep -E "$F"; }
{
  echo "=== $(date -u +%FT%TZ) $label; $(uptime | sed 's/.*load/load/')"
  W=target/release/examples/walletbench
  RAYON_NUM_THREADS=4 run $W baseline 3
  run $W make 3 "$dir"
  RAYON_NUM_THREADS=4 WALLETBENCH_SPANS=1 run $W prove "$dir"
  RAYON_NUM_THREADS=1 run $W prove "$dir"
  RAYON_NUM_THREADS=4 WALLETBENCH_SPANS=1 run $W wallet "$dir" verify
  RAYON_NUM_THREADS=4 run $W wallet "$dir"
  RAYON_NUM_THREADS=1 run $W wallet "$dir"
  if [ -f target/wasm32-wasip1/release/examples/walletbench.wasm ]; then
    echo "--- wasm32-wasip1, Node $(node --version): baseline 3"
    node bench/run-wasi-wallet.mjs "$dir" baseline 3 2>&1 | grep -E "$F"
    echo "--- wasm32-wasip1: prove /key"
    node bench/run-wasi-wallet.mjs "$dir" prove /key 2>&1 | grep -E "$F"
    echo "--- wasm32-wasip1: wallet /key"
    node bench/run-wasi-wallet.mjs "$dir" wallet /key 2>&1 | grep -E "$F"
  fi
} | tee -a "$out"
