#!/bin/sh
# Eleventh agent: tests after vendored changes 37 to 39 and src/memprof.rs. Light (5.8 GB guard).
# Results: bench/results/tests-20261119-k.txt
cd "$(dirname "$0")/.." || exit 1
R=bench/results/tests-20261119-k.txt
# The vendored workspace builds inside this repository too (a machine-wide cargo configuration
# would otherwise place it in a shared directory).
export CARGO_TARGET_DIR="$PWD/target"
F='^test |test result|panicked|^error|guard'
{
echo "=== $(date -u +%FT%TZ) vendored: binius-compute (lib), binius-prover (lib, prove_verify, shift), binius-verifier (lib); pin's field"
( cd vendor/binius64 && ../../bench/guard.sh 5800 nice -n 10 cargo test -j 3 --release -p binius-compute -p binius-prover -p binius-verifier --lib --tests -- --test-threads 2 2>&1 | grep -E "$F" | grep -v '\.\.\. ok$' )
echo "=== $(date -u +%FT%TZ) vendored: binius-prover prove_verify in the 256-bit field"
( cd vendor/binius64 && ../../bench/guard.sh 5800 nice -n 10 cargo test -j 3 --release -p binius-prover --features binius-field/challenge256 --test prove_verify -- --test-threads 1 2>&1 | grep -E "$F" )
echo "=== $(date -u +%FT%TZ) this repository: memprof (default build)"
bench/guard.sh 5800 nice -n 10 cargo test -j 3 --release --test memprof -- --nocapture 2>&1 | grep -E "$F|footprint GiB"
} >> $R 2>&1
tail -60 $R
