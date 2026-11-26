#!/bin/sh
# Final test pass of the fifth agent: both builds of this repository, and the vendored tests
# that changed since tests-20261119-g.txt.
cd "$(dirname "$0")/.."
export CARGO_TARGET_DIR="$PWD/target"
out=bench/results/tests-20261119-h.txt
F='Running|test result|guard|FAILED|panicked|^error|failed'
{
echo "== this repository, default build (pin field, 96-bit rows), every test but the ignored one ($(uptime | sed 's/.*load/load/'))"
bench/guard.sh 5800 nice -n 10 cargo test -j 3 --release -- --test-threads 1 2>&1 | grep -E "$F"
echo "== this repository, cat1 build (256-bit field, category 1 rows; node circuits compiled out)"
bench/guard.sh 5800 nice -n 10 cargo test -j 3 --release --no-default-features --features cat1 -- --test-threads 1 2>&1 | grep -E "$F"
echo "== vendored: binius-recursion lib (with symbolic::ext), default field"
( cd vendor/binius64 && ../../bench/guard.sh 5800 nice -n 10 cargo test -j 3 --release -p binius-recursion --lib -- --test-threads 2 2>&1 | grep -E "$F" )
echo "== vendored: prove_verify with binius-field/challenge256, one test thread"
( cd vendor/binius64 && ../../bench/guard.sh 5800 nice -n 10 cargo test -j 3 --release -p binius-prover --features binius-field/challenge256 --test prove_verify -- --test-threads 1 2>&1 | grep -E "$F|^test " )
echo done
} > $out 2>&1
