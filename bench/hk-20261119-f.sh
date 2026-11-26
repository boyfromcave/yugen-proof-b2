#!/bin/sh
# Housekeeping run after vendored changes 14 and 15 and the layout default switch.
cd "$(dirname "$0")/.."
export CARGO_TARGET_DIR="$PWD/target"
out=bench/results/tests-20261119-f.txt
{
echo "== repository tests: zk_*, wallet_prove, wallet_mutation ($(uptime | sed 's/.*load/load/'))"
for t in wallet_prove wallet_mutation zk_pad_rank zk_statistics; do
  bench/guard.sh 5800 nice -n 10 cargo test -j 3 --release --test $t -- --test-threads 1 2>&1 | grep -E "Running|test result|guard|FAILED|panicked|error"
done
echo "== vendored: binius-verifier, binius-spartan-verifier (lib and tests)"
( cd vendor/binius64 && ../../bench/guard.sh 5800 nice -n 10 cargo test -j 3 --release -p binius-verifier -p binius-spartan-verifier --lib --tests -- --test-threads 2 2>&1 | grep -E "Running|test result|guard|FAILED|panicked|error" )
echo "== vendored: binius-recursion (lib and tests, two test threads)"
( cd vendor/binius64 && ../../bench/guard.sh 5800 nice -n 10 cargo test -j 3 --release -p binius-recursion --lib --tests -- --test-threads 2 2>&1 | grep -E "Running|test result|guard|FAILED|panicked|error" )
echo done
} > $out 2>&1
