#!/bin/sh
# Wallet-memory branch: this repository's tests named in the task, and the vendored tests of
# every crate touched by vendored changes 20 to 22.
cd "$(dirname "$0")/.."
export CARGO_TARGET_DIR="$PWD/target"
out=bench/results/tests-20261119-wm.txt
F='Running|test result|guard|FAILED|panicked|^error|failed'
{
echo "== this repository, default build: wallet_key wallet_prove wallet_vectors transcript_binding zk_statistics ($(uptime | sed 's/.*load/load/'))"
for t in wallet_key wallet_prove wallet_vectors transcript_binding zk_statistics; do
  bench/guard.sh 5600 nice -n 10 cargo test -j 3 --release --offline --test $t -- --test-threads 1 2>&1 | grep -E "$F"
done
echo "== vendored: binius-verifier binius-prover binius-spartan-frontend binius-spartan-verifier binius-spartan-prover, lib and tests"
( cd vendor/binius64 && ../../bench/guard.sh 5600 nice -n 10 cargo test -j 3 --release --offline -p binius-verifier -p binius-prover -p binius-spartan-frontend -p binius-spartan-verifier -p binius-spartan-prover --lib --tests -- --test-threads 2 2>&1 | grep -E "$F" )
echo done
} > $out 2>&1
