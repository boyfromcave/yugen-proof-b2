#!/bin/sh
# Vendored tests after changes 16 to 18: the pin's field (default) and the 256-bit field.
cd "$(dirname "$0")/../vendor/binius64"
export CARGO_TARGET_DIR="$PWD/../../target"
out=../../bench/results/tests-20261119-g.txt
F='Running|test result|guard|FAILED|panicked|^error|failed'
{
echo "== default field: transcript math ip ip-prover iop iop-prover verifier prover spartan-* (lib and tests) ($(uptime | sed 's/.*load/load/'))"
../../bench/guard.sh 5800 nice -n 10 cargo test -j 3 --release -p binius-field -p binius-transcript -p binius-math -p binius-ip -p binius-ip-prover -p binius-iop -p binius-iop-prover -p binius-verifier -p binius-prover -p binius-spartan-frontend -p binius-spartan-verifier -p binius-spartan-prover -p binius-core --lib --tests -- --test-threads 2 2>&1 | grep -E "$F"
echo "== 256-bit field (binius-field/challenge256): field, verifier, prover end to end, spartan prover tests"
../../bench/guard.sh 5800 nice -n 10 cargo test -j 3 --release -p binius-field --features challenge256 --lib -- --test-threads 2 2>&1 | grep -E "$F"
../../bench/guard.sh 5800 nice -n 10 cargo test -j 3 --release -p binius-prover --features binius-field/challenge256 --test prove_verify -- --test-threads 2 2>&1 | grep -E "$F"
../../bench/guard.sh 5800 nice -n 10 cargo test -j 3 --release -p binius-verifier -p binius-spartan-verifier --features binius-field/challenge256 --lib -- --test-threads 2 2>&1 | grep -E "$F"
echo done
} > $out 2>&1
