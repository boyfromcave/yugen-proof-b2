#!/bin/sh
# Ninth agent: tests after vendored changes 30 to 32 (A-6, spBCS, Merkle framing), both builds of
# this repository, the vendored crates the changes touch, and the category 1 slot census.
cd "$(dirname "$0")/.."
export CARGO_TARGET_DIR="$PWD/target"
out=bench/results/tests-20261119-i.txt
F='Running|test result|guard|FAILED|panicked|^error|failed|CENSUS|SPBCS'
{
echo "== this repository, default build (pin field, SHA-256 trees) ($(uptime | sed 's/.*load/load/'))"
bench/guard.sh 5800 nice -n 10 cargo test -j 3 --release --no-fail-fast -- --test-threads 1 2>&1 | grep -E "$F"
echo "== this repository, cat1t + blake3 (256-bit field, form T, BLAKE3 trees) ($(uptime | sed 's/.*load/load/'))"
bench/guard.sh 5800 nice -n 10 cargo test -j 3 --release --no-fail-fast --features cat1t,blake3 -- --test-threads 1 2>&1 | grep -E "$F"
echo "== vendored: transcript, hash, hash-prover, iop, iop-prover, verifier, recursion (lib and end to end), pin field"
( cd vendor/binius64 && ../../bench/guard.sh 5800 nice -n 10 cargo test -j 3 --release --no-fail-fast -p binius-transcript -p binius-hash -p binius-hash-prover -p binius-iop -p binius-iop-prover -p binius-verifier -p binius-recursion --lib --tests -- --test-threads 2 2>&1 | grep -E "$F" )
echo "== vendored: recursion with challenge256, cell128, merkle-blake3"
( cd vendor/binius64 && ../../bench/guard.sh 5800 nice -n 10 cargo test -j 3 --release --no-fail-fast -p binius-recursion --features binius-field/challenge256,binius-field/cell128,merkle-blake3 --lib --test recursion_end_to_end --test zk_recursion -- --test-threads 2 2>&1 | grep -E "$F" )
echo "== category 1 leaf slot census, cat1t + blake3, spBCS ($(uptime | sed 's/.*load/load/'))"
nice -n 10 cargo build -j 3 --release --features cat1t,blake3 --example recbench 2>&1 | grep -E '^error'
bench/guard.sh 5800 nice -n 10 target/release/examples/recbench census 3 pub 2>&1 | grep -E "$F"
echo done
} > $out 2>&1
