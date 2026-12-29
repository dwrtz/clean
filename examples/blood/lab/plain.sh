#!/bin/sh
# Run the two uncached suites back-to-back and retain a matched pair.
set -eu
export RIVALS=source
out=$(mktemp -d "$PWD/build/plain.XXXXXXXX")
mkdir "$out/bbench"
sh lab/run.sh
cp build/measurements/host.txt build/measurements/samples.csv "$out/"
sh bench.sh --source
cp build/results/source/binaries.sha256 build/results/source/samples.jsonl "$out/bbench/"
(cd "$out"; sha256sum host.txt samples.csv bbench/samples.jsonl bbench/binaries.sha256 >manifest.sha256)
sh lab/threshold.sh "$out"
ln -s "$(basename "$out")" "$out/current"
if test "$(uname -s)" = Darwin; then mv -hf "$out/current" build/plain
else mv -Tf "$out/current" build/plain; fi
echo "Uncached receipts in build/plain"
