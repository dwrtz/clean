#!/bin/sh
# Run the two uncached suites back-to-back and retain a matched pair.
set -eu
export RIVALS=source
out=$(mktemp -d "$PWD/build/plain.XXXXXXXX")
mkdir "$out/bbench"
sh lab/cpu.sh start >"$out/cpu.csv"
sh lab/run.sh
sh lab/cpu.sh process >>"$out/cpu.csv"
sh bench.sh --source
sh lab/cpu.sh bbench >>"$out/cpu.csv"
cp build/measurements/host.txt build/measurements/samples.csv "$out/"
cp build/results/source/binaries.sha256 build/results/source/samples.jsonl "$out/bbench/"
(cd "$out"; sha256sum host.txt samples.csv cpu.csv bbench/samples.jsonl bbench/binaries.sha256 >manifest.sha256)
sh lab/threshold.sh "$out"
ln -s "$(basename "$out")" "$out/current"
mv -Tf "$out/current" build/plain
echo "Uncached receipts in build/plain"
