#!/bin/sh
# Run the two uncached suites back-to-back and retain a matched pair.
set -eu
export RIVALS=source
out=$(mktemp -d "$PWD/build/plain.XXXXXXXX")
mkdir "$out/bbench"
if test -r /proc/stat; then sh lab/cpu.sh start >"$out/cpu.csv"; fi
sh lab/run.sh
if test -r /proc/stat; then sh lab/cpu.sh process >>"$out/cpu.csv"; fi
sh bench.sh --source
if test -r /proc/stat; then sh lab/cpu.sh bbench >>"$out/cpu.csv"; fi
cp build/measurements/host.txt build/measurements/samples.csv "$out/"
cp build/results/source/binaries.sha256 build/results/source/samples.jsonl "$out/bbench/"
(cd "$out"; cpu=; if test -f cpu.csv; then cpu=cpu.csv; fi; sha256sum host.txt samples.csv $cpu bbench/samples.jsonl bbench/binaries.sha256 >manifest.sha256)
sh lab/threshold.sh "$out"
ln -s "$(basename "$out")" "$out/current"
if test "$(uname -s)" = Darwin; then mv -hf "$out/current" build/plain
else mv -Tf "$out/current" build/plain; fi
echo "Uncached receipts in build/plain"
