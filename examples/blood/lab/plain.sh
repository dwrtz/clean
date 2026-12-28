#!/bin/sh
# Run the two uncached suites back-to-back and retain a matched pair.
set -eu
export RIVALS=source
out=$(mktemp -d "$PWD/build/plain.XXXXXXXX")
mkdir "$out/bbench"
# On shared Linux VMs, elapsed time includes periods for which the
# hypervisor did not schedule a vCPU. Keep the raw counters for context.
echo 'stage,cpu,total_ticks,steal_ticks' >"$out/cpu.csv"
account() {
    awk -v stage="$1" '$1 ~ /^cpu[0-9]*$/ {
        total=0
        for (i=2;i<=9;i++) total+=$i
        printf "%s,%s,%.0f,%.0f\n",stage,$1,total,$9
    }' /proc/stat >>"$out/cpu.csv"
}
account start
sh lab/run.sh
account process
cp build/measurements/host.txt build/measurements/samples.csv "$out/"
sh bench.sh --source
account bbench
cp build/results/source/binaries.sha256 build/results/source/samples.jsonl "$out/bbench/"
(cd "$out"; sha256sum host.txt samples.csv cpu.csv bbench/samples.jsonl bbench/binaries.sha256 >manifest.sha256)
sh lab/threshold.sh "$out"
ln -s "$(basename "$out")" "$out/current"
mv -Tf "$out/current" build/plain
echo "Uncached receipts in build/plain"
