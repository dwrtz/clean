#!/bin/sh
# One fixed pair of executables, unindexed searches. Store the complete
# comparison in a new directory so subsequent tests cannot replace it.
set -eu
export LC_ALL=C
: "${COMPARE_BEFORE:?set COMPARE_BEFORE to the previous build directory}"
export PIN_CPU=${PIN_CPU:-2}
out=$(mktemp -d build/stream.XXXXXXXX)
sh lab/plain.sh
cp -r build/plain/bbench "$out"
cp build/plain/host.txt build/plain/samples.csv build/plain/cpu.csv "$out"
holdouts() {
    for suite in cgrep stream tree; do
        sh tune/check-tree.sh "$suite" >"$out/holdout.log"
        cat "$out/holdout.log"
        job=$(sed -n 's/^Evidence in //p' "$out/holdout.log")
        test -n "$job"
        mkdir "$1/$suite"
        for file in host.txt binaries.sha256 cpu.csv pairs.csv; do
            cp "$job/$file" "$1/$suite"
        done
        cmp "$out/cgrep/binaries.sha256" "$1/$suite/binaries.sha256"
    done
}
holdouts "$out"
sh lab/diagnose.sh >"$out/controls.log"
cat "$out/controls.log"
job=$(sed -n 's/^Evidence in //p' "$out/controls.log")
test -n "$job"
cp "$job/read.csv" "$job/counts.csv" "$job/controls.csv" "$job/tools.sha256" "$out"
# Replications change only the CPU of single-worker commands.
for pin in ${REPEAT_CPUS:-}; do
    case "$pin" in *[!0-9]*) exit 2 ;; esac
    mkdir -p "$out/repeat/$pin"
    export PIN_CPU=$pin
    holdouts "$out/repeat/$pin"
done
rm "$out/holdout.log" "$out/controls.log"
(
    cd "$out"
    sha256sum host.txt samples.csv cpu.csv bbench/samples.jsonl bbench/binaries.sha256 \
        */pairs.csv */host.txt */cpu.csv cgrep/binaries.sha256 stream/binaries.sha256 tree/binaries.sha256 \
        tools.sha256 read.csv counts.csv controls.csv >manifest.sha256
    if test -d repeat; then sha256sum repeat/*/*/* >>manifest.sha256; fi
)
echo "Evidence in $out"
