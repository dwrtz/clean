#!/bin/sh
# From examples/blood. Run the unchanged direct harnesses with the prior
# Apple production CLI in the "before" slot. Use a private, ordinary corpus.
set -eu
trial=$(realpath "$1")
before=$(realpath "${2:-build/cgrep}")
test -x "$trial" && test -x "$before" && test -x build/upstream/bbench
if cmp -s "$trial" "$before"; then
    echo "Identical cgrep builds. Use compact/review.py blood for the pre-dispatch control." >&2
    exit 2
fi
mkdir -p build
run=$(mktemp -d "$PWD/build/compare-adaptive.XXXXXXXX")
echo "Adaptive Blood results in $run"
mkdir -p "$run/lab" "$run/build/before"
cp lab/plain.sh lab/run.sh lab/threshold.sh "$run/lab/"
cp bench.sh collect.sh report.jq report.sh outputs.sha256 "$run/"
cp "$before" "$run/build/before/cgrep"
cp build/cjq "$run/build/before/"
cp "$trial" "$run/build/cgrep"
cp build/cjq build/measure "$run/build/"
cp -cR build/corpus build/independent "$run/build/"
for folder in bin upstream; do ln -s "$PWD/build/$folder" "$run/build/$folder"; done
cd "$run"
export CC=clang HOST_CC=clang BBENCH=build/upstream/bbench
unset COMPARE_BEFORE
sh lab/plain.sh
sh bench.sh --with-main
