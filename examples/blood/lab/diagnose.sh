#!/bin/sh
# Supplement the unchanged one-off comparison with I/O controls and
# unpinned counts. Never write into the official challenge archive.
set -eu
export LC_ALL=C BGREP_NO_CACHE=1
unset BGREP_CACHE BGREP_CONFIG_PATH RIPGREP_CONFIG_PATH
base=$(realpath "${COMPARE_BEFORE:?set COMPARE_BEFORE to the previous build}/cgrep")
test -x "$base"
export LD_LIBRARY_PATH="$PWD/build/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
cd build
job=$(mktemp -d "$PWD/diagnostic.XXXXXXXX")
cp "$base" "$job/previous"
(
    cd "$job"
    sha256sum previous ../counts ../read ../cgrep ../upstream/bgrep ../bin/rg ../controls >tools.sha256
)
./read >"$job/read.csv"
./counts "$job/previous" >"$job/counts.csv"
./controls >"$job/controls.csv"
(cd "$job"; sha256sum --quiet -c tools.sha256)
awk -f ../lab/diagnose.awk "$job/read.csv" "$job/counts.csv" "$job/controls.csv"
echo "Evidence in $job"
