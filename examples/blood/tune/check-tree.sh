#!/bin/sh
# Compare two specific builds. The verdict is advisory, never a ref update.
set -eu
export LC_ALL=C
unset RIPGREP_CONFIG_PATH
base=$(realpath "${COMPARE_BEFORE:?Set COMPARE_BEFORE to the directory containing the previous build}/cgrep")
test -x "$base"
ref=$(realpath "$(command -v "${RG:-rg}")")
cd build
job=$(mktemp -d "$PWD/tree-check.XXXXXXXX")
mkdir "$job/oracle"
cp "$base" "$job/previous"
cp cgrep "$job/candidate"
(cd "$job"; sha256sum previous candidate >binaries.sha256)
./tune-loop oracle tree holdout "$ref" "$job/oracle"
./tune-loop sample tree holdout "$job/oracle" "$job/previous" "$job/candidate" >"$job/pairs.csv"
(cd "$job"; sha256sum --quiet -c binaries.sha256)
./tune-loop report tree holdout <"$job/pairs.csv"
echo "Evidence in $job"
