#!/bin/sh
# Compare two specific builds. The verdict is advisory, never a ref update.
set -eu
export LC_ALL=C
unset RIPGREP_CONFIG_PATH
suite=${1:-tree}
case "$suite" in tree|cgrep|stream) ;; *) exit 2 ;; esac
base=$(realpath "${COMPARE_BEFORE:?Set COMPARE_BEFORE to the directory containing the previous build}/cgrep")
test -x "$base"
ref=$(realpath "$(command -v "${RG:-rg}")")
cd build
job=$(mktemp -d "$PWD/tree-check.XXXXXXXX")
mkdir "$job/oracle"
cp "$base" "$job/previous"
cp cgrep "$job/candidate"
(cd "$job"; sha256sum previous candidate >binaries.sha256)
./tune-loop oracle "$suite" holdout "$ref" "$job/oracle"
{
    uname -smr
    grep -m1 'model name' /proc/cpuinfo
    grep '^Cpus_allowed_list' /proc/self/status
    if test "$suite" != tree; then echo "Single-threaded child CPU ${PIN_CPU:-2}"; fi
    echo "Holdout $suite"
    sha256sum tune-loop
} >"$job/host.txt"
sh ../lab/cpu.sh start >"$job/cpu.csv"
./tune-loop sample "$suite" holdout "$job/oracle" "$job/previous" "$job/candidate" >"$job/pairs.csv"
sh ../lab/cpu.sh sample >>"$job/cpu.csv"
(cd "$job"; sha256sum --quiet -c binaries.sha256)
./tune-loop report "$suite" holdout <"$job/pairs.csv"
sh ../lab/cpu.sh report "$job"
echo "Evidence in $job"
