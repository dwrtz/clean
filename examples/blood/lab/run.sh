#!/bin/sh
set -eu
export LC_ALL=C BGREP_NO_CACHE=1
unset RIPGREP_CONFIG_PATH BGREP_CONFIG_PATH BGREP_CACHE
export LD_LIBRARY_PATH="$PWD/build/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
export PIN_CPU=${PIN_CPU:-2}
smoke=0
case "${1:-}" in
    --indexed)
        shift
        if test "${1:-}" = --smoke; then smoke=1; fi
        unset BGREP_NO_CACHE
        export BGREP_CACHE_DIR="${INDEX_JOB:?run lab/index.sh}/blood"
        out="$INDEX_JOB/results"
        set -- --index-dir "$INDEX_JOB/data" "$@"
        ;;
    '') out="$PWD/build/measurements" ;;
    *) exit 2 ;;
esac
mkdir -p "$out"
if test -n "${COMPARE_BEFORE:-}"; then
    # Let an agent compare a saved build with the current one without
    # overwriting build/before or changing the timing commands.
    saved=$(realpath "$COMPARE_BEFORE")
    dir=$(mktemp -d "$PWD/build/compare.XXXXXXXX")
    trap 'rm -rf "$dir"' EXIT
    mkdir "$dir/before"
    for tool in cgrep cjq; do cp "$saved/$tool" "$dir/before/$tool"; done
    for part in bin upstream corpus independent measure cgrep cjq; do
        ln -s "$PWD/build/$part" "$dir/$part"
    done
    cd "$dir"
else
    cd build
fi
load() {
    if test "$(uname -s)" = Darwin; then uptime | sed 's/.*load averages: //'
    else cut -d' ' -f1-3 /proc/loadavg; fi
}
{
    uname -smr
    if test "$(uname -s)" = Darwin; then
        echo 'Apple Silicon, no CPU affinity'
    else
        grep -m1 'model name' /proc/cpuinfo
        grep '^Cpus_allowed_list' /proc/self/status
        echo "Single-threaded child CPU $PIN_CPU"
    fi
    if test "${1:-}" = --index-dir; then
        echo "Grep runs use unindexed before, --index after (trees also --watched), --cache Blood (directory cache)"
    fi
    "${HOST_CC:-gcc}" --version | head -n1
    for tool in upstream/bgrep upstream/bjq bin/rg bin/jq; do
        "./$tool" --version | head -n1
    done
    sha256sum before/cgrep before/cjq cgrep cjq upstream/bgrep upstream/bjq bin/rg bin/jq measure
    echo "Initial load $(load)"
} >"$out"/host.txt.tmp
./measure "$@" > "$out"/samples.csv.tmp
echo "Final load $(load)" >>"$out"/host.txt.tmp
if test "$smoke" = 1; then exit 0; fi
./measure --report < "$out"/samples.csv.tmp
mv "$out"/host.txt.tmp "$out"/host.txt
mv "$out"/samples.csv.tmp "$out"/samples.csv
