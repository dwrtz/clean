#!/bin/sh
set -eu
export LC_ALL=C BGREP_NO_CACHE=1
unset RIPGREP_CONFIG_PATH BGREP_CONFIG_PATH BGREP_CACHE
export LD_LIBRARY_PATH="$PWD/build/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
export PIN_CPU=${PIN_CPU:-2}
mkdir -p build/measurements
if test -n "${COMPARE_BEFORE:-}"; then
    # Let an agent compare a saved build with the current one without
    # overwriting build/before or changing the timing commands.
    saved=$(realpath "$COMPARE_BEFORE")
    dir=$(mktemp -d "$PWD/build/compare.XXXXXXXX")
    trap 'rm -rf "$dir"' EXIT
    mkdir "$dir/before"
    for tool in cgrep cjq; do cp "$saved/$tool" "$dir/before/$tool"; done
    for part in bin upstream corpus independent measure measurements cgrep cjq; do
        ln -s "$PWD/build/$part" "$dir/$part"
    done
    cd "$dir"
else
    cd build
fi
{
    uname -smr
    grep -m1 'model name' /proc/cpuinfo
    grep '^Cpus_allowed_list' /proc/self/status
    echo "Single-threaded child CPU $PIN_CPU"
    "${HOST_CC:-gcc}" --version | head -n1
    for tool in upstream/bgrep upstream/bjq bin/rg bin/jq; do
        "./$tool" --version | head -n1
    done
    sha256sum before/cgrep before/cjq cgrep cjq upstream/bgrep upstream/bjq bin/rg bin/jq measure
    echo "Initial load $(cut -d' ' -f1-3 /proc/loadavg)"
} >measurements/host.txt.tmp
./measure > measurements/samples.csv.tmp
echo "Final load $(cut -d' ' -f1-3 /proc/loadavg)" >>measurements/host.txt.tmp
./measure --report < measurements/samples.csv.tmp
mv measurements/host.txt.tmp measurements/host.txt
mv measurements/samples.csv.tmp measurements/samples.csv
