#!/bin/sh
set -eu
export LC_ALL=C BGREP_NO_CACHE=1
unset RIPGREP_CONFIG_PATH BGREP_CONFIG_PATH BGREP_CACHE
export LD_LIBRARY_PATH="$PWD/build/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
export PIN_CPU=${PIN_CPU:-2}
cd build
mkdir -p measurements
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
