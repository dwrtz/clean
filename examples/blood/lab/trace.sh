#!/bin/sh
# Count source-level predicate evaluations. Discard all timing data.
set -eu
export LC_ALL=C
root=$PWD
job=$(mktemp -d "$root/build/trace.XXXXXXXX")
trap 'rm -rf "$job"' EXIT
src=$(realpath build/verified)
(cd "$src/source" && sha256sum --quiet -c inputs.sha256)
for tool in cgrep cjq; do
    case "$tool" in
        cgrep) unit=Search; file=g ;;
        cjq) unit=Query; file=j ;;
    esac
    plan=$(awk -v tool="$tool" '$1 == tool {print substr($2, 1, 1)}' tune/defaults)
    mkdir "$job/$unit"
    {
        cat lab/trace.h
        sed -e '/^uint64_t cl_service(/s/{ return /{ RECORD(0); return /' \
            -e '/^uint64_t cl_ms(/s/{ return /{ RECORD(1); return /' \
            -e '/^uint64_t cl_ge(/s/{ return /{ RECORD(2); return /' \
            -e '/^uint64_t cl_decimal(/s/{ return /{ RECORD(3); return /' \
            "$src/$unit/checked.c"
    } >"$job/$unit/checked.c"
    test "$(grep -c '^uint64_t cl_.* RECORD(' "$job/$unit/checked.c")" = 2
    "${HOST_CC:-gcc}" -std=c17 -O3 -march=x86-64-v3 -Wall -Wextra -Werror \
        -I"$job" -I"$src" "$src/source/$file$plan.c" -pthread -o "$job/$tool"
done

cd build
./measure --check "$job/cgrep" "$job/cjq" 2>"$job/rows" || {
    cat "$job/rows" >&2
    exit 1
}
cd corpus
workload() {
    name=$1 kind=$2 mode=$4
    shift 4
    printf 'bbench,%s,' "$name" >>"$job/rows"
    "$job/c$kind" --strict-fast "$@" >"$job/out" 2>>"$job/rows"
    if test "$mode" != single; then sort -o "$job/out" "$job/out"; fi
    hash=$(awk -v id="$name" '$2 == id {print $1}' ../../outputs.sha256)
    printf '%s  %s\n' "$hash" "$job/out" | sha256sum --quiet -c -
}
variant=source
set -- --source
. ../../lab/bbench.sh
awk -F, '
    NF != 6 || seen[$1,$2]++ {bad=1}
    {for(i=3;i<=6;i++){if ($i !~ /^[0-9]+$/) bad=1; total[i]+=$i} rows[$1]++}
    END {
        for(i=3;i<=6;i++) if(!total[i]) bad=1
        exit bad || NR!=32 || rows["process"]!=20 || rows["bbench"]!=12
    }' "$job/rows" || { cat "$job/rows" >&2; exit 1; }
echo 'suite,workload,cl_service,cl_ms,cl_ge,cl_decimal' >"$job/trace.csv"
cat "$job/rows" >>"$job/trace.csv"
mv "$job/trace.csv" ../trace.csv
cat ../trace.csv
