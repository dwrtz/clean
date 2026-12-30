#!/bin/sh
# From examples/blood. Time a copy of a tree header with the original
# worker code, two warmups and nine recorded repetitions per command.
set -eu
export LC_ALL=C
unset RIPGREP_CONFIG_PATH
src=${1:-build/verified/source/tree.h}
pin=${PIN_CPU:-2}
rg=${RG:-build/bin/rg}
out=build/steal/profile
mkdir -p "$out"
job=$(mktemp -d "$out/run.XXXXXXXX")
trap 'rm -rf "$job"' EXIT
# Rewrite only calls, leaving the definitions and declarations alone.
sed '/^static /! {
 s/\<open(/MEASURE(OPEN,open,/g
 s/\<openat(/MEASURE(OPENAT,openat,/g
 s/\<close(/MEASURE(CLOSE,close,/g
 s/\<syscall(SYS_openat,/MEASURE(OPENAT,syscall,SYS_openat,/g
 s/\<syscall(SYS_read,/MEASURE(READ,syscall,SYS_read,/g
 s/\<syscall(SYS_close,/MEASURE(CLOSE,syscall,SYS_close,/g
 s/\<getdents64(/MEASURE(DENTS,getdents64,/g
 s/\<tree_scan(/MEASURE(SCAN,tree_scan,/g
 s/\<tree_emit(/MEASURE(FORMAT,tree_emit,/g
 s/\<tree_transfer(/MEASURE(TRANSFER,tree_transfer,/g
}' "$src" >"$job/profile-tree.h"
"${HOST_CC:-gcc}" -std=c17 -O3 -Wall -Wextra -Werror -march=x86-64-v3 -pthread \
    -I"$job" lab/profile.c -o "$job/probe"
printf '%s\n' 'workload,round,bytes,total_ns,open_calls,open_ns,openat_calls,openat_ns,read_calls,read_ns,close_calls,close_ns,getdents_calls,getdents_ns,scan_calls,scan_ns,format_calls,format_ns,transfer_calls,transfer_ns,other_ns' >"$job/profile.csv"
mkfifo "$job/pipe"
run() {
    label=$1
    shift
    "$rg" -j1 "$@" >"$job/ref"
    sort "$job/ref" >"$job/want"
    i=-2
    while test "$i" -lt 9; do
        cat "$job/pipe" >"$job/actual" &
        reader=$!
        rc=0
        taskset -c "$pin" "$job/probe" "$label" "$i" -j1 "$@" \
            >"$job/pipe" 2>"$job/row" || rc=$?
        wait "$reader"
        if test "$rc" -ne 0; then cat "$job/row" >&2; exit 1; fi
        sort "$job/actual" >"$job/got"
        cmp "$job/want" "$job/got"
        if test "$i" -ge 0; then cat "$job/row" >>"$job/profile.csv"; fi
        i=$((i+1))
    done
}
run compiler -n 'pub fn' build/corpus/compiler
run rare -n VM_MAX_BYTES build/corpus/compiler
run tiny_files -c NEEDLE_A build/corpus/tree
mv "$job/profile.csv" "$out/profile.csv"
echo "Instrumented single-worker timings on CPU $pin in $out/profile.csv"
