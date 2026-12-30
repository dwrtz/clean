#!/bin/sh
# Count handoffs in a temporary instrumented build, outside all timed runs.
# Requires a verified snapshot and the fixture from lab/walk.sh --skew.
set -eu
export LC_ALL=C
unset RIPGREP_CONFIG_PATH
cd build
test -d walk/skew/full
job=$(mktemp -d handoffs.XXXXXXXX)
trap 'rm -rf "$job"' EXIT
cp verified/source/cgrep.c verified/source/g3.c verified/source/index.h verified/source/short.h verified/source/short_scalar.h "$job"
# All counter changes occur under the scheduler mutex.
sed '
/^struct tree_pending {/a\    size_t publications,offered,claims,stolen;
/best->hi-=n;/a\    ++q->claims; q->stolen+=n;
/q->offers\[q->active++\]=\&o;/a\        ++q->publications; q->offered+=count;
/pthread_cond_destroy(&pending.ready);/a\    fprintf(stderr,"%zu,%zu,%zu,%zu\\n",pending.publications,pending.offered,pending.claims,pending.stolen);
' verified/source/tree.h >"$job/tree.h"
"${HOST_CC:-gcc}" -O3 -std=c17 -Wall -Wextra -Werror -march=x86-64-v3 -pthread \
    -Iverified "$job/g3.c" -o "$job/probe"
echo 'workload,round,publications,offered,claims,stolen' >"$job/samples"
run() {
    label=$1
    shift
    bin/rg "$@" >"$job/ref"
    sort "$job/ref" >"$job/expected"
    for i in $(seq 0 8); do
        "$job/probe" --strict-fast "$@" >"$job/out" 2>"$job/row"
        sort "$job/out" >"$job/got"
        cmp "$job/expected" "$job/got"
        printf '%s,%s,' "$label" "$i" >>"$job/samples"
        cat "$job/row" >>"$job/samples"
    done
}
run compiler -n 'pub fn' corpus/compiler
run rare -n VM_MAX_BYTES corpus/compiler
run tiny_files -c NEEDLE_A corpus/tree
run mixed_count -c NEEDLE_A corpus
run mixed_lines -n Lineage corpus
run skew_count -c NEEDLE_A walk/skew
run skew_lines -n Lineage walk/skew
awk -F, 'NR>1 && (NF!=6 || $3*5>$4 || $5>$6 || $6>4*$5 || $6>$4) {exit 1}
         END {if (NR!=64) exit 1}' "$job/samples"
mv "$job/samples" walk/handoffs.csv
