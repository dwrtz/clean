#!/bin/sh
# Tie the untimed native-code audit to actual timed executables and
# summarize the official per-workload verdicts without rounding ratios.
set -eu
export LC_ALL=C
run=$1 audit=$2
job=$(mktemp -d build/replay.XXXXXXXX)
trap 'rm -rf "$job"' EXIT
(cd "$audit"; sha256sum --strict --quiet -c manifest.sha256)
sh lab/threshold.sh "$run" >"$job/score"
awk '
    NR==FNR { if ($2=="cgrep" || $2=="cjq") measured[$2]=$1; next }
    length($1)==64 {if ($2 in hash) exit 1; hash[$2]=$1}
    END {
        for (name in measured) {
            h=measured[name]; mutation=hash[name ".mutant"]
            if (hash[name ".checked"]!=h || hash[name ".original"]!=h ||
                length(mutation)!=64 || mutation==h) exit 1
            print name, "original and checked builds match measured executable",h
            ++n
        }
        if (n!=2) exit 1
    }' "$run/host.txt" "$audit/equivalence.txt"
awk -F, 'NR>1 && !seen[$1]++ {print "process," $1}' "$run/samples.csv" >"$job/ids"
jq -r '"bbench," + .id' "$run/bbench/samples.jsonl" >>"$job/ids"
awk '
    FILENAME==ARGV[1] {id[FNR+1]=$0; next}
    FILENAME==ARGV[2] {
        if (FNR==1) {
            if ($0!="suite,workload,cl_service,cl_ms,cl_ge,cl_decimal") exit 1
            next
        }
        if (split($0,a,",")!=6 || id[FNR]!=a[1] "," a[2]) exit 1
        key=a[1] "," a[2]
        if (key in calls) exit 1
        for (i=3;i<=6;i++) {
            if (a[i]!~/^[0-9]+$/) exit 1
            calls[key]+=a[i]
        }
        ++rows
        next
    }
    $1=="lab" && $3=="at" {suite="process"; print; ++summaries; next}
    $1=="bbench" && $3=="at" {suite="bbench"; print; ++summaries; next}
    $1=="MISS" {
        key=suite "," $2
        if (!(key in calls)) exit 1
        ++miss
        zero+=calls[key]==0
        print "  " $2, $3, calls[key], "predicate evaluations"
    }
    END {
        if (summaries!=2 || rows!=32) exit 1
        printf "%d/%d below-target rows bypassed all four predicates\n",zero,miss
    }' "$job/ids" "$audit/trace.csv" "$job/score"
