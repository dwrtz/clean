#!/bin/sh
set -eu
for dir do
    case "$dir" in
        */confirm) rows=2 ;;
        build/results/*) rows=0 ;;
        *) rows=12 ;;
    esac
    echo "$dir (medians in ms)"
    printf 'Workload\tBlood\tCLean\trg/jq\tvs Blood\tvs rg/jq\tbbench vs Blood\n'
    jq -r -f report.jq "$dir/samples.jsonl"
    jq -r '[.parity.digest, .id] | join("  ")' "$dir/samples.jsonl" |
        awk -v rows="$rows" 'NR==FNR { expected[$2]=$1; next }
             !($2 in expected) || expected[$2]!=$1 || seen[$2]++ { exit 1 }
             END { if (!seen["grep_regex"] || !seen["jq_array"] || (rows && length(seen)!=rows) ||\
                      (!rows && length(seen)!=8 && length(seen)!=12)) exit 1 }' outputs.sha256 -
done
