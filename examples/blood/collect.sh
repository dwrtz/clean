#!/bin/sh
# Compact bbench's output while keeping every wall-time sample in execution order.
# Run in build/ after a complete suite. No timing is collected by this script.
set -eu
variant=$1
dir=results/$variant
case "$variant" in
    release) bin=bin ;;
    source|confirm) bin=upstream ;;
    *) exit 2 ;;
esac
sha256sum cgrep cjq "$bin/bgrep" "$bin/bjq" bin/rg bin/jq > "$dir/binaries.sha256"
sha256sum "$3" | awk '{print $1"  bbench"}' >> "$dir/binaries.sha256"
while read -r id output; do
    bin/jq -ce --arg id "$id" --arg output "$output" '
        .config.runs as $runs |
        if (.parity_checked and .parity_ok and (.results|length)==3 and
            all(.results[]; .parity.matches_baseline and (.disqualified|not) and
                (.samples|length)==$runs and all(.samples[]; .exit_code==0))) then
            {id:$id, output:$output, version, host, config, publication_tier, tier_reasons,
             parity:.results[0].parity | {digest,parity_hash,stdout_bytes,sorted,exit_code},
             results:[.results[] | {name, command, speedup, median_s:.stats.median_s,
                                    wall_ns:[.samples[] | .wall_ns], seq:[.samples[] | .seq]}]}
        else error("incomplete or disqualified result") end' "$dir/$id.json"
done < "$2" > "$dir/samples.tmp"
mv "$dir/samples.tmp" "$dir/samples.jsonl"
