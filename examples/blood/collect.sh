#!/bin/sh
# Compact bbench's output while keeping every wall-time sample in execution order.
# Run in build/ after a complete suite. No timing is collected by this script.
set -eu
variant=$1
index_root=
tools=3
dir=results/$variant
case "$variant" in
    release) bin=bin ;;
    indexed) bin=upstream; index_root=${INDEX_JOB:?run lab/index.sh}; dir=$index_root/results/bbench ;;
    source|confirm) bin=upstream ;;
    with-main) bin=upstream; tools=4 ;;
    *) exit 2 ;;
esac
sha256sum cgrep cjq "$bin/bgrep" "$bin/bjq" bin/rg bin/jq > "$dir/binaries.sha256"
sha256sum "$3" | awk '{print $1"  bbench"}' >> "$dir/binaries.sha256"
if test "$tools" = 4; then sha256sum before/cgrep before/cjq >> "$dir/binaries.sha256"; fi
while read -r id output; do
    bin/jq -ce --argjson tools "$tools" --arg index_root "$index_root" --arg id "$id" --arg output "$output" '
        .config.runs as $runs |
        if (.parity_checked and .parity_ok and (.results|length)==$tools and
            all(.results[]; .parity.matches_baseline and (.disqualified|not) and
                (.samples|length)==$runs and all(.samples[]; .exit_code==0))) then
            {id:$id, output:$output, version, host, config, publication_tier, tier_reasons,
             parity:.results[0].parity | {digest,parity_hash,stdout_bytes,sorted,exit_code},
             results:[.results[] | {name, command:(.command | if $index_root == "" then . else split($index_root) | join("$INDEX_JOB") end),
                                    speedup, median_s:.stats.median_s,
                                    wall_ns:[.samples[] | .wall_ns], seq:[.samples[] | .seq]}]}
        else error("incomplete or disqualified result") end' "$dir/$id.json"
done < "$2" > "$dir/samples.tmp"
mv "$dir/samples.tmp" "$dir/samples.jsonl"
