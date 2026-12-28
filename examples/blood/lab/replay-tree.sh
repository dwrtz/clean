#!/bin/sh
# Recompute each measurement from its own raw samples. Only combine
# evidence about a program when both runners used the same executable.
set -eu
export LC_ALL=C
for dir do
    (cd "$dir"; sha256sum --quiet -c manifest.sha256)
    echo "$dir"
    awk '
        function check(file) {
            if (!(file in measured) || other[file] != measured[file]) exit 1
        }
        FILENAME == ARGV[1] { if (length($1) == 64) measured[$2]=$1; next }
        FILENAME == ARGV[2] { other[$2]=$1; next }
        { pair[$2]=$1 }
        END {
            check("cgrep"); check("cjq"); check("upstream/bgrep"); check("upstream/bjq")
            check("bin/rg"); check("bin/jq")
            if (pair["previous"] != measured["before/cgrep"] ||
                pair["candidate"] != measured["cgrep"]) exit 1
        }
    ' "$dir/host.txt" "$dir/bbench/binaries.sha256" "$dir/binaries.sha256"
    build/tune-replay report tree holdout <"$dir/pairs.csv"
    build/measure --report <"$dir/samples.csv"
    awk -f lab/summary.awk "$dir/samples.csv"
    sh report.sh "$dir/bbench"
done
