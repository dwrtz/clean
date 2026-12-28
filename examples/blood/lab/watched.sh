#!/bin/sh
# Executed under both directory watches by lab/index.sh.
set -eu
. lab/generation.sh
ns=$(( $(date +%s%N) - WATCH_START ))
out="$INDEX_JOB/results"
printf 'cgrep,tree+compiler,watch,%s,0,,\n' "$ns" >>"$out/setup.csv"
if test "${1:-}" = --smoke; then
    sh lab/run.sh --indexed --smoke
    echo "Indexed smoke passed"
    exit 0
fi

sh lab/run.sh --indexed
awk -f lab/summary.awk "$out/samples.csv"
sh bench.sh --indexed
PATH="$PWD/build/bin:$PATH" sh report.sh "$out/bbench"
(cd "$INDEX_JOB"; sha256sum --quiet -c inputs.sha256)
(
    cd build/corpus
    echo input,index_bytes,rows,slots
    printf 'tree,'
    generation tree 10000 2
    printf 'compiler,'
    generation compiler 2388 6
) >"$out/warm.csv"
cat "$out/warm.csv"
(cd "$out"; sha256sum setup.csv host.txt samples.csv warm.csv bbench/samples.jsonl bbench/binaries.sha256 >manifest.sha256)
ln -s "$(basename "$INDEX_JOB")/results" "$INDEX_JOB/current"
mv -Tf "$INDEX_JOB/current" build/indexed
echo "Repeat-search receipts in build/indexed"
