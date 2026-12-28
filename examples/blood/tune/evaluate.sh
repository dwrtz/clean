#!/bin/sh
# After the promotion decision, evaluate the installed pair against that
# run's actual starting binaries, Blood from source and stock rg/jq.
set -eu
export LC_ALL=C BGREP_NO_CACHE=1 PIN_CPU=${PIN_CPU:-2}
unset RIPGREP_CONFIG_PATH BGREP_CONFIG_PATH BGREP_CACHE
export LD_LIBRARY_PATH="$PWD/build/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
test -x build/tuned/cgrep && test -x build/tuned/cjq || {
    echo 'Run make tune first' >&2; exit 2
}
job=$(dirname "$(realpath build/tuned)")
(cd "$job"; sha256sum -c --quiet results/binaries.sha256)
dir=$(mktemp -d "$job/eval.XXXXXXXX")
echo "Evaluation directory $dir"
mkdir "$dir/before"
for path in bin lib corpus independent upstream measure; do
    ln -s "$PWD/build/$path" "$dir/$path"
done
for tool in cgrep cjq; do
    cp "$job/$tool-base" "$dir/before/$tool"
    cp "$job/best/$tool" "$dir/$tool"
done
(
    cd "$dir"
    sha256sum before/cgrep before/cjq cgrep cjq upstream/bgrep upstream/bjq bin/rg bin/jq measure >evaluation.sha256
    ./measure >evaluation.csv
    ./measure --report <evaluation.csv
)
awk -f lab/summary.awk "$dir/evaluation.csv"
