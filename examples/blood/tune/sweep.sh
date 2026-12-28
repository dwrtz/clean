#!/bin/sh
# Compile and validate before timing. Never rank a recipe on holdout.
set -eu
export LC_ALL=C PIN_CPU=${PIN_CPU:-2}
unset RIPGREP_CONFIG_PATH
. tune/rank.sh
export TUNE_SET=${TUNE_SET:-latest}
case "$TUNE_SET" in initial|latest) ;; *) exit 2 ;; esac
root=$PWD
job=$(mktemp -d "$root/build/loop.XXXXXXXX")
echo "Working directory $job"
res=$job/results
mkdir "$job/oracle" "$res" "$job/best"
loop() { (cd build && ./tune-loop "$@"); }

rg=$(realpath "$(command -v "${RG:-rg}")")
jq=$(realpath "$(command -v "${JQ:-jq}")")
oracle() {
    loop oracle cgrep "$1" "$rg" "$job/oracle"
    loop oracle cjq "$1" "$jq" "$job/oracle"
}

snapshot() {
    (cd build/verified/source; sha256sum --quiet -c ../../inputs.sha256)
    for f in *.lean *.c tree.h index.h; do
        test "$f" = corpus.c || cmp "$f" "build/verified/source/$f"
    done
}
snapshot
case "${TUNE_BASE:-default}" in
    previous) sh tune/incumbent.sh "$job" ;;
    default) for tool in cgrep cjq; do cp "build/$tool" "$job/$tool-base"; done ;;
    *) echo 'Use TUNE_BASE=default or previous' >&2; exit 2 ;;
esac
{
    echo "TUNE_SET $TUNE_SET"
    echo "baseline ${TUNE_BASE:-default}"
    echo "PIN_CPU $PIN_CPU"
    uname -smr
    grep -m1 '^model name' /proc/cpuinfo
    grep '^Cpus_allowed_list' /proc/self/status
    "${HOST_CC:-gcc}" --version | head -1
    "$rg" --version | head -1
    "$jq" --version
    sha256sum build/verified/../inputs.sha256 tune/workloads.h tune/inputs.sha256 corpus.sha256
} >"$res/host.txt"
oracle screen

# Run the small edge case suites on each instrumented source configuration.
# Each timed binary is separately checked on every invocation.
compile_tool() (
    tool=$1
    for n in $(plans "$tool"); do
        sh tune/build.sh "$tool" "$n-san" "$job/$tool-san"
        (cd "$job"; sh "$root/test-${tool#c}.sh" "$job/$tool-san")
        for mode in o3 unroll pgo; do
            sh tune/build.sh "$tool" "$n-$mode" "$job/$tool-$n-$mode"
        done
    done
)
compile_tool cgrep & grep_pid=$!
compile_tool cjq & jq_pid=$!
failed=0
wait "$grep_pid" || failed=1
wait "$jq_pid" || failed=1
test "$failed" = 0
(cd "$job"; sha256sum c*-base c*-[0-7]-* >results/binaries.sha256)

race() {
    for id in $2; do
        file=$res/$tool.$1.$id.csv
        loop sample "$tool" "$1" "$job/oracle" "$job/$tool-base" "$job/$tool-$id" >"$file"
        score=$(loop judge "$tool" "$1" <"$file")
        echo "$tool $1 $id $score"
        echo "$id $score" >>"$res/$tool.$1.scores"
    done
}
for tool in cgrep cjq; do
    race screen "$(recipes "$tool")"
    shortlist=$(rank "$res/$tool.screen.scores" 2)
    race race "$shortlist"
    id=$(rank "$res/$tool.race.scores" 1)
    echo "$tool $id" >>"$res/frozen"
    sh "test-${tool#c}.sh" "$job/$tool-$id"
    if test "$tool" = cgrep; then sh test-tree.sh "$job/$tool-$id"; fi
done
(cd "$job"; sha256sum --quiet -c results/binaries.sha256)
cat "$res/frozen"
sh tune/data.sh holdout
if test "$TUNE_SET" = latest; then sh tune/data.sh validation; fi
oracle holdout
while read -r tool id; do
    file=$res/$tool.holdout.csv
    loop sample "$tool" holdout "$job/oracle" "$job/$tool-base" "$job/$tool-$id" >"$file"
    score=$(loop judge "$tool" holdout <"$file")
    echo "$tool $id $score" >>"$res/verdict"
    echo "$tool $id   base ms  trial ms    wall      CPU   wins"
    loop report "$tool" holdout <"$file"
    case "$score" in
        *" PROMOTE") pick=$id ;;
        *" KEEP") pick=base ;;
        *) exit 1 ;;
    esac
    cp "$job/$tool-$pick" "$job/best/$tool"
done <"$res/frozen"
snapshot
(cd "$job"; sha256sum --quiet -c results/binaries.sha256)
(cd "$job/oracle"; sha256sum *.stdout >../results/oracles.sha256)
(cd "$res"; sha256sum *.csv *.scores host.txt binaries.sha256 oracles.sha256 frozen verdict >manifest.sha256)
ln -s "$(basename "$job")/best" "$job/active"
mv -Tf "$job/active" build/tuned
echo "Installed build/tuned/{cgrep,cjq}. Results in $res"
