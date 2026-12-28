#!/bin/sh
# Recompute both shortlists, both finalists and both decisions from raw pairs.
set -eu
export LC_ALL=C
. tune/rank.sh
res=$1
runner=./build/tune-replay
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
(cd "$res"; sha256sum --quiet -c manifest.sha256)
score() {
    for id in $2; do
        stats=$("$runner" judge "$tool" "$1" <"$res/$tool.$1.$id.csv")
        echo "$id $stats" >>"$tmp/$tool.$1.scores"
    done
    cmp "$tmp/$tool.$1.scores" "$res/$tool.$1.scores"
}
TUNE_SET=$(awk '$1 == "TUNE_SET" { print $2 }' "$res/host.txt")
export TUNE_SET=${TUNE_SET:-initial}
case "$TUNE_SET" in initial|latest) ;; *) exit 2 ;; esac
for tool in cgrep cjq; do
    score screen "$(recipes "$tool")"
    shortlist=$(rank "$tmp/$tool.screen.scores" 2)
    score race "$shortlist"
    id=$(rank "$tmp/$tool.race.scores" 1)
    echo "$tool $id" >>"$tmp/frozen"
done
cmp "$tmp/frozen" "$res/frozen"
while read -r tool id; do
    stats=$("$runner" judge "$tool" holdout <"$res/$tool.holdout.csv")
    echo "$tool $id $stats" >>"$tmp/verdict"
    echo "$tool $id   base ms  trial ms    wall      CPU   wins"
    "$runner" report "$tool" holdout <"$res/$tool.holdout.csv"
done <"$tmp/frozen"
cmp "$tmp/verdict" "$res/verdict"
