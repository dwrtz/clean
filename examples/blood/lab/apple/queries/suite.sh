#!/bin/sh
# Run from examples/blood. No indexes or materialized directory listings.
set -eu
job=$(realpath "$1")
case "$2" in
    main-port) before=build/before/cgrep ;;
    m4) before=build/m4/cgrep ;;
    *) exit 2 ;;
esac
test -s "$job/result.json"
lab=lab/apple/queries
python3 -B "$lab/query_evidence.py" audit "$job"
dest="$job/$2"
mkdir "$dest"
mkdir "$dest/lab" "$dest/build" "$dest/build/before"
cp lab/plain.sh lab/run.sh lab/threshold.sh "$dest/lab/"
cp bench.sh collect.sh report.jq report.sh outputs.sha256 "$dest/"
cp "$before" build/cjq "$dest/build/before/"
cp "$job/final/build/cgrep" "$job/final/build/cjq" build/measure "$dest/build/"
cp -cR build/corpus build/independent "$dest/build/"
for name in bin upstream; do ln -s "$PWD/build/$name" "$dest/build/$name"; done
(
    cd "$dest"
    export CC=clang HOST_CC=clang BBENCH=build/upstream/bbench
    unset COMPARE_BEFORE
    sh lab/plain.sh
    sh bench.sh --with-main
)
python3 -B "$lab/query_evidence.py" audit "$job"
