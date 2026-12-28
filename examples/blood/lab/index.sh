#!/bin/sh
# Independent repeat-search experiment. Both runners reuse this job's
# indexes. Never populate the normal, uncached results directories.
set -eu
case "${1:-}" in ''|--prepare|--smoke) ;; *) exit 2 ;; esac
export LC_ALL=C
export LD_LIBRARY_PATH="$PWD/build/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
unset BGREP_NO_CACHE BGREP_CACHE BGREP_CONFIG_PATH RIPGREP_CONFIG_PATH
INDEX_JOB=$(mktemp -d "$PWD/build/index.XXXXXXXX")
export INDEX_JOB BGREP_CACHE_DIR="$INDEX_JOB/blood"
export COMPARE_BEFORE=${COMPARE_BEFORE:-"$PWD/build"}
export BBENCH=${BBENCH:-"$PWD/build/upstream/bbench"}
out="$INDEX_JOB/results"
mkdir "$INDEX_JOB/data" "$BGREP_CACHE_DIR" "$out"
echo "Index job $INDEX_JOB"

# bgrep v2 names the generation after the root device and inode. Verify
# the cache is populated for this root, including the learned query slots.
# A BGREP_NO_CACHE override or a silent cold fallback must not pass here.
. lab/generation.sh

# Each CLean initialization is a standalone build. Blood learns fragments
# while also executing a query, including output to an ordinary file.
# Log those distinct costs separately from the warm pipe/null comparisons.
prime() (
    id=$1 root=$2 rows=$3 slots=$4
    shift 4
    cd build/corpus
    start=$(date +%s%N)
    ../upstream/bgrep --cache "$@" "$root" >"$INDEX_JOB/first"
    ns=$(( $(date +%s%N) - start ))
    hash=$(awk -v id="$id" '$2 == id {print $1}' ../../outputs.sha256)
    sort "$INDEX_JOB/first" > "$INDEX_JOB/sorted"
    printf '%s  %s\n' "$hash" "$INDEX_JOB/sorted" | sha256sum --quiet -c -
    stats=$(generation "$root" "$rows" "$slots")
    printf 'bgrep,%s,%s,%s,%s\n' "$root" "$id" "$ns" "$stats" >>"$out/setup.csv"
)

# Source timestamps, including ctime, must precede the build second.
sleep 1
echo program,input,action,wall_ns,index_bytes,rows,slots >"$out/setup.csv"
for path in independent/Packages independent/edge.log corpus/log50m.txt corpus/tree corpus/compiler; do
    file=$INDEX_JOB/data/${path##*/}.idx
    start=$(date +%s%N)
    build/cgrep --build-index "build/$path" "$file"
    ns=$(( $(date +%s%N) - start ))
    test -s "$file"
    printf 'cgrep,%s,build,%s,%s,,\n' "${path##*/}" "$ns" "$(stat -c %s "$file")" >>"$out/setup.csv"
done
prime tree tree 10000 2 -c NEEDLE_A
prime code compiler 2388 2 -n 'pub fn'
prime name compiler 2388 4 -n Lineage
prime rare compiler 2388 6 -n VM_MAX_BYTES
rm "$INDEX_JOB/first" "$INDEX_JOB/sorted"
cat "$out/setup.csv"
(cd "$INDEX_JOB"; sha256sum data/*.idx >inputs.sha256)
if test "${1:-}" = --prepare; then exit 0; fi
# Let the two notification queues live only for the command subtree.
# Include every watch and the complete initial metadata checks in setup.
export WATCH_START=$(date +%s%N)
exec build/cgrep --watch-index "$INDEX_JOB/data/tree.idx" build/corpus/tree -- \
    build/cgrep --watch-index "$INDEX_JOB/data/compiler.idx" build/corpus/compiler -- \
    sh lab/watched.sh "$@"
