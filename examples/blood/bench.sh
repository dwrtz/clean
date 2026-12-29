#!/bin/sh
# Keep the pipe reader free to run on another CPU, as in the v0.0.17 commands.
set -eu
runner=$(command -v "${BBENCH:-bbench}") || {
    echo 'Set BBENCH to the bbench executable (see README.md).' >&2
    exit 2
}
runner=$(realpath "$runner")
export LD_LIBRARY_PATH="$PWD/build/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
export LC_ALL=C BGREP_NO_CACHE=1
unset RIPGREP_CONFIG_PATH BGREP_CONFIG_PATH BGREP_CACHE
variant=${RIVALS:-release}
runs=10
if test "${1-}" = --confirm; then variant=confirm; runs=30; fi
if test "${1-}" = --indexed; then variant=indexed; fi
if test "${1-}" = --with-main; then variant=with-main; fi
case "$variant" in
    release) bin=../bin ;;
    source|confirm|with-main) bin=../upstream ;;
    indexed)
        unset BGREP_NO_CACHE
        export BGREP_CACHE_DIR="${INDEX_JOB:?run lab/index.sh}/blood"
        bin=../upstream
        ;;
    *) echo 'RIVALS must be release or source' >&2; exit 2 ;;
esac
cpu=${PIN_CPU:-2}
affinity=
if test "$(uname -s)" = Linux; then
    taskset -c "$cpu" true
    affinity="taskset -c $cpu "
fi
tmp=$(mktemp -d "$PWD/build/bench.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
results="../results/$variant"
if test "$variant" = indexed; then
    results=$INDEX_JOB/results/bbench
    mkdir -p "$results"
else
    mkdir -p "build/results/$variant"
fi
cd build/corpus

workload() {
    name=$1 kind=$2 output=$3 mode=$4
    shift 4
    case "$kind" in
        grep) blood=bgrep ours=cgrep stock=rg ;;
        jq)   blood=bjq   ours=cjq   stock=jq ;;
    esac
    pin=$affinity
    sorted=
    case "$mode" in
        tree) pin=; sorted=--verify-sort ;;
        source) sorted=--verify-sort ;;
    esac
    printf '\n%s (%s)\n' "$name" "$output"
    cache= index=
    if test "$variant" = indexed && test "$kind" = grep; then
        # The last operand in every grep task is the input basename.
        for input do :; done
        path="$INDEX_JOB/data/$input.idx"
        cache=" --cache"
        index=" --index '$path'"
        "$bin/$blood" --cache "$@" > "$tmp/blood"
        if test -n "$sorted"; then
            index="$index --watched"
            ../"$ours" --index "$path" --watched --strict-fast "$@" > "$tmp/ours"
        else
            ../"$ours" --index "$path" --strict-fast "$@" > "$tmp/ours"
        fi
    else
        "$bin/$blood" "$@" > "$tmp/blood"
        ../"$ours" --strict-fast "$@" > "$tmp/ours"
    fi
    ../bin/"$stock" "$@" > "$tmp/stock"
    if test -n "$sorted"; then
        for file in blood ours stock; do sort -o "$tmp/$file" "$tmp/$file"; done
    fi
    cmp "$tmp/ours" "$tmp/blood"
    cmp "$tmp/ours" "$tmp/stock"
    hash=$(awk -v id="$name" '$2 == id {print $1}' ../../outputs.sha256)
    printf '%s  %s\n' "$hash" "$tmp/ours" | sha256sum -c -
    # Only fixed, single-quote-free arguments from the calls below.
    args=
    for arg do args="$args '$arg'"; done
    set --
    if test "$variant" = with-main; then
        set -- --bin "../before/$ours" -n main "${pin}../before/$ours --strict-fast$args"
    fi
    "$runner" --lock --warmup 3 --runs "$runs" --order abba --verify --verify-hash sha256 \
        $sorted --output "$output" --json "$tmp/$name.json" --quiet \
        --bin "$bin/$blood" -n "$blood" "${pin}$bin/$blood$cache$args" \
        --bin "../$ours" -n "$ours" "${pin}../$ours$index --strict-fast$args" \
        --bin "../bin/$stock" -n "$stock" "${pin}../bin/$stock$args" "$@"
    ../bin/jq -e --argjson runs "$runs" '.parity_ok and .parity_checked and
        all(.results[]; .disqualified == false and (.samples_s | length) == $runs)' "$tmp/$name.json" >/dev/null
    mv "$tmp/$name.json" "$results/"
    printf '%s %s\n' "$name" "$output" >> "$tmp/rows"
}

regex='svc-(0[0-9]|1[0-5]).*ms=[89][0-9]{2}'
workload grep_regex grep pipe single -j1 "$regex" log50m.txt
workload jq_array jq pipe single -r '.[] | select(.status >= 500) | .id' array15m.json
if test "$variant" != confirm; then
    workload jq_levels jq pipe single -r '.level' events.ndjson
    workload jq_select jq pipe single -c 'select(.status >= 400) | {id, level, ms}' events.ndjson
    workload regex_count grep null single -j1 -c "$regex" log50m.txt
    workload error_latency grep null single -j1 -c 'ERROR.*ms=[89][0-9]{2}' log50m.txt
    workload literal grep pipe single -j1 -c ERROR log50m.txt
    workload tree grep null tree -c NEEDLE_A tree
    if test "${1-}" = --source || test "$variant" = indexed || test "$variant" = with-main; then
        workload compiler grep pipe source -j1 -n 'pub fn' compiler
        workload code grep null tree -n 'pub fn' compiler
        workload name grep null tree -n Lineage compiler
        workload rare grep null tree -n VM_MAX_BYTES compiler
    fi
fi

cd ..
sh ../collect.sh "$variant" "$tmp/rows" "$runner"
