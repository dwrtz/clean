#!/bin/sh
# Replay one archive. The 2x gate applies to each raw Blood/CLean median
# ratio separately. The two runners have different output sinks and tasks.
set -eu
export LC_ALL=C
if test "$#" -lt 1 || test "$#" -gt 2; then
    echo 'usage: sh lab/threshold.sh DIR [--require]' >&2
    exit 2
fi
dir=$1
case "${2:-}" in --require) gate=true ;; '') gate=false ;; *) exit 2 ;; esac
indexed=false
if test -f "$dir/setup.csv" || test -f "$dir/warm.csv" || grep -q -- '--index after' "$dir/host.txt"; then
    indexed=true
    test -s "$dir/setup.csv" && test -s "$dir/warm.csv" || { echo "incomplete index log" >&2; exit 2; }
fi
(cd "$dir"; sha256sum --strict --quiet -c manifest.sha256)

# A valid subset manifest cannot stand in for the complete run.
awk -v indexed="$indexed" '
    function fail(msg) { print msg >"/dev/stderr"; failed=1 }
    FILENAME == ARGV[1] { listed[$2]++; next }
    length($1)==64 && $1 ~ /^[0-9a-f]+$/ {
        if (hash[FILENAME,$2]) fail("duplicate hash for " $2)
        hash[FILENAME,$2]=$1
    }
    END {
        required="host.txt samples.csv bbench/binaries.sha256 bbench/samples.jsonl"
        if (indexed=="true") required=required " setup.csv warm.csv"
        n=split(required,files)
        for (i=1;i<=n;i++) if (listed[files[i]]!=1) fail("missing manifest entry " files[i])
        n=split("cgrep cjq upstream/bgrep upstream/bjq bin/rg bin/jq",files)
        for (i=1;i<=n;i++) {
            a=hash[ARGV[2],files[i]]
            if (!a || a!=hash[ARGV[3],files[i]]) fail("missing or different executable " files[i])
        }
        if (failed) exit 2
    }
' "$dir/manifest.sha256" "$dir/host.txt" "$dir/bbench/binaries.sha256"

# Existing reports validate sample count, order, parity digests and medians.
# collect.sh checks the raw per-sample exits before saving compact receipts.
build/measure --report <"$dir/samples.csv"
sh report.sh "$dir/bbench"

jq -rs --argjson indexed "$indexed" --argjson gate "$gate" --rawfile csv "$dir/samples.csv" '
    def median:
        if all(.[]; type=="number" and .>0 and floor==. and .<4503599627370496)
        then sort | (length/2) as $m | (.[$m-1] + .[$m])/2
        else error("invalid wall times") end;
    def score($id;$blood;$clean):
        {id:$id, ratio:($blood/$clean), pass:($blood >= 2*$clean)};
    def lab_time($name):
        [.[] | select(.[3]==$name) | .[4] | tonumber] | median;
    def checked:
        (.id | startswith("jq_")) as $json |
        (.id | test("^(tree|code|compiler|name|rare)$")) as $tree |
        (.id | test("^(tree|code|name|rare|regex_count|error_latency)$")) as $null |
        ($indexed and ($json|not)) as $use_index |
        if ([.results[].name] == (if $json then ["bjq","cjq","jq"] else ["bgrep","cgrep","rg"] end)
            and .output==(if $null then "null" else "pipe" end)
            and .parity.sorted==$tree and .config.verify_sort==$tree
            and (.results[0].command | contains(" --cache ")) == $use_index
            and (.results[1].command | contains(" --index ")) == $use_index
            and (.results[1].command | contains(" --watched ")) == ($indexed and $tree)
            and .parity_ok!=false and .parity_checked!=false and .config.ignore_failure==false
            and all(.results[]; .disqualified!=true and .parity.matches_baseline!=false
                and ((.speedup // {}) | has("Disqualified") | not)))
        then . else error("invalid commands or qualification for " + .id) end;
    def summary($suite):
        ([.[] | select(.pass)] | length) as $passed |
        ([.[].ratio | log] | add / length | exp) as $mean |
        "\($suite)    \($passed)/\(length) at least 2x    geometric mean \($mean * 1000 | round / 1000)x",
        (.[] | select(.pass|not) | "  MISS  \(.id)  \((.ratio * 1000000 | floor) / 1000000)x");
    ($csv | split("\n")[1:] | map(select(length>0) | split(",")) | group_by(.[0]) |
        map(score(.[0][0]; lab_time("blood"); lab_time("after")))) as $lab |
    (map(checked | score(.id; (.results[0].wall_ns | median); (.results[1].wall_ns | median)))) as $bench |
    if ($lab|length)!=20 or ($bench|length)!=12 then error("incomplete suite") else
        ($lab | summary("lab")), ($bench | summary("bbench")),
        (if $gate and any(($lab+$bench)[]; .pass|not) then "" | halt_error(1) else empty end)
    end
' "$dir/bbench/samples.jsonl"
