#!/bin/sh
# Reject partial/misordered data, wrong output and every guard violation.
set -eu
export LC_ALL=C
tmp=$(mktemp -d "$PWD/build/controls.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
reject() {
    if "$@" >"$tmp/out" 2>"$tmp/err"; then
        echo "Unexpected success $*" >&2
        exit 1
    fi
}
# execv needs an executable path. The shell's true may be a builtin
# and macOS has no /bin/true. Keep this control independent of PATH.
empty=$tmp/empty
printf '#!/bin/sh\nexit 0\n' >"$empty"
chmod +x "$empty"
file=tune/results/latest/cgrep.holdout.csv
judge() { ./build/tune-loop judge cgrep holdout; }
head -n 96 "$file" >"$tmp/partial"
reject judge <"$tmp/partial"
sed '2p' "$file" >"$tmp/duplicate"
reject judge <"$tmp/duplicate"
sed '2s/,0,0,/,0,1,/' "$file" >"$tmp/order"
reject judge <"$tmp/order"
sed '2s/,0,0,[0-9]*,/,0,0,0,/' "$file" >"$tmp/zero"
reject judge <"$tmp/zero"
for tool in cgrep queue; do
    reject ./build/tune-loop profile "$tool" holdout "$empty"
    grep -qx 'measure: action or argument count' "$tmp/err"
done
reject ./build/tune-loop profile tree screen "$empty"
grep -qx 'measure: phase' "$tmp/err"
reject ./build/tune-loop judge tree holdout <"$file"
reject sh tune/build.sh cgrep 4-o3 "$tmp/invalid"

# Even a noisy win by a byte-identical rebuild cannot advance it.
(
    . tune/rank.sh
    res=$tmp
    tool=cgrep
    printf 'a  cgrep-base\na  cgrep-0-o3\nb  cgrep-1-o3\n' >"$res/binaries.sha256"
    printf '0-o3 1.2 1.1\n1-o3 1.1 1.2\n' >"$res/test.scores"
    test "$(rank "$res/test.scores" 1)" = 1-o3
)

# Exercise the policy after scoring and basis point conversion. Make one
# group win 5 of 24 pairs and two groups win all 24 for exactly 53 wins.
decision() {
    awk -F, -v wall="$1" -v cpu="$2" -v wins="$3" -v worst="$4" '
        NR == 1 { print; next }
        { i = NR-2; a = i < wins ? wall : worst
          printf "%s,%s,%s,%d,10000,%d,10000,1\n",$1,$2,$3,a,cpu }
    ' "$file" >"$tmp/matrix"
    result=$(judge <"$tmp/matrix")
    test "${result##* }" = "$5" || { echo "Unexpected score $result" >&2; exit 1; }
}
decision 10200 10000 96 10000 PROMOTE
decision 10199 10000 96 10000 KEEP
decision 13000 9999 96 10000 KEEP
decision 13000 10000 53 8500 PROMOTE
decision 13000 10000 53 8499 KEEP
decision 13000 10000 52 8500 KEEP

# A successful process with empty output must fail on the first comparison.
printf 'expected\n' >"$tmp/published-log.stdout"
(cd build; reject ./tune-loop sample cgrep screen "$tmp" "$empty" "$empty")
grep -q 'wrong output .*pair -2$' "$tmp/err"
# Lower the wall threshold by one basis point without changing its proof.
cp Policy.lean "$tmp"
sed 's/10200/10199/' policy.c >"$tmp/policy.c"
echo 'unit Policy policy.c Policy.lean' >"$tmp/mutant.clean"
reject "${CLEAN:-../../build/clean}" verify "$tmp/mutant.clean" "$tmp/outdir"
cat "$tmp/out" "$tmp/err" >"$tmp/log"
grep -q 'Policy.lean:.*error:' "$tmp/log"
echo 'All tuner negative controls and threshold tests passed'
