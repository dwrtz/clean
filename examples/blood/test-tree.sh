#!/bin/sh
# Compare line-batched output independently of traversal/worker order.
set -eu
tool=${1:-./build/cgrep}
rg=${RG:-rg}
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
export LC_ALL=C
unset RIPGREP_CONFIG_PATH

check() {
    expected=0
    actual=0
    "$rg" "$@" >"$t/expected" || expected=$?
    "$tool" --strict-fast "$@" >"$t/actual" || actual=$?
    if test "$expected" -gt 1 || test "$expected" != "$actual"; then
        echo "tree status mismatch ($expected vs $actual) $*" >&2
        exit 1
    fi
    if test "$1" = --sort; then
        cmp "$t/expected" "$t/actual"
    else
        sort "$t/expected" >"$t/ref"
        sort "$t/actual" >"$t/out"
        cmp "$t/ref" "$t/out"
    fi
}

d=$t/tree
mkdir -p "$d/a/nested" "$d/a-" "$d/z" "$d/.hidden" "$t/empty"
: >"$d/empty"
printf 'pub fn\n' >"$d/.hidden/skip"
printf 'pub fn\n' >"$d/.skip"
ln -s a "$d/link"
printf '\n\r\npub fn pub fn\r\nnot this\npub fn' >"$d/a/nested/with space"
printf 'a.a a.a\n\naaaaa\n\tpub fn\n' >"$d/a.txt"
printf 'pub fn\n' >"$d/a-/name"
printf '%s\n' '--fixed' >"$d/z/dash"
i=0
while test "$i" -lt 128; do
    printf '%*spub fn' "$i" '' >"$d/z/line-$i"
    i=$((i+1))
done
# A match spans the original read buffer, and the next has no final LF.
printf '%*spub fn\n\npub fn' 262142 '' >"$d/long"
check -j1 -n 'pub fn' "$d"
check -n 'pub fn' "$d/"
check -c 'pub fn' "$d"
check --sort path -c 'pub fn' "$d"
check --sort path -n 'pub fn' "$d"
check --no-config -j 1 -c 'pub fn' "$d"
check -j1 -n 'a' "$d"
check -j1 -n 'aa' "$d"
check -F -n 'a.a' "$d"
check -F -c -- '--fixed' "$d"
check -j1 -n absent "$d"
check -c absent "$t/empty"

# Ignore files and binary autodetection are outside the plain-tree subset.
# A fallback must not duplicate output already matched in another file.
reject() {
    rc=0
    "$tool" --strict-fast -n 'pub fn' "$d" >"$t/actual" 2>"$t/why" || rc=$?
    test "$rc" = 2 && test ! -s "$t/actual" || exit 1
}
printf 'long\n' >"$d/.ignore"
reject
rm "$d/.ignore"
printf '\357\273\277pub fn\n' >"$d/z/bom"
reject
rm "$d/z/bom"
printf 'pub fn\000pub fn\n' >"$d/z/binary"
reject
check -a -n 'pub fn' "$d"

# A wide root enables parallel subtree jobs. Check nested path reuse,
# mixed top-level files, output growth and fallback after late rejection.
d=$t/wide
mkdir "$d"
printf 'pub fn root\n' > "$d/file"
i=0
while test "$i" -lt 20; do
    mkdir -p "$d/$i/inner/leaf"
    printf 'pub fn nested %s\npub fn nested\n' "$i" > "$d/$i/inner/leaf/data"
    printf 'other\n\npub fn sibling' > "$d/$i/inner/more"
    printf 'pub fn after\n' > "$d/$i/after"
    i=$((i+1))
done
printf '%*spub fn\n\npub fn' 1048574 '' > "$d/1/inner/large"
check -n 'pub fn' "$d"
check -c 'pub fn' "$d/"
check --sort path -n 'pub fn' "$d"
check -c 'absent' "$d"
printf 'pub fn\000tail' > "$d/19/inner/leaf/reject"
reject
rm "$d/19/inner/leaf/reject"
printf '*\n' > "$d/18/inner/.ignore"
reject

if test -d build/corpus/tree; then
    check -c NEEDLE_A build/corpus/tree
    check -j1 -c NEEDLE_A build/corpus/tree
    check --sort path -c NEEDLE_A build/corpus/tree
fi
echo 'Directory search matched rg for numbered lines, file counts, ordering and statuses'
