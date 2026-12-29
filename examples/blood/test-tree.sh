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

# Literal and LF boundaries across the 32 KiB refill. Exercise several
# complete blocks, partial rows, a line larger than the worker buffer and
# a final line without LF. Include a literal longer than the first chunk's
# completed prefix.
r=$t/refill
mkdir "$r"
for cut in 32764 32767 32768 32769 65534 65536; do
    {
        printf 'pub fn row\nrow two\n'
        printf '%*spub fn split\n' "$((cut-19))" ''
        printf '%32767s\npub fn aligned\n' ''
        printf '%131072spub fn wide\npub fn end' ''
    } >"$r/$cut"
done
printf 'a\n%32766spub fn\nend\npub fn' '' >"$r/short"
printf '%32767s\n\357\273\277pub fn middle\n' '' >"$r/mark"
check -n 'pub fn' "$r"
check -j1 -c 'pub fn' "$r"
check --sort path -n 'pub fn' "$r"
check -n 'pub fn' "$r/"

# Ignore files and binary autodetection are outside the plain-tree subset.
# A fallback must not duplicate output already matched in another file.
reject() {
    for args in '-n' '-c' '-j1 -n' '-j1 -c'; do
        rc=0
        "$tool" --strict-fast $args 'pub fn' "$d" >"$t/actual" 2>"$t/why" || rc=$?
        test "$rc" = 2 && test ! -s "$t/actual" || exit 1
    done
}
# A NUL after the final match must still force fallback. Cover the SIMD
# block, the unchecked suffix and a file shorter than the literal.
for n in 0 1 15 31 32 57 58 63 64 65 32767 32768; do
    printf 'pub fn%*s\000%90s' "$n" '' '' >"$d/z/reject"
    reject
done
printf '\000' >"$d/z/reject"
reject
rm "$d/z/reject"
printf 'long\n' >"$d/.ignore"
reject
rm "$d/.ignore"
printf '\357\273\277pub fn\n' >"$d/z/bom"
reject
rm "$d/z/bom"
printf 'pub fn\000pub fn\n' >"$d/z/binary"
reject
check -a -n 'pub fn' "$d"

# A wide root enables parallel subtree jobs for counts and numbered output. Check path reuse,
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

# The first wide directory can be under a narrow ancestor. Preserve
# siblings, preexisting file jobs and repeated rows through the switch.
# Long names ensure the inner directory spans multiple getdents batches.
d=$t/wrapped
mkdir -p "$d/src/fan" "$d/sibling"
printf 'pub fn outer\n' >"$d/root"
printf 'pub fn sibling\n' >"$d/sibling/one"
printf 'pub fn nested\n' >"$d/src/one"
(
    cd "$d/src/fan"
    seq 1 320 | awk '{printf "%04d-%060d\n",$1,0}' | xargs -n 64 mkdir
    for entry in *; do printf 'pub fn repeated\npub fn repeated\n' >"$entry/item"; done
    for entry in 0016-*; do
        mkdir -p "$entry/sub/leaf"
        printf 'pub fn deep' >"$entry/sub/leaf/deep"
    done
)
check -n 'pub fn' "$d"
check -c 'pub fn' "$d/"
check -j1 -n 'pub fn' "$d"
check --sort path -n 'pub fn' "$d"
check --sort path -c 'pub fn' "$d"
printf 'pub fn\000' >"$d/src/bad"
reject
rm "$d/src/bad"
printf '*\n' >"$d/sibling/.ignore"
reject

# Concentrate many batches of long names under one directory. Owners
# refill their directory buffers while peers read already claimed files.
d=$t/skew
mkdir -p "$d/full"
(cd "$d" && seq 1 19 | xargs mkdir)
(
    cd "$d/full"
    awk 'BEGIN {for(i=0;i<577;++i) {
        path=sprintf("%04d-%0128d",i,0)
        printf "pub fn repeated\npub fn repeated\npub fn tail" >path
        close(path)
    }}'
)
for pass in 1 2 3; do
    check -n 'pub fn' "$d"
    check -c 'pub fn' "$d/"
done
check --sort path -n 'pub fn' "$d"
check --sort path -c 'pub fn' "$d"
printf 'pub fn\000late' >"$d/full/bad"
reject

# More directories than the queue can hold. With one owner the queue
# fills and scanning must continue inline. Check both full and short
# probe blocks around every 8 KiB span.
d=$t/fanout
mkdir -p "$d/main"
(cd "$d/main" && seq 1 272 | xargs -n 64 mkdir)
(cd "$d" && seq 1 16 | xargs mkdir)
for path in "$d/main/"*; do
    printf 'pub fn next\npub fn last' >"$path/src"
done
for i in 8187 8191 8192 8193 16383 16384 24576; do
    printf 'pub fn\n%*spub fn twice pub fn\npub fn tail' "$((i-7))" '' >"$d/$i"
done
check -n 'pub fn' "$d"
check -j1 -n 'pub fn' "$d"
check -c 'pub fn' "$d"
# Leave little headroom for descriptor leaks across the full walk.
(ulimit -n 16; "$tool" --strict-fast -c 'pub fn' "$d") >"$t/low-fd"
sort "$t/low-fd" >"$t/out"
cmp "$t/ref" "$t/out"
# Produce more than a pipeful in one file. Wait for the producer as well
# as the reader so that a short write cannot silently pass.
awk 'BEGIN { for(i=0; i<24000; ++i) print "pub fn 123456789 abcdefghi payload",i }' >"$d/main/1/many"
mkfifo "$t/fifo"
cat "$t/fifo" >"$t/pipe" &
reader=$!
"$tool" --strict-fast -n payload "$d" >"$t/fifo"
wait "$reader"
"$rg" -n payload "$d" >"$t/want"
cmp "$t/want" "$t/pipe"
if test -c /dev/full; then
    rc=0
    "$tool" --strict-fast -n payload "$d" >/dev/full 2>"$t/err" || rc=$?
    test "$rc" = 2
fi
printf 'pub fn\000late' >"$d/main/270/bad"
reject

if test -d build/corpus/tree; then
    check -c NEEDLE_A build/corpus/tree
    check -j1 -c NEEDLE_A build/corpus/tree
    check --sort path -c NEEDLE_A build/corpus/tree
fi
echo 'Directory search matched rg for numbered lines, file counts, ordering and statuses'
