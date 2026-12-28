#!/bin/sh
# Differential tests for the explicit file and tree indexes. Keep indexes
# and test transcripts outside the source tree so writes cannot stale it.
set -eu
tool=${1:-./build/cgrep}
rg=${RG:-rg}
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
export LC_ALL=C
unset RIPGREP_CONFIG_PATH
umask 022

reject() {
    rc=0
    "$tool" "$@" >"$t/out" 2>"$t/err" || rc=$?
    if test "$rc" != 2 || test -s "$t/out"; then
        echo "Expected rejection before output, got $rc for $*" >&2
        cat "$t/err" >&2
        exit 1
    fi
}

build() {
    src=$1
    idx=$2
    "$tool" --build-index "$src" "$idx"
    test -s "$idx" && test "$(stat -c %a "$idx")" = 600 || {
        echo "Missing index or wrong permissions for $idx" >&2
        exit 1
    }
}

check() {
    expected=0
    actual=0
    "$rg" --text --no-unicode "$@" "$src" >"$t/want" || expected=$?
    "$tool" --index "$idx" --strict-fast "$@" "$src" >"$t/got" || actual=$?
    if test "$expected" -gt 1 || test "$actual" != "$expected"; then
        echo "Indexed status mismatch ($expected vs $actual) $* $src" >&2
        exit 1
    fi
    if test -d "$src"; then
        # Worker order is unspecified. Keep every duplicate and line number.
        # Check the last LF before sort can silently supply a missing one.
        if test -s "$t/got" && test "$(tail -c 1 "$t/got" | wc -l)" -ne 1; then
            echo "Unterminated indexed tree output for $*" >&2
            exit 1
        fi
        sort -o "$t/want" "$t/want"
        sort -o "$t/got" "$t/got"
    fi
    cmp "$t/want" "$t/got" || { echo "Indexed output mismatch for $* $src" >&2; exit 1; }
}

# Seeded access log with probes sampled from arbitrary positions. Draws
# are sequenced explicitly so the corpus is repeatable across awk versions.
file=$t/access.log
awk -v probes="$t/probes" '
    function draw(n) { seed=(seed*48271)%2147483647; return seed%n }
    BEGIN {
        seed=10739
        for (i=0;i<4096;++i) {
            id=draw(1000000); svc=draw(23); path=draw(700); ms=draw(1700)
            level=draw(14) ? "INFO" : "ERROR"
            row=sprintf("trace=%06d svc-%02d %s GET /assets/%d ms=%d",id,svc,level,path,ms)
            print row
            if (i%307==0) {
                n=3+draw(27); start=1+draw(length(row)-n+1)
                print substr(row,start,n) >probes
            }
        }
    }' >"$file"
printf 'svc-15 ERROR ms=899\naba\nababa\nabababa\nlast ERROR' >>"$file"
build "$file" "$t/file.idx"
while IFS= read -r needle; do
    check -j1 -F -- "$needle"
done <"$t/probes"
for pattern in 'svc-(0[0-9]|1[0-5]).*ms=[89][0-9]{2}' 'ERROR.*ms=[89][0-9]{2}' \
    'aba.*aba' 'aba' 'ERROR' 'no_such_field'; do
    check -j1 "$pattern"
    check -j1 -c "$pattern"
done

# Creation is exclusive. A replacement must not damage an existing index.
cp "$idx" "$t/original"
reject --build-index "$file" "$idx"
cmp "$idx" "$t/original"
reject --index "$t/missing" --strict-fast -j1 ERROR "$file"
ln -s "$idx" "$t/link"
reject --index "$t/link" --strict-fast -j1 ERROR "$file"
chmod 0644 "$t/original"
reject --index "$t/original" --strict-fast -j1 ERROR "$file"
cp "$file" "$t/other"
reject --index "$idx" --strict-fast -j1 ERROR "$t/other"
reject --index "$idx" --strict-fast -j1 'ERROR|INFO' "$file"
size=$(stat -c %s "$idx")
for n in 0 1 17 "$((size-1))"; do
    cp "$idx" "$t/damaged"
    truncate -s "$n" "$t/damaged"
    reject --index "$t/damaged" --strict-fast -j1 ERROR "$file"
done
cp "$idx" "$t/damaged"
printf 'bad magic' | dd of="$t/damaged" conv=notrunc status=none
reject --index "$t/damaged" --strict-fast -j1 ERROR "$file"
cp "$idx" "$t/damaged"
# The first size in the header cannot exceed the supported file limit.
printf '\377\377\377\377' | dd of="$t/damaged" bs=1 seek=8 conv=notrunc status=none
reject --index "$t/damaged" --strict-fast -j1 ERROR "$file"

# Same inode, size and mtime. Even a query previously known to have no
# matches must detect that the content changed before inspecting postings.
touch -r "$file" "$t/time"
printf 'CHANGED' | dd of="$file" conv=notrunc status=none
touch -r "$t/time" "$file"
reject --index "$idx" --strict-fast -j1 CHANGED "$file"

# Numeric suffixes use the last two literal bytes and first digit as a key.
# Exercise 0, 1 and 4 preceding bytes, missing lists, and both result modes.
decimal() {
    for pat in "$@"; do
        check -j1 "$pat"
        check -j1 -c "$pat"
    done
}
numeric='TAGm.*ms=[89][0-9]{2}'
{
    printf 'TAGmms=800\nTAGms=899\nms=990 TAGm\nTAGm\nms=999\n'
    printf 'TAGm TAGm ms=900 ms=801 ms=911\nTAGms=871 TAGmms=993\n'
    printf 'TAGm xy0123 xy3123\nTAGm abcde=822 abcde=911\n'
    printf 'TAGm%*sms=9123' 1050 ''
} >"$t/uniform"
build "$t/uniform" "$t/uniform.idx"
decimal "$numeric" 'TAGm.*ms=[89]' 'TAGm.*xy[0-3][0-9]{3}' \
    'TAGm.*abcde=[89][0-9]{2}' 'TAGm.*uv=[12][0-9]' 'TAGm.*ms=[89][0-4][0-9]'

# A different preceding byte invalidates the whole s=9 list even when
# the s=8 list is valid. A key at column zero has no preceding context.
printf 'TAGm ms=900\nTAGm xs=999\nTAGm ms=800\ns=989\nTAGm ms=911' >"$t/mixed"
build "$t/mixed" "$t/mixed.idx"
decimal "$numeric" 'TAGm.*xs=[89][0-9]{2}' 'TAGm.*s=[89][0-9]{2}'

# Short digit runs at a line boundary, before punctuation or at EOF
# require checking the rest of the pattern on the actual input.
printf 'TAGm ms=800\nTAGm ms=88\n9\nTAGm ms=8.0\nTAGm ms=901\nTAGm ms=8' >"$t/short"
build "$t/short" "$t/short.idx"
decimal "$numeric" 'TAGm.*ms=[89][0-9]' 'TAGm.*ms=[89]'

# A digit-ending left triple is only a probe. An invalid prefix or a
# disallowed low digit must not hide a later match on the same line.
{
    printf 'c-07 ms=812\nsvc-16 ms=811\nsvc-16 svc-15 ms=833\n'
    printf 'svc-07 ms=090 ms=956\nms=811 svc-07\nsvc-19 ms=911\n'
    printf 'svc-14 ms=833 svc-03 ms=958\nsvc-10ms=801\nsvc-01 ms=977'
} >"$t/classes"
build "$t/classes" "$t/classes.idx"
decimal 'svc-(0[0-9]|1[0-5]).*ms=[89][0-9]{2}'
# Reduce probe density to exercise the alternative plan on the same hits.
{
    awk 'BEGIN { for (i=0; i<128; i++) print "ordinary text" }'
    cat "$t/classes"  # Keep the final match unterminated for both paths.
} >"$t/sparse"
build "$t/sparse" "$t/sparse.idx"
decimal 'svc-(0[0-9]|1[0-5]).*ms=[89][0-9]{2}' 'c-[1][04].*ms=[9][0-9]' \
    'svc-[01][0-9].*ms=[89][0-9]{2}' 'svc-([0-1]0|09).*ms=[89][0-9]{2}'

# Cross vector, page, refill and larger block boundaries. Include short
# literals, unusual bytes, punctuation and the 96-byte eligibility edge.
d="$t/with spaces"
mkdir -p "$d/a/nested" "$d/z" "$d/pair" "$d/many"
tab=$(printf 'key\tvalue')
del=$(printf 'key\177value')
long=$(printf '%096d' 0)
{
    pos=0
    marker='CROSSING'
    for at in 31 63 127 255 4095 8191 16383 32767 65535 131071 262143 1048575; do
        printf '%*s%s\n' "$((at-pos))" '' "$marker"
        pos=$((at+${#marker}+1))
    done
    printf '\nabaaba ababa\nabaaba ababa\n%s\n%s\n%sX\n' "$tab" "$del" "$long"
    printf 'punct=~!.*[0-9]\nCROSSING at EOF'
} >"$d/a/nested/data"
printf 'CROSSING\r\naba\naba\n' >"$d/z/repeated"
# No match may span two packed files, in either traversal order.
printf 'ENDSPIN' >"$d/pair/one"
printf 'ENDSPIN' >"$d/pair/two"
# Enough entries to exercise validation by more than one worker.
i=0
while test "$i" -lt 132; do
    printf 'service %d\naba\n' "$i" >"$d/many/$i"
    i=$((i+1))
done
: >"$d/empty"
build "$d/empty" "$t/empty.idx"
check -j1 -c absent
build "$d/a/nested/data" "$t/boundary.idx"
for literal in CROSSING a ab aba "$tab" "$del" "$long" "${long}X" '~!.*[0-9]'; do
    check -j1 -F "$literal"
done
# Large output to a pipe exercises page ownership across short writes.
awk 'BEGIN { for (i=0; i<5000; i++) print "payload payload abcde " i }' >"$d/a/bulk"
build "$d" "$t/tree.idx"
"$tool" --index "$idx" -n payload "$d" | cat >"$t/piped"
"$rg" -n payload "$d" >"$t/bulk"
cmp "$t/bulk" "$t/piped"
for literal in CROSSING aba "$tab" "$long" "${long}X" '~!.*[0-9]' PINEND absent; do
    check -F -n "$literal"
    check -j1 -F -c "$literal"
done
reject --index "$idx" --strict-fast -j1 aba "$d/a/nested/data"


# The inheritable queue stays valid across new queries. Once an event
# occurs, a second reader must see the invalidation as well.
reject --index "$idx" --watched -n CROSSING "$d"
"$tool" --watch-index "$idx" "$d" -- sh -eu -c '
    tool=$1 idx=$2 d=$3 t=$4
    for needle in CROSSING service; do
        "$tool" --index "$idx" --watched -n "$needle" "$d" >"$t/watched"
        "$tool" --index "$idx" -j1 -n "$needle" "$d" >"$t/normal"
        cmp "$t/normal" "$t/watched"
    done
    touch -r "$d/z/repeated" "$t/time"
    printf MUTATION | dd of="$d/z/repeated" conv=notrunc status=none
    touch -r "$t/time" "$d/z/repeated"
    for needle in CROSSING MUTATION; do
        rc=0
        "$tool" --index "$idx" --watched -c "$needle" "$d" >"$t/out" 2>"$t/err" || rc=$?
        test "$rc" = 2
        test ! -s "$t/out"
    done
' sh "$tool" "$idx" "$d" "$t"
reject --index "$idx" --strict-fast -n CROSSING "$d"
reject --watch-index "$idx" "$d" -- true
build "$d" "$t/changed.idx"
printf 'CROSSING\n' >"$d/a/nested/added"
reject --index "$idx" --strict-fast -n CROSSING "$d"
build "$d" "$t/added.idx"
rm "$d/a/nested/added"
reject --index "$idx" --strict-fast -c CROSSING "$d"

printf '*\n' >"$d/z/.ignore"
reject --build-index "$d" "$t/ignored.idx"
test ! -e "$t/ignored.idx"
rm "$d/z/.ignore"
printf 'CROSSING\000binary\n' >"$d/z/binary"
reject --build-index "$d" "$t/binary.idx"
test ! -e "$t/binary.idx"
echo 'Indexed searches matched rg and rejected stale or invalid inputs before output'
