#!/bin/sh
# Compare complete output, counts and search status. All positive tests
# require the in-process matcher, even with rg available on PATH.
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
    "$rg" --text --no-unicode "$@" >"$t/expected" || expected=$?
    "$tool" --strict-fast "$@" >"$t/actual" || actual=$?
    if test "$expected" -gt 1 || test "$expected" != "$actual" ||
       ! cmp "$t/expected" "$t/actual"; then
        echo "search mismatch ($expected vs $actual): $*" >&2
        exit 1
    fi
}

service='svc-(0[0-9]|1[0-5]).*ms=[89][0-9]{2}'
error='ERROR.*ms=[89][0-9]{2}'
{
    printf '\nERROR\r\nERRORERROR ERROR\n'
    printf 'svc-01\nms=800\nsvc-15ms=999\nms=999 svc-05 ms=899 ms=999\n'
    printf 'svc-001 ms=9000\r\nsvc-16ms=999\nsvc-1/ms=899\nsvc-00ms=8::\n'
    printf 'ERROR\000ms=810\nERROR\377ms=900\n--literal.*[0-9]\n'
    printf 'abcabc\naaaaa\naba\nabababa\nabc\naabc123abc456\n'
    # All digit boundaries and separators, varying the literal alignment.
    i=0
    while test "$i" -lt 130; do
        printf '%*sERROR svc-%02d ms=%d\n' "$i" '' "$((i%33))" "$((795+i))"
        printf '%*sERROR svc-15 ms=999\n' "$i" ''
        printf '%*sA%02d-B%03dC%03d\n' "$i" '' "$((i%100))" "$i" "$((890+i))"
        i=$((i+1))
    done
    # Larger than the stdout buffer. Many failed candidates on one line.
    printf '%*s' 150000 ''
    i=0
    while test "$i" -lt 4096; do printf 'ms=800'; i=$((i+1)); done
    printf 'ERROR svc-00 ms=911 ms=999\n'
    printf 'svc-00 ERROR ms=800'
} >"$t/input"

for pattern in "$service" "$error" ERROR 'ms=[89][0-9]{2}' 'X(0[0-9]|1[0-5])' \
    'svc-(?:1[012345]|0[0-9]).*ms=[8-9][0-9][0-9]' 'A([01][3-9]|24|3[015])' \
    'A[0-9]{2}.*C[89][0-9]{2}' 'A[1357][0-9].*B[01][2-8]{2}' \
    'C[02][1-9]' 'C[0-79][0-9]' 'A[246][0-9]' 'abc.*abc' 'aba.*aba' \
    'a.*a' 'a' 'unlikely'; do
    check -j1 "$pattern" "$t/input"
    check -j 1 -c "$pattern" "$t/input"
done
check -j1 -F -- '--literal.*[0-9]' "$t/input"

# Carry a matching line across one or more 64-position count batches.
# Include full hit masks, adjacent empty lines, tail hits on the same
# line and the next line, overlapping starts and a missing final LF.
{
    printf '%0256d\n\n' 0
    i=0
    while test "$i" -lt 130; do
        printf '%*saaaaaa\n\n' "$i" ''
        printf 'abc%*sabc\nabc\n' "$i" ''
        printf '%*sabcd%*s\nabcdabcd\n' "$i" '' "$((130-i))" ''
        i=$((i+1))
    done
    printf 'abcd%*sabcd' 400 ''
} >"$t/dense"
for literal in 0 00 000 0000 a aa aaa aaaa abc abcd; do
    check -j1 -c "$literal" "$t/dense"
done
# A hit-free middle block can still close the previous matching line.
# The final hit is only in the fourth vector of the following block.
for word in a ab abc abcd abcde ERROR; do
    printf '%-64s\n%111s%-32s' "$word" '' "$word" >"$t/skip"
    check -j1 -F -c "$word" "$t/skip"
    printf '%-64s%112s%-32s' "$word" '' "$word" >"$t/skip"
    check -j1 -F -c "$word" "$t/skip"
done
# Exactly 68 and 132 bytes permit one and two five-byte vector batches.
# Include endpoint collisions, a hit in the next batch and an unfinished line.
for offset in 62 63 64 126 127 128; do
    printf '%*sERROR' "$offset" '' >"$t/five"
    check -j1 -c ERROR "$t/five"
    printf '\nEQQQR\n%*saaaaaaa' "$offset" '' >>"$t/five"
    check -j1 -F -c ERROR "$t/five"
    check -j1 -c aaaaa "$t/five"
done
for size in 63 64 65 66 67 128 129 130 131 132 4223 4224 4225; do
    printf '%0*d' "$size" 0 >"$t/dense"
    check -j1 -c 0 "$t/dense"
    check -j1 -c 0000 "$t/dense"
done

# Exercise the production five-byte selection boundary and every possible
# number of legal scalar starts after the first two SIMD blocks.
for size in 512 513 514; do
    for word in EQQQR ERROR .....; do
        printf '%s%s%s%*sERROR' "$word" "$word" "$word" "$((size-20))" '' >"$t/routes"
        check -j1 -F -c ERROR "$t/routes"
    done
done
n=0
while test "$n" -lt 64; do
    printf '%63sERROR%*s\nERROR' '' "$((58+n))" '' >"$t/tail"
    check -j1 -c ERROR "$t/tail"
    n=$((n+1))
done

# File sizes spanning the first legal vector load and the page boundary.
for size in 0 1 5 6 63 64 65 68 69 70 71 127 128 129 4095 4096 4097; do
    printf '%*s' "$size" '' >"$t/edge"
    check -j1 -c ERROR "$t/edge"
    printf 'svc-09ms=987' >>"$t/edge"
    check -j1 "$service" "$t/edge"
done

# Many suffix candidates favor the left probe. Count each line once even
# when the prefix repeats, gaps are empty, or only reversed pairs occur.
{
    i=0
    while test "$i" -lt 4200; do
        printf 'end end end\n'
        i=$((i+1))
    done
    printf 'rare01end\nend rare01\nrare01 rare02 end\nrare02\nend\n'
    printf 'rare01end end\nrare01%*send' 15000 ''
} >"$t/forward"
for pat in 'rare.*end' 'rare[01][0-9].*end' 'rare(01|02).*end' 'rare02.*end' 'rare01.*rare01'; do
    check -j1 -c "$pat" "$t/forward"
    check -j1 "$pat" "$t/forward"
done

# The initial 64 KiB has hundreds of both probes for each pair. This
# selects the dense path in plan 3. A left end and a right start at the
# same byte must not match ("abc" versus "abbc"). Exercise a carry over
# multiple blocks and a tail, invalid digits and repeated starts.
{
    i=0
    while test "$i" -lt 1800; do
        printf 'abc abbc A12B09 INFOms=129 axxxxa\n'
        i=$((i+1))
    done
    i=0
    while test "$i" -lt 130; do
        printf '%*sabc\nabbc\nbcab\nab\nbc\n' "$i" ''
        printf 'A00%*sB99\nA/5B99\nA99B:0\nA99B\3779\n' "$i" ''
        printf 'INFO%*sms=123ms=123\nms=000 INFO\nINFOms=99/\n' "$i" ''
        i=$((i+1))
    done
    printf 'azzzza\nINFO A19 ab%*sbc B32 ms=301' 9000 ''
} >"$t/paired"
for pat in 'ab.*bc' 'A[0-9]{2}.*B[0-9]{2}' 'INFO.*ms=[0-9]{3}' 'azzzza'; do
    check -j1 -c "$pat" "$t/paired"
    check -j1 "$pat" "$t/paired"
done

# Unsupported regex syntax must not silently turn into a literal.
for pattern in 'ERROR|WARN' 'svc-[9-0]' 'ms=[89]{17}' 'a.*b.*c' 'x.*' 'x[0-9]{' '^ERROR' 'A(01|)'; do
    result=0
    "$tool" --strict-fast -j1 "$pattern" "$t/input" >/dev/null 2>"$t/why" || result=$?
    test "$result" = 2 && grep -q 'outside fast profile' "$t/why" || exit 1
done
printf 'ERROR\nWARN\nINFO\n' >"$t/plain"
"$tool" -j1 'ERROR|WARN' "$t/plain" >"$t/actual"
"$rg" -j1 'ERROR|WARN' "$t/plain" >"$t/expected"
cmp "$t/expected" "$t/actual"

# Eight MiB-sized regions. Put LFs at the first and last
# eligible offsets, outside the window and beyond multiple split points.
# A literal straddles one proposed cut. Leave the final match unterminated.
awk 'BEGIN {
    m=1048576
    printf "%*s\n",m,"abc"
    printf "%*s\n",m+4094,"abc"
    printf "%*s\n",m,"abc"
    printf "%*sabc",m-4098,""
    printf "%*s\n",2*m+7,"abc"
    printf "%*s\n",m-5,"svc-01 ms=901"
    printf "%*s",m-6,"abc abc svc-15 ms=891"
}' >"$t/groups"
test "$(wc -c <"$t/groups")" = 8388608
for pattern in abc 'abc.*abc' "$service" 'c.*svc' 'absent'; do
    check -c "$pattern" "$t/groups"
    check -j1 -c "$pattern" "$t/groups"
    check -j 1 -c "$pattern" "$t/groups"
done
# No usable split at all. The whole file must still be searched once.
printf 'abc%8388608sabc' '' >"$t/groups"
check -c abc "$t/groups"
check -c 'abc.*abc' "$t/groups"

# Uneven tails and repeated matches within and across 512-byte groups.
# Keep a pending hit in the final unterminated line.
awk 'BEGIN {
    for (i=0; i<16; ++i) {
        w=524288
        start=(i==0 ? 0 : (i%2 ? 1 : 4096))
        end=(i==15 ? 0 : (i%2 ? 4096 : 1))
        a=sprintf("%*sabcabc%256sabc\n", 253+i, "", "")
        b="abcde suffix\nxyxyabcde\n"
        for(j=0;j<10;++j) b=b "last\n"
        rest=w+end-start-length(a)-length(b)
        printf "%s%s",a,b
        if(i==15) printf "abc%*s",rest-3,"abcde last abc"
        else if(i==14) printf "abc%*s\nabc\n",rest-8,"abcde last abc"
        else printf "%*s\n",rest-1,"abcde last abc"
    }
}' >"$t/rotation"
test "$(wc -c <"$t/rotation")" = 8388608
for pattern in abc abcde 'abc.*last' 'abcde.*last' absent; do
    check -j1 -c "$pattern" "$t/rotation"
done
check -j1 -c 'abc' "$t/groups"

# Fill all 256 mask slots, then none. A repeated match one tile later
# belongs to the same line. One literal starts at the last legal lane
# of a tile but ends in the next one. Vary the final scalar tail.
awk 'BEGIN {
    run="a"
    for (i=0;i<14;++i) run=run run
    for (i=0;i<128;++i) {
        printf "%s%16384s%sa\n",run,"",run
        printf "%*sneedle\n",16381,""
    }
    printf "abc%506sabcabc\n", ""
    printf "%16382sneedle%16382slater\n", "", ""
    printf "end-needle later abc"
}' >"$t/blocks"
for pattern in aaaaa needle later abc aaa 'needle.*later' 'aaaaa.*needle' 'needle.*aaaaa' missing; do
    check -j1 -c "$pattern" "$t/blocks"
done
# Exactly 512 complete tiles of legal starts, followed by a full
# block or a scalar tail. Never read past EOF on a shifted probe.
for extra in 0 1 63 64 65; do
    printf '%*sabcde' "$((8388607+extra))" '' >"$t/blocks"
    check -j1 -c abcde "$t/blocks"
    check -j1 -c bcd "$t/blocks"
done

# The second probe may be several vectors away from the first.
wide=$(printf '%0257d' 0)
printf '%16383s%s\n%8388608s%s' '' "$wide" '' "$wide" >"$t/blocks"
check -F -j1 -c "$wide" "$t/blocks"
check -j1 -c "0.*$wide" "$t/blocks"

# Counts are independent, including duplicates and misses. Compare the
# ordered output with individual searches. rg omits the zero row.
group() {
    file=$1
    shift
    status=1
    : >"$t/want"
    for pat do
        rc=0
        "$rg" --text --no-unicode -j1 -c -- "$pat" "$file" >"$t/one" || rc=$?
        case "$rc" in
            0) cat "$t/one" >>"$t/want"; status=0 ;;
            1) echo 0 >>"$t/want" ;;
            *) exit 1 ;;
        esac
    done
    rc=0
    "$tool" --strict-fast --counts -j1 "$@" -- "$file" >"$t/got" || rc=$?
    test "$rc" = "$status" && cmp "$t/want" "$t/got" || exit 1
}
: >"$t/empty"
group "$t/empty" x abc absent
# Only the leading worker flag and the final separator are options.
printf '%s\n' '-j1' '--' 'x -j1' 'x' >"$t/flags"
group "$t/flags" -j1 -- x
"$tool" --counts x -- "$t/flags" >"$t/got"
printf '2\n' | cmp - "$t/got"
for invalid in "$t" "$t/missing" /dev/null; do
    rc=0
    "$tool" --counts x -- "$invalid" >"$t/got" 2>"$t/err" || rc=$?
    test "$rc" = 2 && test ! -s "$t/got" || exit 1
done
group "$t/plain" missing none
group "$t/input" "$error" ERROR "$service" absent ERROR
group "$t/groups" abc 'abc.*abc' absent
group "$t/rotation" abc 'abc.*last' abcde abc 'abcde.*last'
# Vary probe density after the first sample, straddle two tile
# boundaries and finish with a row shorter than the longest pattern.
awk 'BEGIN {
    for(i=0;i<14500;++i) print "INFOms=123 INFOms=456"
    printf "abc%600000sbc\n",""
    for(i=0;i<16000;++i) print "ms=123 INFO abc abc"
    printf "a"
}' >"$t/tiles"
group "$t/tiles" 'INFO.*ms=[0-9]{3}' 'ab.*bc' INFO abc a
group "$t/tiles" 'a.*b' 'a.*c' 'a.*bc' 'INFO.*ms=[89][0-9]{2}'
# Validate the entire request before writing the first count.
for bad in 'bad|pattern' 'x.*' ''; do
    rc=0
    "$tool" --counts ERROR "$bad" -- "$t/input" >"$t/got" 2>"$t/err" || rc=$?
    test "$rc" = 2 && test ! -s "$t/got" || exit 1
done
# Check the overlapping-word case for all lengths and internal
# mismatches in an interleaved region. Skip length four, which uses
# the short mask path.
printf 'xx abcdefghijklmnopq \nabcXefghijklmnopq\nabcdefghiXklmnopq\n' |
    dd of="$t/rotation" conv=notrunc status=none
for pat in abcde abcdef abcdefg abcdefgh abcdefghi abcdefghij abcdefghijk \
           abcdefghijkl abcdefghijklm abcdefghijklmn abcdefghijklmno \
           abcdefghijklmnop abcdefghijklmnopq; do
    check -j1 -c "$pat" "$t/rotation"
done

if test -r build/corpus/log50m.txt; then
    check -j1 "$service" build/corpus/log50m.txt
    for pattern in "$service" "$error" ERROR; do
        check -j1 -c "$pattern" build/corpus/log50m.txt
        check -c "$pattern" build/corpus/log50m.txt
    done
fi
echo 'cgrep matched rg for line output, counts, boundaries, statuses and fallback'
