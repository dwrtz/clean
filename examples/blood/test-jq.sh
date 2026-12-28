#!/bin/sh
# Compare exact bytes as well as status. A successful strict invocation
# cannot silently delegate a supported test to the reference executable.
set -eu
cli=${1:-./build/cjq}
reference=${JQ:-jq}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
doc=$tmp/data

check() {
    "$reference" "$@" > "$tmp/want"
    "$cli" --strict-fast "$@" > "$tmp/got"
    cmp "$tmp/want" "$tmp/got"
}

delegate() {
    status=0
    "$cli" --strict-fast "$@" > "$tmp/got" 2> "$tmp/log" || status=$?
    test "$status" -eq 2 && test ! -s "$tmp/got" || {
        echo "Expected rejection before output: $*" >&2
        exit 1
    }
    expected=0
    "$reference" "$@" > "$tmp/want" 2> "$tmp/error" || expected=$?
    actual=0
    "$cli" "$@" > "$tmp/got" 2> "$tmp/log" || actual=$?
    test "$expected" -eq "$actual"
    cmp "$tmp/want" "$tmp/got"
}

cat > "$doc" <<'DATA'
[
  {"user_id":"aa","latency":1,"enabled":true,"unused":null},
  { "user_id" : "a b[],:", "latency" : 123456789012345, "enabled":false,"unused":42 },
  {"user_id":"", "latency":0, "enabled":null, "unused":"{}"},
  {"user_id":"z","latency":84,"enabled":true,"unused":0}
]
DATA
check -r '.[]|select(.latency>=84)|.user_id' "$doc"
check -r '.[] | select(.latency >= 123456789012345) | .user_id' "$doc"
check -c '.[]|select(.latency>=0)|{enabled, user_id, latency}' "$doc"
check -c '.[] | .user_id' "$doc"
check -r '.[] | .enabled' "$doc"
check -r '.[] | .user_id' "$doc"
delegate -r '.[]|select(.latency < 20)|.latency' "$doc"
delegate -c '.[] | {user_id,user_id}' "$doc"
printf '[]' > "$doc"
check -r '.[] | .id' "$doc"

# Exact end-of-page mapping with a long string and no newline.
printf '{"x":"%4088s"}' 'end' > "$doc"
test "$(wc -c < "$doc")" -eq 4096
check -r '.x' "$doc"
check -c '{x}' "$doc"

# Different field order from the published corpus, both sides of the
# cutoff, optional whitespace, a final line without a trailing newline.
printf '%s\n' '{"status":399,"ms":2,"id":7,"level":"warn"}' \
    '{"status":400,"ms":88,"id":8,"level":"debug"}' > "$doc"
printf '%s' '{ "status": 503, "ms":1, "id":1009, "level":"error" }' >> "$doc"
check -r '.level' "$doc"
check -c 'select(.status >= 400) | {id, level, ms}' "$doc"
check -r 'select(.id>=1009)|.ms' "$doc"
check -r 'select(.status>=999)|.id' "$doc"
delegate -r '.missing' "$doc"

# Exercise a full batch, the following batch and its short tail. A literal
# '},{' in a quoted value must never be taken as an array row boundary.
records() {
    i=1
    while test "$i" -le 13; do
        if test "$i" -eq "$1"; then
            printf '%s\n' "$2"
        else
            printf '{"name":"entry %d","code":%d,"ok":true}\n' "$i" "$i"
        fi
        i=$((i+1))
    done
}
records 7 '{"name":"f},{ake","code":999999999999999,"ok":false}' > "$doc"
{ printf '['; paste -sd, "$doc"; printf ']'; } > "$tmp/array"
check -c '.[]|select(.code>=2)|{ok,code,name}' "$tmp/array"
check -r '.[]|select(.code>=999999999999999)|.name' "$tmp/array"
check -c 'select(.code>=10)|{name,code}' "$doc"

for lane in 5 6 7 8; do
    records "$lane" '{"name":"x","code":0,"ok":false}' > "$doc"
    check -r 'select(.code>=1)|.name' "$doc"
    records "$lane" '{"name":null,"code":99,"ok":null}' > "$doc"
    check -r '.name' "$doc"
    records "$lane" '{"name":"x","code":01,"ok":true}' > "$doc"
    delegate -r '.name' "$doc"
    records "$lane" '{"name":"x","code":1000000000000000,"ok":true}' > "$doc"
    delegate -r '.name' "$doc"
    records "$lane" '{"name":"x","codE":123,"ok":true}' > "$doc"
    delegate -r '.name' "$doc"
done
records 6 "$(printf '{"name":"raw\177byte","code":2,"ok":true}')" > "$doc"
delegate -r '.name' "$doc"
records 6 '{"name":"x","code":99,"ok":null}' > "$doc"
# Whitespace changes are cached only after a successful key match.
sed '2,8s/,"code":/,  "code" : /' "$doc" > "$tmp/spaced"
check -r '.code' "$tmp/spaced"
sed '5s/"code"/"CoDe"/' "$tmp/spaced" > "$doc"
delegate -r '.name' "$doc"

# Vary row widths around the probe's two ends. Subsequent rows change
# the length of a cached key prefix independently in each batch lane.
for width in 15 16 17 46 47 48 4097; do
    {
        printf '{"text":"%32s","n":100}\n' a
        printf '{"text":"%*s","n":101}\n' "$width" x
        printf '{"text":"%32s","n":102}\n' b
        printf '{"text":"suffix },{ in fourth row","n":103}\n'
        printf '{"text":"one", "n":104}\n{"text":"two",   "n" :105}\n'
        printf '{"text":"three","n":      106}\n{"text":"four", "n":107}\n'
        printf '{"text":"long enough for the last prefix and digit probes","n":108}\n'
    } > "$doc"
    check -c 'select(.n>=100)|{n,text}' "$doc"
done
sed '8s/107}/107,/' "$doc" > "$tmp/badend"
delegate -r '.text' "$tmp/badend"
sed '7s/"n"/"m"/' "$doc" > "$tmp/badkey"
delegate -r '.text' "$tmp/badkey"
sed '7s/106/"different type"/' "$doc" > "$tmp/change"
check -r '.n' "$tmp/change"

# Repair shrinks the prefix before a mixed field type forces scalar replay.
printf '%s\n' '{"n": 1,"x":0}' '{"n":2,"x":"a"}' '{"n":3,"x":0}' \
    '{"n":4,"x":0}' '{"n":5,"x":"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"}' > "$doc"
check -r '.n' "$doc"
printf '%s\n' '{"n":1}' '{"n":     2}' > "$doc"
check -r '.n' "$doc"

# Exercise 16-byte appends, the generic long-key path, separator gaps
# and a batch that falls back to a scalar row and resumes.
{
    printf '['
    for i in 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18; do
        if test "$i" -gt 0; then printf ' \t,\r\n '; fi
        v=$i
        if test "$i" = 4; then v=null; fi
        printf '{"abcdefghijkl":"%*s","abcdefghijklm":%s,"empty":""}' "$i" x "$v"
    done
    printf ']'
} > "$doc"
check -c '.[] | {abcdefghijklm,abcdefghijkl,empty}' "$doc"
check -r '.[] | .abcdefghijkl' "$doc"
check -r '.[] | .empty' "$doc"

# Delete a required separator without touching any object.
sed '1s/,//3' "$doc" > "$tmp/missing-comma"
delegate -r '.[] | .empty' "$tmp/missing-comma"

# A problematic second record must never cause the first output twice.
for tail in \
    '{"level":"a\"b","extra":2}' \
    '{"level":"\u00e9","extra":2}' \
    '{"level":"世界","extra":2}' \
    '{"level":"warn","extra":-5}' \
    '{"level":"warn","extra":1.5}' \
    '{"level":"warn","extra":1000000000000000}' \
    '{"extra":2,"level":"warn"}' \
    '{"level":"ok","level":"dup"}' \
    '{"level":"warn","extra":[1]}' \
    '{"level":"warn","extra":{"b":1}}' \
    '{"level":"warn","other":2}' \
    '{"level":"warn","extra":false,}' \
    '{"level":"warn","extra":01}' \
    '{"level":"warn","extra":trueX}' \
    '{"level":"unterminated' \
    '{"level":"x","extra":2' \
    'garbage'
do
    printf '%s\n%s\n' '{"level":"first","extra":1}' "$tail" > "$doc"
    delegate -r '.level' "$doc"
done
printf '[{"id":1,"status":500},{"id":2,"status":200},]' > "$doc"
delegate -r '.[] | select(.status >= 500) | .id' "$doc"

if test -f build/corpus/events.ndjson && test -f build/corpus/array15m.json; then
    check -r '.[] | select(.status >= 500) | .id' build/corpus/array15m.json
    check -r '.level' build/corpus/events.ndjson
    check -c 'select(.status >= 400) | {id, level, ms}' build/corpus/events.ndjson
fi
echo "cjq strict fast-path and fallback parity passed"
