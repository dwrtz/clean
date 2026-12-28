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
