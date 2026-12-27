#!/bin/sh
# A parser rejection must happen before proof generation or native compilation.
set -eu
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
base=examples/procedure/state.h
input=$tmp/input.h

fail() {
    echo "Procedure rejection test failed at $name: $1" >&2
    cat "$tmp/log" >&2
    exit 1
}
reject() {
    name=$1
    out=$tmp/$name
    status=0
    ./build/clean build "$input" examples/procedure/State.lean "$out" >"$tmp/log" 2>&1 || status=$?
    test "$status" -eq 1 || fail "exit status $status"
    grep -Fq "$2" "$tmp/log" || fail "missing diagnostic $2"
    for file in Translation.lean Checked.lean checked.h input.o checked.o clean; do
        test ! -e "$out/$file" || fail "published $file"
    done
}
edit() {
    sed "$2" "$base" >"$input"
    if cmp -s "$base" "$input"; then echo "Missing edit site for $1" >&2; exit 1; fi
    reject "$1" "${3:-procedure C byte}"
}
edit fused-keyword 's/static inline/staticinline/'
edit reserved 's/left;/int;/'
edit overlong 's/left;/abcdefghijklmnopabcdefghijklmnopabcdefghijklmnopabcdefghijklmnop;/'
edit duplicate-field 's/\*data;/\*value;/'
edit field-order 's/\*data;/\*data; uint64_t next;/'
edit duplicate-procedure 's/cl_fill/cl_one/'
edit wrong-state 's/\*s)/\*state)/'
edit recursive 's/cl_one(s);/cl_fill(s);/' 'earlier procedure'
edit forward 's/cl_one(s);/cl_sample(s);/' 'earlier procedure'
edit unknown 's/s->left/s->other/' 'unknown state field'
edit pointer-assignment 's/s->data\[s->left\]/s->data/'
edit indexed-scalar 's/s->data\[s->left\]/s->left[1ULL]/'
edit split-arrow 's/s->left/s - > left/'
edit split-comparison 's/!=/! =/'
edit split-suffix 's/1ULL/1 ULL/'
edit suffix-boundary 's/1ULL/1ULL0/'
edit overflow 's/1ULL/18446744073709551616ULL/' 'literal exceeds'
edit octal 's/1ULL/01ULL/' 'leading zero'
edit ungrouped 's/(s->left - 1ULL)/s->left - 1ULL/'
edit unsupported 's/ - / \/ /'
edit logical 's/ - / \&\& /'
edit assignment-in-guard 's/==/=/'
edit missing-else 's/ else {/ {/'
edit comment 's|1ULL|1ULL/* extra */|'
edit truncated '$d'
cat "$base" >"$input"
printf '\0trailer' >>"$input"
reject embedded-nul 'invalid text'
cat "$base" >"$input"
printf '%16385s' '' >>"$input"
reject size 'exceeds 16 KiB'

repeat() {
    n=0
    while test "$n" -lt "$1"; do printf '%s' "$2"; n=$((n+1)); done
}
header='#include <stdint.h>
struct cl_state { uint64_t i; };'
start="$header
static inline void cl_test(struct cl_state *s) {"
{
    printf '#include <stdint.h>\nstruct cl_state {'
    i=0
    while test "$i" -lt 65; do printf 'uint64_t f%s;' "$i"; i=$((i+1)); done
    echo '};'
} >"$input"
reject fields 'field limit'
{
    echo "$header"
    i=0
    while test "$i" -lt 33; do
        echo "static inline void cl_f$i(struct cl_state *s) { s->i=0ULL; }"
        i=$((i+1))
    done
} >"$input"
reject procedures 'procedure limit'
{ echo "$start"; repeat 129 's->i=0ULL;'; echo '}'; } >"$input"
reject statements 'statement limit'
{ echo "$start"; repeat 32 'while (1ULL<2ULL){'; repeat 33 '}'; } >"$input"
reject blocks 'block nesting limit'
{ echo "$start s->i="; repeat 33 '('; printf 0ULL; repeat 33 '+1ULL)'; echo ';}'; } >"$input"
reject expression 'expression nesting limit'
tree=1ULL
for depth in 1 2 3 4 5 6 7 8 9; do tree="($tree+$tree)"; done
echo "$start s->i=$tree;}" >"$input"
reject arena 'expression exceeds arena'

# Exercise the independent Lean replay even for mutations rejected by C.
cat >"$tmp/Tokens.lean" <<'EOF'
import ProcSource
open CLean.Proc
private def scanText (s : String) := tokens ("#include <stdint.h>\n" ++ s)
example : scanText "s -> i <= 1ULL" = scanText "s->i<=1ULL" := by decide
example : scanText "s - > i" ≠ scanText "s->i" := by decide
example : scanText "i < = j" ≠ scanText "i <= j" := by decide
example : scanText "i > = j" ≠ scanText "i >= j" := by decide
example : scanText "i ! = j" ≠ scanText "i != j" := by decide
example : scanText "i = = j" ≠ scanText "i == j" := by decide
example : scanText "1 ULL" ≠ scanText "1ULL" := by decide
example : scanText "1UL L" ≠ scanText "1ULL" := by decide
example : scanText "cl_ one" ≠ scanText "cl_one" := by decide
example : scanText "staticinline" ≠ scanText "static inline" := by decide
EOF
LEAN_PATH=build/verify "${LEAN:-lean}" -j2 -DwarningAsError=true "$tmp/Tokens.lean"
echo 'Rejected malformed procedures, excessive resource use and separated tokens'
