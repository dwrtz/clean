#!/bin/sh
set -eu
bin=./build/clean
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
"$bin" build examples/min.c examples/Min.lean "$t/min"
code=o
if test -f "$t/min/input.s"; then code=s; fi
cmp "$t/min/input.$code" "$t/min/checked.$code"
# Exercise the parser with normal C operator precedence, unsigned wraparound,
# conditionals and the largest permitted literal, independently of the seed.
cat > "$t/word.c" <<'C'
#include <stdint.h>
uint64_t cl_words(uint64_t x, uint64_t y) {
    return x != y ? (((1ULL + x * 3ULL) & y) ^ 18446744073709551615ULL) | 4ULL :
        (x > 0ULL ? x - 1ULL : 0ULL);
}
C
cat > "$t/word.lean" <<'LEAN'
theorem cl_words_spec (x y : UInt64) :
    cl_words x y = (if x ≠ y then (((1 + x * 3) &&& y) ^^^ 18446744073709551615) ||| 4
    else if x > 0 then x - 1 else 0) := by rfl
LEAN
"$bin" build "$t/word.c" "$t/word.lean" "$t/word"
rejected() {
    name=$1
    if "$bin" build "$2" "$3" "$t/$name" >"$t/$name.log" 2>&1; then
        echo "incorrectly accepted $name" >&2
        exit 1
    fi
    grep -Eq "$4" "$t/$name.log" || { cat "$t/$name.log" >&2; exit 1; }
    test ! -e "$t/$name/clean"
    echo "Rejected $name"
}
sed 's/<= 9ULL ? 1ULL : 0ULL/<= 9ULL ? 1ULL : 2ULL/' toolchain/checked.c > "$t/truth.c"
rejected wrong-truth-value "$t/truth.c" toolchain/Contracts.lean 'omega could not prove'
sed 's/x <= y/x >= y/' examples/min.c > "$t/bad.c"
rejected reversed "$t/bad.c" examples/Min.lean 'error'
echo 'theorem cl_min_spec : True := trivial' > "$t/vacuous.lean"
rejected unrelated examples/min.c "$t/vacuous.lean" 'must mention'
cat > "$t/axiom.lean" <<'LEAN'
axiom bad (x : UInt64) : cl_min x x = 0
theorem cl_min_spec (x : UInt64) : cl_min x x = 0 := bad x
LEAN
rejected axiom examples/min.c "$t/axiom.lean" 'unexpected declaration or axioms'
bad_expr() {
    printf '#include <stdint.h>\nuint64_t cl_min(uint64_t x,uint64_t y){return %s;}\n' "$2" > "$t/bad.c"
    rejected "$1" "$t/bad.c" examples/Min.lean 'checked C byte'
}
bad_expr overflow '18446744073709551616ULL'
bad_expr octal '077ULL'
bad_expr wrong-width '20U'
bad_expr shift 'x << y'
bad_expr side-effect 'x++'
bad_expr comparison 'x < y'
bad_expr unknown 'z'
bad_expr call 'cl_min(x,y)'
bad_expr comment 'x /* hidden */'
bad_expr bad-type 'x < y ? x : (x > y)'
printf '\0' >> "$t/bad.c"
rejected embedded-NUL "$t/bad.c" examples/Min.lean 'invalid text'
