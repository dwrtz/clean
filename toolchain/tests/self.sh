#!/bin/sh
# Mutate the compiler, keeping the source and contracts fixed. Exercise the
# normal build entry point, never a test-only path through the validator.
set -eu
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cc=${CC:-${FTLC:-ftlc}}
export CLEAN_VERIFY_DIR="$PWD/build/verify"
compile_unit() { "$cc" -std=c17 -O2 -Wall -Wextra -Werror -Itoolchain "$@"; }
for unit in checked driver bootstrap project bind machine proc loops; do
    compile_unit -c "toolchain/$unit.c" -o "$tmp/$unit.o"
done

# Parameter names deliberately collide with the canonical v0, v1, ... names.
# Exercise all operators, grouping, left associativity, nested conditionals,
# the maximum unsigned literal, and scope reset between functions.
cat > "$tmp/source.c" <<'C'
#include <stdint.h>
uint64_t cl_fold(uint64_t v1, uint64_t v0, uint64_t v10) {
    return v1 <= v0 ? v1 - v0 - v10 - v1 * v10 :
        ((v1 & v0) ^ 18446744073709551615ULL) | v10;
}
uint64_t cl_choose(uint64_t x, uint64_t xx, uint64_t y) {
    return x == xx ? (x < y ? x : y) :
        x != y ? (xx >= x ? xx : x) :
        xx > y ? xx : 0ULL;
}
uint64_t cl_keep(uint64_t y) {
    return y + 0ULL;
}
C
cat > "$tmp/Spec.lean" <<'LEAN'
theorem cl_fold_spec (a b c : UInt64) :
    cl_fold a b c = (if a ≤ b then ((a - b) - c) - (a * c)
                     else ((a &&& b) ^^^ 18446744073709551615) ||| c) := by rfl
theorem cl_choose_spec (a b c : UInt64) :
    cl_choose a b c =
      (if a = b then (if a < c then a else c) else
       if a ≠ c then (if b ≥ a then b else a) else
       if b > c then b else 0) := by rfl
theorem cl_keep_spec (x : UInt64) : cl_keep x = x := by simp [cl_keep]
LEAN
{ cat "$tmp/source.c"; echo '@'; } > "$tmp/junk.c"
{ cat "$tmp/source.c"; echo ')'; } > "$tmp/leftover.c"

frontend=toolchain/frontend.c
parser=toolchain/parser.h
link_frontend() {
    compile_unit "$1" "$tmp/checked.o" "$tmp/driver.o" "$tmp/bootstrap.o" "$tmp/project.o" "$tmp/bind.o" "$tmp/machine.o" "$tmp/proc.o" "$tmp/loops.o" -o "$tmp/clean"
}
link_frontend "$frontend"
"$tmp/clean" build "$tmp/source.c" "$tmp/Spec.lean" "$tmp/baseline"
code=o
if test -f "$tmp/baseline/input.s"; then code=s; fi
cmp "$tmp/baseline/input.$code" "$tmp/baseline/checked.$code"

# Change a single field after the executable checker has accepted the input.
# Require the specific failed equality, so a broken import or syntax error
# cannot pass for evidence that Lean detected the change.
reject_certificate() {
    original="$tmp/baseline/Translation.lean"
    altered="$tmp/$1.lean"
    sed "$2" "$original" > "$altered"
    if cmp -s "$original" "$altered"; then
        echo "Missing certificate mutation site for $1" >&2
        exit 1
    fi
    status=0
    LEAN_PATH=build/verify "${LEAN:-lean}" -j2 -s65536 -DwarningAsError=true \
        "$altered" >"$tmp/log" 2>&1 || status=$?
    if [ "$status" -ne 1 ] || [ "$(grep -c 'error:' "$tmp/log")" != 1 ] ||
       ! grep -Fq 'error: Tactic `rfl` failed' "$tmp/log" ||
       ! grep -Fq "⊢ $3" "$tmp/log"; then
        echo "Expected Lean to reject $1 at $3" >&2
        cat "$tmp/log" >&2
        exit 1
    fi
    echo "Lean rejected altered $1"
}
validation_goal='CLean.validate src tokens ast native defs = Except.ok program'
reject_certificate obligation-order '/^theorem obligations /s/"cl_fold_spec"/"cl_keep_spec"/' 'List.map (fun fn => (fn.name ++ "_spec", fn.params.length)) program'
reject_certificate tokens '/^def tokens :=/s/"H/"L/' "$validation_goal"
reject_certificate trace '/^def ast :=/s/arg 0/arg 1/' "$validation_goal"
reject_certificate term '/^def termBytes :=/s/\.add/.sub/' 'termBytes = CLean.Visitor.termUnit program'
reject_certificate native '/^def native :=/s/v0 + 0ULL/v0 + 1ULL/' "$validation_goal"
reject_certificate cl_keep '/^def cl_keep /s/(0 : UInt64)/(1 : UInt64)/' \
    'cl_keep (ρ 0) = CLean.Expr.eval ρ program[2].body'

for extra in junk leftover; do
    if "$tmp/clean" build "$tmp/$extra.c" "$tmp/Spec.lean" "$tmp/$extra" >"$tmp/log" 2>&1; then
        echo "Unmodified parser ignored trailing input" >&2
        exit 1
    fi
    grep -q 'checked C byte' "$tmp/log" || { cat "$tmp/log" >&2; exit 1; }
done

reject_mutant() {
    name=$1
    reason=$2
    source=${4:-source}
    out="$tmp/$name"
    # The quoted parser include resolves beside the temporary frontend.
    # Start each mutation from clean copies of both source files.
    sed "$3" "$frontend" > "$tmp/mutant.c"
    sed "$3" "$parser" > "$tmp/parser.h"
    if cmp -s "$frontend" "$tmp/mutant.c" && cmp -s "$parser" "$tmp/parser.h"; then
        echo "Missing mutation site for $name" >&2
        exit 1
    fi
    link_frontend "$tmp/mutant.c"
    if "$tmp/clean" build "$tmp/$source.c" "$tmp/Spec.lean" "$out" >"$tmp/log" 2>&1; then
        echo "Incorrectly accepted $name" >&2
        exit 1
    fi
    # A parser crash, a contract failure, or an object mismatch isn't enough.
    if ! grep -Fq "translation rejected: $reason" "$tmp/log"; then
        echo "Wrong rejection for $name" >&2
        cat "$tmp/log" >&2
        exit 1
    fi
    if [ "$name" = token-only ]; then
        for file in input.c parse.trace checked.c Definitions.lean; do
            cmp "$tmp/baseline/$file" "$out/$file"
        done
        if cmp -s "$tmp/baseline/tokens.trace" "$out/tokens.trace"; then
            echo "Token mutation had no effect" >&2
            exit 1
        fi
    fi
    for file in clean checked.o input.o; do test ! -e "$out/$file"; done
    echo "Translation checker rejected $name"
}

reject_mutant precedence 'parser trace' 's/unsigned precedence=(unsigned)cl_prec(op);/unsigned precedence=op==42 ? 6 : (unsigned)cl_prec(op);/'
reject_mutant associativity 'parser trace' 's/expr(s,right,child)/expr(s,precedence,child)/'
reject_mutant literal 'parser trace' 's/\.op=NUM,\.value=value/.op=NUM,.value=value^1/'
reject_mutant argument 'parser trace' 's/\.op=ARG,\.value=i/.op=ARG,.value=(i+1)%s->args.used/'
reject_mutant trailing-byte 'source spelling' 's/while (peek(s)) {/while (peek(s) \&\& current(s)!=64) {/' junk
reject_mutant trailing-token 'source grammar' 's/while (peek(s)) {/while (peek(s) \&\& current(s)!=41) {/' leftover
reject_mutant dropped-definition 'parser trace' 's/while (peek(s)) {/while (peek(s) \&\& audit->count<2) {/'
reject_mutant token-only 'token trace' "/consume(s,1,n ?/s/'I'/'L'/"
reject_mutant c-only 'C generator' 's/cl_spelling(op,lean)/cl_spelling(!lean \&\& op==316 ? 318 : op,lean)/'
reject_mutant lean-only 'Lean generator' 's/operator_text(out,n->op,lean)/operator_text(out,lean \&\& n->op==317 ? 289 : n->op,lean)/'
# Both targets use subtraction in cl_keep. Optimizing the two expressions
# gives the same instructions, and the same contract holds for y + 0 and y - 0.
reject_mutant both-targets 'C generator' 's/cl_spelling(op,lean)/cl_spelling(op==43 ? 45 : op,lean)/'
reject_mutant trace-only 'parser trace' '/"arg %" PRIu64/s/,n->value);/,n->value^1);/'

# Break only the C certificate emitter. The independently verified source,
# prefix tree, C, Lean definitions and obligation names must stay unchanged.
sed 's/return "\.add";/return ".sub";/' "$frontend" >"$tmp/mutant.c"
cp "$parser" "$tmp/parser.h"
link_frontend "$tmp/mutant.c"
out="$tmp/term-only"
if "$tmp/clean" build "$tmp/source.c" "$tmp/Spec.lean" "$out" >"$tmp/log" 2>&1; then
    echo 'Accepted the wrong C-generated certificate term' >&2
    exit 1
fi
grep -Fq "translation rejected: syntax tree term" "$tmp/log" || { head -16 "$tmp/log" >&2; exit 1; }
for file in tokens.trace parse.trace checked.c Definitions.lean; do
    cmp "$tmp/baseline/$file" "$out/$file"
done
for file in Translation.lean Checked.lean clean checked.o input.o; do test ! -e "$out/$file"; done
echo 'Lean rejected the altered native syntax tree term'
