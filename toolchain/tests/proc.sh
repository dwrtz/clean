#!/bin/sh
set -eu
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
bin=./build/clean
base=examples/procedure
export LEAN_PATH="$PWD/build/verify"
"$bin" build "$base/state.h" "$base/State.lean" "$t/good" "$base/main.c"
cmp "$base/state.h" "$t/good/checked.h"
"$t/good/clean"
reject_translation() {
    sed "$1" "$t/good/Translation.lean" >"$t/Edit.lean"
    if "${LEAN:-lean}" -j2 -s65536 -DwarningAsError=true "$t/Edit.lean" >"$t/log" 2>&1; then
        echo "Accepted altered procedure certificate $1" >&2; exit 1
    fi
    grep -Fq "$2" "$t/log" || { head -15 "$t/log"; exit 1; }
}
reject_translation '/^def src /s/1ULL/2ULL/' 'tokens src'
reject_translation '/^def emitted /s/static inline/static  inline/' 'program.render'
reject_translation '/^def cl_fill /s/functions\[1\]/functions[0]/' 'program.functions'

# These are all syntactically valid. Failure must come from contract checking.
reject_contract() {
    if "$bin" build "$2" "$3" "$t/$1" >"$t/log" 2>&1; then
        echo "Accepted altered procedure $1" >&2; exit 1
    fi
    grep -q "'Translation.verified'" "$t/$1/translation.log"
    grep -Fq "$4" "$t/log" || { head -15 "$t/log"; exit 1; }
    test ! -e "$t/$1/checked.h"
    test ! -e "$t/$1/checked.o"
}
sed 's/s->data\[s->left\] =/s->data[(s->left + 1ULL)] =/' "$base/state.h" >"$t/wrong.h"
reject_contract offbyone "$t/wrong.h" "$base/State.lean" 'Checked.lean:'
sed 's/while (s->left !=/while (s->left ==/' "$base/state.h" >"$t/guard.h"
reject_contract guard "$t/guard.h" "$base/State.lean" 'Checked.lean:'
sed '/^theorem cl_sample_spec/,$d' "$base/State.lean" >"$t/vacuous.lean"
echo 'theorem cl_sample_spec : cl_sample = cl_sample := rfl' >>"$t/vacuous.lean"
reject_contract wrongtype "$base/state.h" "$t/vacuous.lean" 'expected Total Translation.program'
sed '/^theorem cl_sample_spec/,$d' "$base/State.lean" >"$t/premise.lean"
cat >>"$t/premise.lean" <<'LEAN'
theorem cl_sample_spec : False → Total Translation.program cl_sample
    admissible (fun _ _ => True) := False.elim
LEAN
reject_contract premise "$base/state.h" "$t/premise.lean" 'expected Total Translation.program'
echo 'Rejected changed procedure source, output, bindings, guards, writes and contract shape'
