#!/bin/sh
# Exercise the real C frontend, kernel checker, user contracts and linked host.
set -eu
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
export LEAN_PATH="$PWD/build/verify"
"${LEAN:-lean}" -j2 -DwarningAsError=true toolchain/tests/LoopNumericCases.lean
bin=./build/clean
"${LEAN:-lean}" -j2 -DwarningAsError=true toolchain/tests/RoundingCases.lean
"$bin" verify examples/vector/project.clean "$t/rounded"
src=examples/vector/vector.h
proof=examples/vector/Vector.lean
"$bin" build "$src" "$proof" "$t/good" examples/vector/main.c
"$t/good/clean"
if test -f "$t/good/input.s"; then
    cmp "$t/good/input.s" "$t/good/checked.s"
    grep -q '^cl_axpy:$' "$t/good/checked.s"
    grep -q '^cl_mix:$' "$t/good/checked.s"
else
    cmp "$t/good/input.o" "$t/good/checked.o"
fi

reject() {
    sed "$2" "$src" > "$t/edit.h"
    if cmp -s "$src" "$t/edit.h"; then echo "Missing $1 mutation" >&2; exit 1; fi
    if "$bin" build "$t/edit.h" "$proof" "$t/$1" >"$t/log" 2>&1; then
        echo "Accepted vector mutation $1" >&2; exit 1
    fi
    grep -Fq "$3" "$t/log" || { head -15 "$t/log"; exit 1; }
    test ! -e "$t/$1/checked.h"
    test ! -e "$t/$1/checked.o"
}
reject duplicate 's/scalar alpha/scalar x/' 'duplicate identifier'
reject wrong-type 's/float alpha/uint32_t alpha/' 'loop C byte'
reject unknown 's/alpha \* x/other * x/' 'unknown buffer'
reject side-effect 's/alpha \* x/alpha++ * x/' 'loop C byte'
reject split 's/+=/+ =/' 'loop C byte'
reject recursion 's/alpha \* x/((((((((((((((((((((((((((((((((((((alpha * x/' 'too deep'
reject lane 's/x\[i \* step\]/x[i * step + 1u]/' 'safe = true'
test ! -e "$t/lane/Checked.lean"
# This valid, safe C kernel must still fail the independent AXPY contract.
reject operation 's/+=/-=/' 'Checked.lean:'
grep -q "'Translation.verified'" "$t/operation/translation.log"
echo 'Rejected malformed, unsafe and mathematically incorrect vector kernels'
