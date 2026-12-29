#!/bin/sh
set -eu
bin=${1:-./build/clean}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
printf 'a' >"$tmp/input.c"
cat >"$tmp/Owner.lean" <<'LEAN'
def Spec (s : String) : Prop := s.length = 1
def other := "b"
theorem nonempty : Spec captured := rfl
LEAN
cat >"$tmp/test.clean" <<'PROJECT'
module Owner.lean
source captured input.c
append Owner.lean
require - nonempty
audit
module Agent.lean
append Agent.lean
oblige proof Spec captured
audit
PROJECT
try_proof() {
    printf 'import Owner\n%s\n' "$2" >"$tmp/Agent.lean"
    if "$bin" verify "$tmp/test.clean" "$tmp/$1" >"$tmp/log" 2>&1; then
        test "$1" = good && test -s "$tmp/good/verified" || exit 1
    else
        test "$1" != good || { cat "$tmp/log"; exit 1; }
        test ! -e "$tmp/$1/verified"
        grep -Fq "${3:-wrong proposition}" "$tmp/log" || { cat "$tmp/log"; exit 1; }
    fi
}
try_proof good 'theorem proof : Spec captured := rfl'
try_proof weak 'theorem proof : True := trivial'
try_proof premise 'theorem proof (_ : captured = "a") : Spec captured := rfl'
try_proof vacuous 'theorem proof : False → Spec captured := False.elim'
try_proof substitute 'theorem proof : Spec other := rfl'
try_proof axiom 'axiom untrusted : Spec captured
theorem proof : Spec captured := untrusted' 'invalid Lean audit'
echo 'Checked exact proposition, rejected weaker claims, premises, substitution and extra axiom'
