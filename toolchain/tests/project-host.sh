#!/bin/sh
# Exercise both closing transitions, including failures after a prior success.
set -eu
bin=${1:-./build/clean}
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
printf '%s\n' 'theorem first : True := trivial' 'theorem second : True := trivial' >"$t/base.lean"
printf '%s\n' 'theorem pinned : True := trivial' '#print axioms pinned' >"$t/pinned.lean"
digest=$(sha256sum "$t/pinned.lean" | cut -c1-64)
cat >"$t/plain" <<'PROJ'
# Two distinct requirement lines accumulate in the same module.
module Normal.lean
append base.lean
require - first
require - second
audit
PROJ
cat >"$t/embedded" <<PROJ
module Pinned.lean
append pinned.lean
digest $digest
audit-embedded - 1
PROJ
cat "$t/plain" "$t/embedded" >"$t/test.clean"
"$bin" verify "$t/test.clean" "$t/good"
grep -qx '2 checked units and modules' "$t/good/verified"
test ! -e "$t/good/.verified"
reject() {
    if "$bin" verify "$t/test.clean" "$t/$1" >"$t/log" 2>&1; then
        echo "accepted invalid project $1" >&2; exit 1
    fi
    test ! -e "$t/$1/verified"
    test ! -e "$t/$1/.verified"
    grep -Fq "$2" "$t/log" || { head -15 "$t/log"; exit 1; }
}
cat "$t/plain" >"$t/test.clean"
echo 'module Unfinished.lean' >>"$t/test.clean"
reject open 'incomplete verification project'
echo audit >>"$t/test.clean"
reject unchecked 'module has no obligations'
sed '/^digest/i\
require - pinned
' "$t/embedded" >"$t/test.clean"
reject mixed 'embedded audits need a digest and no require'
sed '/^audit-/i\
require - pinned
' "$t/embedded" >"$t/test.clean"
reject late 'expected audit after digest'
printf '%s\n' 'module Top.lean' 'unit Nested a.c B.lean' >"$t/test.clean"
reject nested 'invalid module directive'
printf '%s\n' 'module Top.lean' 'flow bad' >"$t/test.clean"
reject arity 'invalid module directive'
printf '%s\n' 'module Top.lean' 'require -' >"$t/test.clean"
reject empty 'invalid module directive'

# Removing a call changes the reviewed control context. Changing a numeric
# guard preserves that context but must fail the *actual* arity theorem.
cp toolchain/ProjectBindings.clean "$t"
sed 's/finish_module(&p,args,0);/p.stream=NULL;/' toolchain/project.c >"$t/project.c"
if "$bin" bind "$t" ProjectBindings.clean "$t/bad.lean" >"$t/log" 2>&1; then
    echo 'accepted a skipped audit' >&2; exit 1
fi
grep -q 'unreviewed C context' "$t/log"
sed '/!strcmp(op,"require")/s/n>=3/n>=2/' toolchain/project.c >"$t/project.c"
"$bin" bind "$t" ProjectBindings.clean "$t/terms"
{
    cat toolchain/ProjectImports.lean "$t/terms"
    sed '/^private def body/,$d' toolchain/ProjectProof.lean
    echo 'end CLean.Project'
} >"$t/Arity.lean"
if "${LEAN:-lean}" -j2 -s65536 -DwarningAsError=true "$t/Arity.lean" >"$t/log" 2>&1; then
    echo 'accepted a require without any goals' >&2; exit 1
fi
grep -Fq 'omega could not prove' "$t/log" || { head -15 "$t/log"; exit 1; }
echo 'Checked project receipts, both audit modes, and rejected altered control and argument guards'
