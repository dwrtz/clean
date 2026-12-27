#!/bin/sh
set -eu
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
bin=./build/clean
"$bin" verify examples/project.clean "$t/multi"
for name in Bounds Fill BoundedFill BorrowFill; do test -s "$t/multi/$name.olean"; done
grep -q "'BoundedFill.fills_prefix'" "$t/multi/BoundedFill.log"
grep -q "'fillBorrow'" "$t/multi/BorrowFill.log"
test -s "$t/multi/verified"
if "$bin" verify examples/project.clean "$t/multi" >"$t/log" 2>&1; then exit 1; fi
grep -q 'fresh output directory' "$t/log"

cat >"$t/input.lean" <<'LEAN'
namespace Sample
theorem unit : True := trivial
def value : Nat := 42
axiom assumption : False
theorem bad : False := assumption
end Sample
LEAN
cat >"$t/second.lean" <<'LEAN'
import First
theorem reuse : True := Sample.unit
LEAN
# Check ordinary module imports without any C units.
digest=$(sha256sum "$t/input.lean" | cut -c1-64)
cat >"$t/test.clean" <<PROJ
pin $digest input.lean
module First.lean
append input.lean
require Sample unit
digest $digest
audit
module Second.lean
append second.lean
require - reuse
audit
PROJ
"$bin" verify "$t/test.clean" "$t/simple"
test -s "$t/simple/verified"
cmp "$t/input.lean" "$t/simple/First.lean"
# The source directive contributes only a string. Preserve C quoting,
# UTF-8, backslashes, tabs and CRLF, even for text resembling Lean code.
printf 'λ\011"\\\015\012#error\012' >"$t/quoted.c"
cat >"$t/quote.lean" <<'LEAN'
theorem exactInput : captured = "λ\x09\"\\\x0d\n#error\n" := rfl
LEAN
cat >"$t/source.clean" <<'PROJ'
module SourceCase.lean
source captured quoted.c
append quote.lean
require - exactInput
audit
PROJ
"$bin" verify "$t/source.clean" "$t/quoted"
test -s "$t/quoted/verified"
reject() {
    printf '%b\n' "$2" > "$t/bad.clean"
    if "$bin" verify "$t/bad.clean" "$t/$1" >"$t/log" 2>&1; then
        echo "Accepted invalid project $1" >&2; exit 1
    fi
    grep -Fq "$3" "$t/log" || { head -15 "$t/log"; exit 1; }
    test ! -e "$t/$1/verified"
}
part='module Test.lean\nappend input.lean\n'
wrong=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
reject missing "$part" 'incomplete verification project'
reject empty "$part"'audit' 'no obligations'
reject duplicate "$part"'require Sample unit unit\naudit' 'duplicate declaration'
reject forged "$part"'require Sample bad\naudit' 'invalid Lean audit'
reject value "$part"'require Sample value\naudit' 'required theorem'
reject imported "$part"'require Nat add_comm\naudit' 'expected Nat.add_comm in Test'
reject traversal 'module First.lean\nappend ../input.lean' 'invalid input path'
ln -s input.lean "$t/sub.lean"
reject symlink 'module First.lean\nappend sub.lean' 'expected regular project input'
reject badpin "pin $wrong input.lean" 'digest mismatch'
reject baddigest "$part""require Sample unit\ndigest $wrong\naudit" 'digest mismatch'
reject late "$part""digest $digest\nnewline" 'expected audit after digest'
reject unpinned "$part"'audit-embedded Sample 1' 'embedded audits need a digest'
reject count "$part""digest $digest\naudit-embedded Sample 1" 'embedded audit count mismatch'
reject command 'exec hello' 'invalid project directive'
reject illegal 'module Foo.Bar.lean' 'expected Module.lean'
reject checker "module Proc.lean" "module already exists"
reject core "module Lean.lean" "reserved module"
reject duplicateModule "$part"'require Sample unit\naudit\nmodule Test.lean' "module already exists"
reject badsource 'module Test.lean\nsource x.y quoted.c' 'invalid name'
reject escape 'module Test.lean\nsource text ../quoted.c' 'invalid input path'
reject sourceLink 'module Test.lean\nsource text sub.lean' 'expected regular project input'
reject noUnits '# no checks' 'incomplete verification project'
echo 'Composed independent C contracts and rejected 22 invalid projects'
