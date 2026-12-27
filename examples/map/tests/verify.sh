#!/bin/sh
# Run from the repository root. All builds use the snapshot checked by CLean.
set -eu
unset CPATH C_INCLUDE_PATH CPLUS_INCLUDE_PATH CCC_OVERRIDE_OPTIONS GCC_EXEC_PREFIX COMPILER_PATH
unset LEAN_PATH LEAN_SRC_PATH

fail() { echo "Map replay failed: $*" >&2; exit 1; }
if test "$#" != 1 && ! { test "$#" = 2 && test "$2" = --exact; }; then
    fail "usage: $0 CLEAN [--exact]"
fi
clean=$1
lean=${LEAN:-lean}
cc=${CC:-${FTLC:-ftlc}}
target=-m64
mode=-ffreestanding
headers=-Wall
emit=-c
suffix=o
timer=
if test "$#" = 2; then
    cc=${CLANG:-clang-19}
    test "$("$cc" --version | head -n 1)" = 'Debian clang version 19.1.7 (3+b1)' ||
        fail "exact replay requires Debian Clang 19.1.7 (3+b1)"
    target=--target=x86_64-unknown-linux-gnu
    headers=-nostdlibinc
elif test "${cc##*/}" = ftlc || test "$cc" = "${FTLC:-ftlc}"; then
    mode=-Wextra
    emit=-S
    suffix=s
    # FTLC 0.4.28 omits this Linux clock_nanosleep flag in time.h.
    timer=-DTIMER_ABSTIME=1
fi
"$lean" --version | grep -Fq 'version 4.24.0,' || fail "expected Lean 4.24.0"
case $cc in /*) ;; */*) cc=$PWD/$cc ;; esac
case $lean in /*) ;; */*) lean=$PWD/$lean ;; esac
export LEAN="$lean"

tmp=$(mktemp -d)
case $tmp in /*) ;; *) tmp=$PWD/$tmp ;; esac
trap 'rm -rf "$tmp"' EXIT
"$clean" verify examples/map/project.clean "$tmp/work"

# Challenge both links in the digest chain. Even replacing the digest in
# SHA256SUMS must not authorize a new schedule.
reject_change() {
    if "$clean" verify "$tmp/bad/project.clean" "$tmp/$1" >"$tmp/error" 2>&1; then
        fail "accepted changed $2"
    fi
    if ! grep -Fq "digest mismatch: $2" "$tmp/error"; then
        cat "$tmp/error" >&2
        fail "expected rejection for $2"
    fi
    test ! -e "$tmp/$1/Checked.olean" || fail "compiled changed $2"
}
cp -R "$tmp/work/source" "$tmp/bad"
cp examples/map/project.clean "$tmp/bad/"
sed 's/| \.standard => 4/| .standard => 3/' "$tmp/work/source/proof/Schedule.lean" \
    >"$tmp/bad/proof/Schedule.lean"
reject_change schedule proof/Schedule.lean
(
    cd "$tmp/bad"
    replacement=$(sha256sum proof/Schedule.lean)
    sed "s|^.*  proof/Schedule[.]lean$|$replacement|" SHA256SUMS >updated
    mv updated SHA256SUMS
    sha256sum --quiet --strict -c SHA256SUMS
)
reject_change manifest SHA256SUMS

cd "$tmp/work/source"
# FTLC stores source text in objects. Compare its full machine listings at
# the same input path and guard against empty or incomplete listings.
worker() {
    "$cc" "$target" -std=c17 -O3 -fno-lto "$mode" "$headers" -pedantic-errors \
        -Werror -Werror=return-type "$emit" unit.c -o "$1"
}
cp tests/unit.c unit.c
worker "unit.$suffix"
test "$(grep -c '^/\*@ contract ' tests/unit.c)" = 3 || fail "expected three contract comments"
sed 's|/\*@ contract [^*]*\*/||g' tests/unit.c >unit.c
if grep -q '/\*@ contract ' unit.c; then fail "contract erasure"; fi
worker "erased.$suffix"
cmp "unit.$suffix" "erased.$suffix"
if test "$emit" = -S; then
    for label in table_put table_get table_destroy; do
        grep -Fxq "$label:" unit.s || fail "missing $label in listing"
    done
fi

compile() {
    "$cc" "$target" -std=c17 -O3 -fno-lto -pthread -Wall -Wextra -Werror -Iinclude "$@"
}
cat >probe.c <<'EOF'
#include "runtime/delayed_map.c"
#include <stdio.h>
int main(void) {
    printf("%d %d %d %d\n", INIT_DIV, COPY_DIV, INIT_STEP, COPY_STEP);
}
EOF
compile -c runtime/dispatch.c -o dispatch.o
profile=0
for object in delayed_map.o fast.o smooth.o; do
    compile -DCM_PROFILE="$profile" probe.c -o probe
    ./probe >>c.widths
    compile -DCM_PROFILE="$profile" -c runtime/delayed_map.c -o "$object"
    compile examples/delayed.c "$object" -o demo
    ./demo >out
    cmp out tests/delayed-demo.txt
    compile examples/dispatch.c "$object" dispatch.o -o dispatcher $timer
    ./dispatcher >out
    cmp out tests/dispatch-demo.txt
    compile -DCM_PROFILE="$profile" -DCM_TEST_HOOKS tests/delayed_cases.c runtime/delayed_map.c -o cases
    ./cases >>c.trace
    profile=$((profile + 1))
done
if test "$#" = 2; then
    sha256sum --quiet --strict -c tests/objects.sha256
    echo "Map replay matched all five historical objects."
fi
cp ../Checked.lean .
sha256sum --quiet --strict -c tests/replay.sha256
test "$(wc -l <c.trace)" -eq 82944 || fail "unexpected trace length"

# Execute the schedule and workload functions from the exact audited module.
cat >Widths.lean <<'EOF'
import Checked
open Inc
def main : IO Unit := do
  for cfg in [Mode.standard, .fast, .smooth] do
    IO.println s!"{initDiv cfg} {copyDiv cfg} {initStep cfg} {copyStep cfg}"
EOF
export LEAN_PATH="$PWD/.."
"$lean" --run Widths.lean >lean.widths
cmp c.widths lean.widths
echo 'import Checked' >Cases.lean
cat tests/DelayedCases.lean >>Cases.lean
"$lean" --run Cases.lean >lean.trace
cmp c.trace lean.trace
echo "Map replay passed for all three profiles and 82,944 C/Lean trace entries."
