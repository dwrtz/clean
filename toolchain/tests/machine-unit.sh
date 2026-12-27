#!/bin/sh
# Exercise the scalar-unit checker on a real linked CLean compiler.
set -eu
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
bin=./build/clean
export CLEAN_VERIFY_DIR="$PWD/build/verify"
export LEAN_PATH="$CLEAN_VERIFY_DIR"
export REAL="${HOST_CC:-gcc}"
"$bin" machine --unit toolchain/checked.c toolchain/Contracts.lean "$t/core" \
    toolchain/frontend.c toolchain/loops.c toolchain/proc.c toolchain/driver.c \
    toolchain/project.c toolchain/bind.c toolchain/machine.c toolchain/bootstrap.c
cmp "$t/core/input.o" "$t/core/checked.o"
test "$(grep -c '^theorem leaf' "$t/core/MachineProof.lean")" = 12
grep -q "'Translation.machine'" "$t/core/machine.log"
grep -q "'Translation.machine_c17'" "$t/core/machine.log"
"$t/core/clean" machine --unit examples/min.c examples/Min.lean "$t/child"
test -s "$t/child/MachineProof.lean"

# Both sides of each conditional must terminate on instruction boundaries.
cat >"$t/Decoder.lean" <<'LEAN'
import MachineUnit
open CLean.X86
#guard (expand [0x74,0,0xc3]).isNone
#guard (expand [0x48,0x85,0xff,0x74,0xfb,0xc3]).isNone
#guard (expand [0x48,0x83,0xff,5,0x74,1,0xb8,1,0,0,0,0xc3]).isNone
#guard (expand [0x48,0x8b,0x07,0xc3]).isNone
#guard (expand [0x48,0x83,0xff,5,0x0f,0x94,0xc4,0xc3]).isNone
#guard execute [0x48,0x83,0xff,5,0x0f,0x94,0xc0,0xc3]
  (fun i => if i = 0 then 5 else 511) == some 257
#guard execute [0x48,0x83,0xff,5,0x0f,0x94,0xc0,0x0f,0xb6,0xc0,0xc3]
  (fun i => if i = 0 then 5 else 511) == some 1
LEAN
"${LEAN:-lean}" -DwarningAsError=true "$t/Decoder.lean"

# Substitute a same-size ADD for SUB. In the first case both object builds
# are wrong. In the second the linker alone swaps out the verified object.
export FAKE="$t/wrong.o" HOST="$t/host.c"
as --64 -o "$FAKE" <<'ASM'
.text
.globl cl_difference
.type cl_difference,@function
cl_difference:
    movq %rdi,%rax
    addq %rsi,%rax
    ret
.size cl_difference,.-cl_difference
.section .note.GNU-stack,"",@progbits
ASM
echo 'int main(void) { return 0; }' >"$HOST"
cat >"$t/backend" <<'WRAPPER'
#!/bin/sh
set -eu
for arg in "$@"; do
    if test "$arg" = -c && test "$MODE" = link; then exec "$REAL" "$@"; fi
done
while test "$#" -gt 1; do
    if test "$1" = -o; then
        if test "$MODE" = link; then exec "$REAL" "$HOST" "$FAKE" -o "$2"; fi
        cp "$FAKE" "$2"
        exit
    fi
    shift
done
exit 1
WRAPPER
chmod +x "$t/backend"
reject() {
    mode=$1
    needle=$2
    shift 2
    if HOST_CC="$t/backend" MODE="$mode" "$bin" machine --unit \
        examples/machine/difference.c examples/machine/Difference.lean "$t/$mode" \
        "$@" >"$t/log" 2>&1; then
        echo "Accepted wrong code at $mode" >&2; exit 1
    fi
    cmp "$t/$mode/input.o" "$t/$mode/checked.o"
    grep -Fq "$needle" "$t/log" || { head -20 "$t/log"; exit 1; }
    test ! -e "$t/$mode/MachineProof.lean"
    test ! -e "$t/$mode/clean"
}
reject object 'Candidate.lean:'
reject link 'changed linked bytes: cl_difference' "$HOST"
echo 'Rejected changed object code and changed linked bytes'
