#!/bin/sh
# Native x86-64 ELF checker, including adversarial backend substitutions.
set -eu
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
bin=./build/clean
export LEAN_PATH="$PWD/build/verify"
"$bin" machine examples/machine/affine.c examples/machine/Affine.lean "$t/affine"
"$bin" machine examples/machine/difference.c examples/machine/Difference.lean "$t/difference"
for unit in affine difference; do
    cmp "$t/$unit/input.o" "$t/$unit/checked.o"
    test -s "$t/$unit/MachineProof.lean"
    grep -q "'Translation.machine'" "$t/$unit/machine.log"
done

# Feed identical but incorrect objects to both builds. Object comparison
# passes, so these rejections must come from the additional machine gate.
cat >"$t/backend" <<'WRAPPER'
#!/bin/sh
set -eu
while test "$#" -gt 1; do
    if test "$1" = -o; then cp "$SUBSTITUTE" "$2"; exit; fi
    shift
done
exit 1
WRAPPER
chmod +x "$t/backend"
reject() {
    if HOST_CC="$t/backend" SUBSTITUTE="$t/wrong.o" "$bin" machine \
        examples/machine/difference.c examples/machine/Difference.lean "$t/$1" >"$t/log" 2>&1; then
        echo "Accepted $1" >&2; exit 1
    fi
    grep -Fq "$2" "$t/log" || { head -20 "$t/log"; exit 1; }
    cmp "$t/$1/checked.o" "$t/wrong.o"
    test ! -e "$t/$1/MachineProof.lean"
}
assemble() {
    as --64 -o "$t/wrong.o" <<ASM
.text
.globl cl_difference
.type cl_difference,@function
cl_difference:
    movq %rdi, %rax
    $1
.size cl_difference, .-cl_difference
${2-}
ASM
}
assemble 'addq %rsi, %rax; ret'
reject opcode 'Candidate.lean:'
assemble 'subq %rdx, %rax; ret'
reject register 'Candidate.lean:'
assemble 'subq %rsi, %rax'
reject truncated 'Candidate.lean:'
assemble 'subq %rsi, %rax; ret; nop'
reject trailing 'Candidate.lean:'
assemble 'subq %rsi, %rax; ret' 'nop'
reject uncovered 'one global function covering .text'
assemble 'subq $missing, %rax; ret'
reject relocation 'relocations in .text'
head -c 64 "$t/difference/checked.o" > "$t/wrong.o"
reject short 'ELF range outside object'
echo 'Rejected altered opcodes, registers, returns, trailing data, relocations and truncated ELF'
