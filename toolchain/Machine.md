# Checking x86-64 object bytes

The optional machine checker proves a return-value theorem about concrete
bytes from a freshly compiled object. Run from the repository root on
System V x86-64 Linux with an ELF-producing host compiler.

```sh
make
./build/clean machine examples/machine/affine.c examples/machine/Affine.lean build/affine
LEAN_PATH=build/verify lean -DwarningAsError=true build/affine/MachineProof.lean
```

The last argument to `clean machine` must be a new directory.
`make machine-test` runs both examples and checks that substituted ELF
objects with a different opcode, wrong input register, missing return,
trailing NOP, uncovered bytes, text relocation or truncated section
table are rejected. These tests additionally use the GNU assembler.

## What is checked

1. The native command invokes the normal scalar `clean build` path using
   `HOST_CC` (default `gcc`). FTLC remains the toolchain default. Its
   source-archive object format does not supply the ELF function bytes
   required here.
2. Original and generated object files must compare equal. The native
   reader in `machine.c` checks little-endian ELF64 section and
   symbol-table bounds directly, without a disassembler. It
   checks for one global function at offset zero, with size equal to the
   entire `.text` section, and no relocation in that section. It emits
   the complete section as a list of bytes and carries the actual symbol
   name into Lean.
3. The checker copies the declarations in the existing `Translation.lean`
   into a new certificate.
   `Translation.machine` ties those bytes and that symbol to the same
   accepted syntax tree as the original source, emitted C and Lean
   definitions. For **every** input assignment and initial RAX, the Lean
   decoder and register semantics must reduce to the tree's result.
   The certificate is published as `MachineProof.lean` after this proof
   and its axiom audit succeed. A failed machine check can leave the
   ordinary scalar build outputs, which have a separate guarantee.

For example, with GCC 14 the affine function computes
`x * scale + offset` modulo 2^64 with a two-operand IMUL into RDI, a
no-displacement LEA into RAX and RET. Lean consumes all nine bytes.
The difference example uses MOV and SUB. Neither proof samples inputs.

## Scope

Use one scalar `uint64_t` function with at most three arguments per
translation unit. The native reader accepts objects up to 4 MiB, at
most 4096 sections and symbols, and at most 1024 bytes of code.
The executable model in `verify/Machine.lean` accepts
REX.W register MOV, ADD, SUB, two-operand IMUL, and no-displacement SIB
LEA with scale 1, 2, 4 or 8. The register set is RAX, RDI, RSI and RDX.
There must be one final near RET. Branches, memory operands, calls,
padding, alternate instruction forms and unsupported registers fail the
check. A different optimizer or compiler version may emit equivalent
code beyond this fragment. Automatic proof by reduction may also fail on
algebraically equivalent expressions.

The model observes RAX at return. It assumes the System V argument
registers, a valid return address and stack, and the specified instruction
semantics. It does not model flags, instruction fetch, asynchronous events,
linking, loading or the rest of the processor. The C reader and its
association of ELF bytes with the symbol are trusted. Replaying the saved Lean file
checks its embedded bytes. Rebuild to bind a new object. This path does
not establish correctness of other compiled functions or the entire
backend.
