# Checking compiled x86-64 code

The optional `machine` command proves a theorem about concrete ELF bytes
and the program produced by the ordinary CLean translation. It uses
`HOST_CC` (default `gcc`) on System V x86-64 Linux. FTLC remains the normal
build backend. Its source archive format lacks the ELF function bytes
used here. The examples below were tested with GCC 14.2 and GNU binutils.

Run `make` first. Each command needs a fresh output directory.
`make machine-test` exercises all four profiles, including backend
substitutions and malformed inputs.

## Bootstrapping with linked checks

```sh
./build/clean bootstrap --machine
```

This installs a GCC-built CLean after two generations agree. Each generation checks three sets of symbols against one linked executable. The proofs in `build/current/` refer to the recorded instructions.

| Certificate | Functions on GCC 14.2 | Checked bytes |
| --- | --- | ---: |
| `Scalar/MachineProof.lean` | All 12 scalar definitions | 548 |
| `Bytes/MachineProof.lean` | `cl_copy_name` | 33 |
| `Policy/MachineProof.lean` | `cl_policy` including its inlined helper | 92 |

The [policy proof](PolicyMachine.lean) decodes the state loads and stores, conditional branches and backward jumps. Induction on the input cursor shows that the loop reads only the initialized prefix of the code array and indexes the flags only after checking the ID. The result satisfies the same `Proc.Runs`, frame and acceptance conditions as the [checked procedure](Policy.lean). The model assumes the System V layout with fields at offsets 0, 8, 16 and 24, disjoint live spans, valid addresses and no concurrent writers. The compiler makes real calls to the two outlined functions in this profile. Ordinary FTLC builds keep both functions inline.

Run `make self-test` with this compiler to exercise mutations of the checked artifacts, including the index comparison in the actual machine policy. Use `make bootstrap` to restore the usual build. The standalone checks below leave the installed compiler in place.

## Compiling the scalar core into CLean

```sh
./build/clean machine --unit toolchain/checked.c toolchain/Contracts.lean build/native-core \
  toolchain/frontend.c toolchain/loops.c toolchain/proc.c toolchain/driver.c \
  toolchain/project.c toolchain/bind.c toolchain/machine.c toolchain/bootstrap.c
CLEAN_VERIFY_DIR="$PWD/build/verify" ./build/native-core/clean machine --unit \
  examples/min.c examples/Min.lean build/native-min
```

This checks every function in `toolchain/checked.c`, including the decimal
overflow check, expression precedence, operator spelling and buffer
capacity guards. GCC 14.2 emitted 12 functions occupying 548 bytes.
Other versions may use different instructions or sizes.
The eight host translation units supply the rest of the compiler.
Omit the hosts to check just the scalar object.

1. CLean checks the original source, generated C and Lean definitions,
   syntax tree and contracts. It compiles both C snapshots with
   `-O2`, disables jump tables, switch conversion, alignment padding and
   top-level reordering, then compares the complete objects.
2. The C reader in `machine.c` reads the object directly. It requires a
   contiguous, nonoverlapping sequence of global functions covering all
   of `.text`, with no relocation against that section. It rejects other
   executable sections in the object.
3. For a linked build it locates the same named functions in the executable,
   checks their sizes and relative offsets, checks the file mapping of
   `.text` in an executable `PT_LOAD` segment, and compares each byte.
4. Lean rereads the binary files and checks the proposed ELF layout and
   bytes independently. This check also runs for scalar, copy, policy and
   SIMD proofs. See [the ELF replay](#elf-replay) below.
5. Lean checks `Translation.machine` in `MachineProof.lean`. The theorem
   requires the complete source list to correspond in order to the named
   symbols. Their concatenated bytes must equal the recorded section.
   For every possible input assignment and initial RAX, executing each
   symbol must return the corresponding scalar expression's value.
   `Translation.machine_c17` relates those results to typed C calls for
   both supported 64-bit unsigned ranks. It also covers definedness of
   all scalar subexpressions, including unselected conditional arms.
   Only successful proofs and axiom audits release the linked candidate
   as `clean`.

`verify/MachineUnit.lean` decodes instruction boundaries before symbolic
execution. The model includes RAX, RDI, RSI and RDX, immediate and
register arithmetic, scaled LEA, comparisons, byte writes, zero extension,
conditional moves and unsigned branches. It tracks the flag information
needed for the supported conditions. Missing flags, invalid targets,
unknown encodings, memory operands, calls and paths that fail to return
within the instruction count cause rejection. The proof explores both
outcomes of a conditional branch. The tactic's reduction is checked by
the Lean kernel. Equivalent compiler rewrites can fall outside the decoder
or the proof automation.

## ELF replay

[Elf.lean](verify/Elf.lean) interprets the complete object and, for linked
checks, the complete candidate executable. The C driver supplies section
indices, a displacement and a tree of little-endian 512-byte pages.
While processing `Candidate.lean`, Lean reads each file again and compares
its size and every page with the literal in the certificate.

The kernel checks `Translation.elf` (or `Release.elf` for the bootstrap
policy) by reduction. It recomputes the header and table ranges, text and
symbol table selection, section names and relocation restrictions. It
checks the symbol names, sizes, bindings, section references, addresses
and all instruction bytes against the same definitions used by the
instruction proof. Linked checks also require a unique executable
`PT_LOAD` mapping of the section. Array arithmetic in this checker uses
natural numbers with explicit field and address limits.

Three reusable theorems in `CLean.Elf.Image` explain what follows from
successful checks.

* `contents` establishes the file bounds and the exact sequence of bytes
  starting at the computed file offset.
* `recorded` gives a unique matching symbol record, its section-relative
  range and the exact bytes at its recorded address for each function.
* `linked_bytes` establishes equality of the slices in the two files.

Even in a bootstrap without `--machine`, the release proof checks the
staged C definition of `slice` against the source profile in
`CLean.Elf.Reader`. The actual guard calls the checked scalar `cl_room`.
For all 64-bit inputs, acceptance implies a nonwrapping endpoint at or
before the end of the span. A second accepted slice of that slice stays
inside the original span. This assumes the C span points to live storage
of its stated size, rejection does not return and `size_t` fits in 64 bits.

## A byte-copy loop with a variable count

```sh
./build/clean machine --copy toolchain/bytes.h toolchain/Bytes.lean build/native-copy
```

This profile checks the first counted loop of a header. Its arguments are
a writable byte span, a disjoint read-only byte span and an unsigned count.
The loop must copy one byte at the same index per iteration.
The driver outlines the inline function as a callable symbol in `copy.o`
and compares it with the corresponding object from the original header.
GCC uses `-O2 -fno-tree-loop-distribute-patterns` to keep the copy loop
inside the checked symbol.

`verify/MachineCopy.lean` recognizes the complete basic blocks of the
GCC loop, including the zero-length test, optional alignment NOP, indexed
load and store, increment and both relative jumps. For each allowed count
and arbitrary upper bits of RDX, the proof establishes equality of the
entire resulting heap with `CLean.Loop.run`. The machine model rejects
out-of-span accesses and exhaustion of the iteration budget. The proof
shows execution succeeds within that budget. It assumes live disjoint
windows of at least the requested length with valid pointer arithmetic.

For `cl_copy_name`, GCC 14.2 emitted 33 bytes. The tests run the exported
function for every requested length from 0 through 96 and reject changes
to the stride, destination register or loop target.

## A four-lane packed kernel

```sh
./build/clean machine --simd examples/vector/vector.h examples/vector/Vector.lean build/packed
```

The first kernel must have two disjoint unit-stride float spans, a
read-only input and a writable output, one float coefficient, and an
unsigned count permitting at least four elements. The command specializes
the count to four in `cl_packed4`. It compiles a wrapper against each
header with `-O3 -msse2 -mno-avx -ffp-contract=off`, compares the objects
and checks every byte of `packed.o`. Other kernels in the header still
receive their ordinary source and contract checks.

For `cl_axpy`, GCC 14.2 emitted 20 bytes containing two MOVUPS loads,
a SHUFPS broadcast, MULPS, ADDPS, one MOVUPS store and RET.
`verify/MachineSIMD.lean` decodes the memory addresses, registers,
operations and all four shuffle selectors. It allows packed ADDPS, SUBPS
and MULPS and requires exactly one store to the output followed by RET.

`Translation.machine` proves equality of the whole resulting heap with
`CLean.Vector.run` for four iterations, including every untouched location.
The scalar occupies the low lane of XMM0. The theorem quantifies over all
other initial register contents and over arithmetic with commutative
addition and multiplication. It requires no reassociation.
`Translation.rounded` specializes this result to `CLean.Rounding.ops`
with separate finite binary32 rounding at each operation.

The numerical interpretation assumes round-to-nearest ties-to-even,
gradual underflow and no trapping exceptions. It identifies signed zeros.
Nonfinite inputs and overflow are outside its finite numerical guarantee.
The proof assumes live disjoint four-float windows at RDI and RSI. It
covers the specialization in `packed.o`, leaving other counts, arbitrary
vectorizer output, instruction timing and floating-point status flags
outside this profile.

## A single straight-line scalar function

```sh
./build/clean machine examples/machine/affine.c examples/machine/Affine.lean build/affine
```

This smaller checker in `verify/Machine.lean` accepts one global
`uint64_t` function with at most three arguments. It supports REX.W
register MOV, ADD, SUB, two-operand IMUL, no-displacement SIB LEA
with scale 1, 2, 4 or 8, and a final near RET. The affine example
computes `x * scale + offset` modulo 2^64 in nine bytes with GCC 14.2.

## Replaying a certificate and interpreting the result

```sh
LEAN_PATH=build/verify lean -j2 -s65536 -DwarningAsError=true build/native-core/MachineProof.lean
```

Replay of `MachineProof.lean` checks the embedded files. Only generation
under the name `Candidate.lean` also checks the files on disk. Rebuild to
bind a new binary.
The reader limits ELF files to 4 MiB, 4096 sections and 4096 symbols.
The checked relocatable object may contain up to 4096 code bytes,
128 functions and 1024 bytes per function.

The proof covers accepted ELF evidence. Memory safety of the full C reader,
file handling, proof selection, the System V calling convention, valid
return stack and correspondence between the Lean instruction models and
hardware remain assumptions. The checker does not model instruction fetch, dynamic
relocations, the runtime loader, interrupts or memory changes after checking.
The linked comparison covers the listed symbols on disk. No machine
theorem is inferred for callers, other host functions, the linker, FTLC or
the entire compiler. A failed check may leave diagnostic files and ordinary
build outputs in the requested directory.
