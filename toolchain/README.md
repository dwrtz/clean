# Native CLean bootstrap

CLean is a C17 driver with a checked expression language and a host C backend. It rebuilds its own executable using the same command that compiles the [minimum example](../examples/min.c). Eleven functions in [checked.c](checked.c) have [Lean contracts](Contracts.lean). Each successful build also carries a proof about the parser and both code generators on that input.

## Build the compiler

From the repository root, run `make bootstrap` with GCC, GNU Make, coreutils and Lean 4.24.0. The tested host is x86-64 Linux. Set `CC` and `LEAN` to executable names or absolute paths. With elan, `export LEAN="$(elan which lean)"` selects the actual Lean executable for temporary working directories.

1. The [bootstrap script](bootstrap.sh) builds the independent verification modules from source in an empty directory. The host compiler builds a seed from all five C files.
2. The seed parses the checked unit. It records its expression tree and emits fully parenthesized C and Lean definitions. Lean checks the translation certificate, then checks the function contracts in a separate invocation. The driver audits the axioms of both sets of theorems before compiling any checked object.
3. The captured C and regenerated C must compile to identical optimized objects. The driver links the regenerated object with four host C units. That executable repeats the build from the original sources.
4. Both stages must agree byte for byte on the captured source, trace, contract names, outputs, certificates, audits, checked object and executable. The script installs the second executable as `build/clean` alongside `build/verify/`.

The checked functions classify characters, recognize operators, assign precedence, test available capacity and accumulate decimal constants without overflow. Three of them connect directly to the grammar. For each supported operator, `cl_bind` computes the minimum precedence for the right operand, `cl_test` classifies comparisons and `cl_spelling` supplies the UTF-8 operator bytes for C or Lean. The proofs cover every operator, both target languages and every binding threshold.

## What the translation certificate proves

Two successive compilers can agree on the same mistake. For example, a broken emitter might print `y - 0` for `y + 0` in both languages. The identity contract still holds and the optimizer can produce identical objects. CLean also requires the following evidence for each `clean build`.

| Evidence | What Lean checks |
| --- | --- |
| [Lexing](verify/Lex.lean) | Every character in `input.c` belongs to the exact header, whitespace or a token with the required spelling and boundary. |
| [Expressions](verify/Parse.lean) and [declarations](verify/Program.lean) | An independent parse consumes the entire token stream. Its grammar derivation records precedence, left associativity, grouping, scope, distinct parameters and valid conditional guards. |
| [Tree and output checks](verify/Validate.lean) | The prefix traversal in `parse.trace` matches the independent tree. The bytes of `checked.c` and `Definitions.lean` match the reference printers. |
| [Well-formedness](verify/Well.lean) and [semantics](verify/Emit.lean) | For every well-formed tree and every argument environment, both printers preserve its value under the formal rules for the emitted subset. The source grammar supplies the required well-formedness proof. |
| [Concrete certificate](verify/Main.lean) | `Translation.verified` binds all four captured strings to one program. A separate `Translation.bodyN` theorem equates each actual Lean definition with evaluation of its parsed expression for arbitrary 64-bit arguments. |

The executable checker first rejects mismatches with a specific diagnostic. The generated certificate then uses Lean kernel reduction to repeat validation on the embedded data. It needs no oracle for the result of the executable check. The axiom audit covers six general theorems, the concrete translation theorem and one body theorem per function. The bootstrap checks 18 translation declarations and 11 contracts in each stage.

Run these commands from the root after bootstrap to replay the second stage's embedded evidence and inspect its dependencies.

```sh
LEAN_PATH=build/verify lean -j2 -s65536 -DwarningAsError=true build/Translation.lean
LEAN_PATH=build/verify lean -j2 -s65536 -DwarningAsError=true build/Checked.lean
make self-test
```

Replaying a certificate checks its embedded snapshot. Run a new build to check files that have changed. Kernel reduction can be expensive for large units. An exhausted resource limit fails the build.

### Trust boundary

This is **translation validation** for accepted checked units. The native parser may still crash or reject valid inputs. There is no proof of memory safety or termination for the recursive C traversal, trace writer or process driver. The proof characterizes the recorded tree and outputs. It relies on the driver, file I/O, the certificate writer, trusted Lean installation and unchanged private build files to bind the evidence to the actual build.

The C semantics cover the restricted grammar with unsigned 64-bit words. The host compiler, headers, preprocessing, linking and ABI remain trusted. Use the same target with 64-bit `unsigned long long` throughout. Object comparison is a separate check on the host compiler's output. Other C translation units, the audio extractor and the archived map pipeline lie outside this certificate.

## Compile a checked unit

```sh
./build/clean build examples/min.c examples/Min.lean build/min
```

Use a new output directory. It holds the source snapshot, parser trace, both generated files, `Translation.lean`, `translation.log`, `obligations.txt`, `Checked.lean`, `audit.log`, `input.o` and `checked.o`. Trust the objects only after a successful exit. Passing additional trusted C files links an executable named `clean`. To build another compiler, run

```sh
./build/clean build toolchain/checked.c toolchain/Contracts.lean build/next \
  toolchain/frontend.c toolchain/driver.c toolchain/map.c toolchain/audio.c
```

The driver locates `verify/` beside its executable using Linux `/proc/self/exe`. For a separately linked compiler such as `build/next/clean`, set `CLEAN_VERIFY_DIR="$PWD/build/verify"` from the repository root or install the directory beside the binary. This directory contains executable Lean code and must be trusted.

The checked unit begins with exactly `#include <stdint.h>` and a newline. Define 1 to 128 `uint64_t cl_name(...)` functions with 1 to 16 `uint64_t` parameters each. Identifiers use lowercase ASCII letters, digits and underscores, up to 63 characters. Parameters cannot use C keywords, `uint64_t` or a double-underscore prefix. Each body is a single return expression. The native parser limits each body to 512 nodes and recursion depth 64.

- Use unsigned decimal literals with an uppercase `ULL` suffix. Arithmetic wraps modulo 2⁶⁴.
- Use parentheses, addition, subtraction, multiplication, bitwise AND, OR or XOR. Comparisons can guard conditional expressions with two word-valued branches.
- Unsupported input fails closed. Examples include side effects, pointer operations, calls, preprocessor macros, loops, comments and implicit signed arithmetic in the checked unit.
- Each definition needs a named theorem such as `cl_min_spec` whose statement mentions `cl_min`. The compiler checks the declaration kind and direct reference, and allows only `propext`, `Classical.choice` and `Quot.sound` in the dependency audit. Reviewers still need to assess the strength of the statement. Lean files are executable trusted input.

The host C units have normal access to C, including pointers, OS APIs and vector intrinsics. The checked subset can grow without changing native code generation for the surrounding application.

## Project checks

| Command from the root | Scope |
| --- | --- |
| `make self-test` | Grammar cases, compiler decision contracts, 11 faulty native frontends and 3 altered certificates |
| `make frontend-test` | Two positive programs and 15 negative controls for the frontend, theorem binding and axiom audit |
| `make audio-proof` | 39 fixed-rate and 53 asynchronous model theorems, plus 4 theorems using extracted C expressions |
| `make mutations` | Four incorrect C expressions must fail a Lean proof. Two unsupported edits must fail extraction |
| `make verify` | Fixed M18 archive, fresh native map builds, 265 Lean declarations, demonstrations and 82,944 trace entries |
| `make replay` | Adds comparison of five archived objects using Debian Clang 19.1.7 (3+b1) |
| `make check-isolated` | Forces the normal check suite to rebuild with a short tool allowlist on PATH |

The [audio extractor](audio.c) translates the six expressions for end time, consumption, queue release, phase, pull prediction and admission. It checks the surrounding source, headers and coefficient table against a reviewed digest. The [bridge](AudioBridge.lean) relates their finite-width semantics to [Async48](../audio/proof/Async.lean) for a valid step, initial phase and queue snapshot, for every partition of at most 4,096 output frames. Control flow, snapshot validity, concurrent memory ordering and the actual FIR computations remain outside this proof. The fixed-rate implementation currently has model proofs and native tests only.

[Map replay](map.c) checks the original M18 manifest, uses the pinned M17 proof prefix and M18 schedule template, reads the three profile widths from freshly compiled C, reassembles the certificate and requires byte equality before calling Lean. This is a check of the frozen project. The older general scalar and heap translation paths, specialized map AST extraction, mutation suites and benchmark generation remain in the [M18 archive](../milestones/m18/). The native commands do not run those historical drivers.
