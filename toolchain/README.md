# Native CLean bootstrap

CLean is a C17 driver with a small, checked C frontend and a host C backend. It can rebuild its own executable using the same command that compiles the [minimum example](../examples/min.c). The checked part of the compiler consists of eight functions in [checked.c](checked.c). The remaining C files are trusted inputs.

## Build the compiler

From the repository root, run `make bootstrap` with GCC, GNU Make, coreutils and Lean 4.24.0. The tested host is x86-64 Linux. Set `CC` and `LEAN` to executable names or absolute paths. With elan, `export LEAN="$(elan which lean)"` selects the actual Lean executable for temporary working directories.

1. The host compiler builds a seed from all five C files.
2. The seed parses the checked unit. It emits fully parenthesized C and Lean definitions from one typed expression tree, checks the [contracts](Contracts.lean) and audits each theorem's axioms. Both the captured C and the regenerated C must compile to identical objects.
3. The driver links the regenerated object with the four trusted C units. That executable then repeats the build from the original sources.
4. The [bootstrap script](bootstrap.sh) compares both stages' generated C, Lean, axiom logs, checked objects and complete executables byte for byte. It installs the second executable as `build/clean` after all comparisons pass.

The checked functions used by the frontend classify characters, recognize two-character operators, assign precedence, test available capacity and accumulate decimal constants without overflow. A change to the compiler's own digit predicate can fail its Lean contract. Matching successive executables tests reproducibility. It cannot exclude a common error in both stages.

## Compile a checked unit

```sh
./build/clean build examples/min.c examples/Min.lean build/min
```

Use a new output directory. Inspect `Checked.lean`, `audit.log`, `input.c`, `checked.c`, `input.o` and `checked.o` inside it. Trust the objects only after a successful exit. Passing additional trusted C files links an executable named `clean`. For example, the compiler rebuild command is

```sh
./build/clean build toolchain/checked.c toolchain/Contracts.lean build/next \
  toolchain/frontend.c toolchain/driver.c toolchain/map.c toolchain/audio.c
```

The checked unit begins with exactly `#include <stdint.h>` and a newline. Define one or more `uint64_t cl_name(...)` functions with one to sixteen `uint64_t` parameters each. Identifiers use lowercase ASCII letters, digits and underscores. Each body is a single return expression.

- Use unsigned decimal literals with an uppercase `ULL` suffix. Arithmetic wraps modulo 2⁶⁴.
- Use parentheses, addition, subtraction, multiplication, bitwise AND, OR or XOR. Comparisons can guard conditional expressions with two word-valued branches.
- Unsupported input fails closed. Examples include side effects, pointer operations, calls, preprocessor macros, loops, comments and implicit signed arithmetic in the checked unit.
- Each definition needs a named theorem such as `cl_min_spec` whose statement mentions `cl_min`. The compiler checks the declaration kind and direct reference, and allows only `propext`, `Classical.choice` and `Quot.sound` in the dependency audit. Reviewers still need to assess the strength of the statement. Lean files are executable trusted input.

The host C units have normal access to C, including pointers, OS APIs and vector intrinsics. Their behavior, the parser and emitters, compiler toolchain, ABI and Lean environment remain trusted. The checked subset can grow without changing native code generation for the surrounding application.

## Project checks

| Command from the root | Scope |
| --- | --- |
| `make frontend-test` | Two positive programs and 15 negative controls for the frontend, theorem binding and axiom audit |
| `make audio-proof` | 39 fixed-rate and 53 asynchronous model theorems, plus 4 theorems using extracted C expressions |
| `make mutations` | Four incorrect C expressions must fail a Lean proof. Two unsupported edits must fail extraction |
| `make verify` | Fixed M18 archive, fresh native map builds, 265 Lean declarations, demonstrations and 82,944 trace entries |
| `make replay` | Adds comparison of five archived objects using Debian Clang 19.1.7 (3+b1) |
| `make check-isolated` | Forces the normal check suite to rebuild with a short tool allowlist on PATH |

The [audio extractor](audio.c) translates the six expressions for end time, consumption, queue release, phase, pull prediction and admission. It checks the surrounding source, headers and coefficient table against a reviewed digest. The [bridge](AudioBridge.lean) relates their finite-width semantics to [Async48](../audio/proof/Async.lean) for a valid step, initial phase and queue snapshot, for every partition of at most 4,096 output frames. Control flow, snapshot validity, concurrent memory ordering and the actual FIR computations remain outside this proof. The fixed-rate implementation currently has model proofs and native tests only.

[Map replay](map.c) checks the original M18 manifest, uses the pinned M17 proof prefix and M18 schedule template, reads the three profile widths from freshly compiled C, reassembles the certificate and requires byte equality before calling Lean. This is a check of the frozen project. The older general scalar and heap translation paths, specialized map AST extraction, mutation suites and benchmark generation remain in the [M18 archive](../milestones/m18/). The native commands do not run those historical drivers.
