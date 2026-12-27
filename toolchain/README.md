# Native CLean bootstrap

CLean is a C17 driver with a checked expression language, bounded storage, a length-delimited parser and a host C backend. Twelve functions in [checked.c](checked.c) have [Lean contracts](Contracts.lean). The bootstrap also checks [cursor.h](cursor.h), [parser.h](parser.h) and [arena.h](arena.h). Each successful checked translation carries a proof about the parser and both code generators on that input.

## Build the compiler

From the repository root, run `make bootstrap` with GCC, GNU Make, coreutils and Lean 4.24.0. The tested host is x86-64 Linux. Set `CC` and `LEAN` to executable names or absolute paths. With elan, `export LEAN="$(elan which lean)"` selects the actual Lean executable for temporary working directories.

1. The [bootstrap script](bootstrap.sh) builds the independent verification modules from source in an empty directory. The host compiler builds a seed from all five C files.
2. The seed verifies the three headers. The script copies the frontend into a fresh directory beside the certified headers, so the C compiler includes those exact copies.
3. The seed parses the checked unit. It records its expression tree and emits fully parenthesized C and Lean definitions. Lean checks the translation certificate, then checks the function contracts in a separate invocation. The driver audits the axioms before compiling either checked object.
4. The captured C and regenerated C must compile to identical optimized objects. The driver links the regenerated object with four host C units. That executable repeats the header check and build from the original sources.
5. Both stages must agree byte for byte on the headers, captured source, token and tree traces, contract names, outputs, certificates, audits, checked object and executable. The script installs the second executable as `build/clean` alongside `build/verify/`.

The checked functions classify characters, recognize operators, assign precedence, test available capacity and accumulate decimal constants without overflow. Three of them connect directly to the grammar. For each supported operator, `cl_bind` computes the minimum precedence for the right operand, `cl_test` classifies comparisons and `cl_spelling` supplies the UTF-8 operator bytes for C or Lean. The proofs cover every operator, both target languages and every binding threshold.

## Input bounds and parser progress

The driver supplies the source length it read from the file. The native parser borrows that immutable span. It needs no sentinel byte. Every input read, including operator lookahead and the final byte of a literal, uses the [cursor operations](cursor.h).

| Operation | Guarantee in the [cursor model](verify/Cursor.lean) |
| --- | --- |
| `cl_read` | Returns the requested byte if available and zero otherwise. The parser rejects an embedded zero at a live position. |
| `cl_advance` | A successful move consumes a positive number of bytes without wrapping a 64-bit position or crossing the end. A rejected move leaves the position unchanged. |
| `cl_match` | Compares a complete literal within both spans. Only a complete match advances the cursor. A failed comparison leaves the position unchanged, even after a matching prefix. |

The [control profile](verify/ParserControl.lean) describes how the parser combines these operations. It permits arbitrary outcomes for branch tests, including malformed inputs. Its [progress proof](verify/Progress.lean) bounds each loop by the bytes remaining when it starts. This applies to completed iterations before a later failure. Expression calls start with a budget of 65, enough for the root and 64 nested calls. The contract for `cl_fuel` connects the native decrement to the modeled call step. A zero budget rejects before entering another expression.

The standalone checker requires the exact header spellings produced by the profile. Both files are checked together. A successful invocation writes `cursor.h`, `parser.h`, `ParserCertificate.lean` and `parser.log` in a fresh directory.

```sh
./build/clean parser toolchain/cursor.h toolchain/parser.h build/parser-check
LEAN_PATH=build/verify lean -j2 -s65536 -DwarningAsError=true build/ParserCertificate.lean
make parser-test
```

Every checked translation also writes `tokens.trace` with one ASCII marker per source byte. The markers are `H` for the header, `W` for each whitespace byte after the header, `I` for an identifier or keyword, `L` for a literal, `O` for an operator and `P` for other punctuation. A dot continues a multi-byte token or the header. Lean reconstructs the markers from its own lexical derivation and proves their byte count equals the source length. Changing only a token boundary invalidates the certificate even when the syntax tree and generated files are unchanged.

The [native cursor tests](tests/cursor.c) place each read-only input directly before an inaccessible page. The 417 cases include every proper prefix of a complete function, substitutions with zero and 0xff, adjacent functions, all supported whitespace and truncated operators and suffixes.

## Bounded storage and recursion

The [frontend](frontend.c) stores children before parents. Each child index must point into the existing prefix of the array. The parser builds the whole record before publishing it and never retains a pointer to a partially written parent. A reset makes every old index unreadable until its slot is written again.

The previous implementation used three pointers per node. On x86-64 Linux, the new record uses 24 bytes instead of 40. The 512 slots occupy 12 KiB, down from 20 KiB. This measures node storage only. It excludes the parameter table, stack frames and file buffers.

| C operation | Lean guarantee under the profile |
| --- | --- |
| `cl_reset`, `cl_store`, `cl_get` | [Arena](verify/Arena.lean) proves bounds, rejection without mutation, no count wrap, read after write and preservation of earlier subtrees across appends. |
| `cl_walk` | Each recursive call passes the current index as its limit. A non-decreasing index fails before a read. Every callback observes a live slot and valid phase, including partial traces on failure. Every live root in a valid arena succeeds in the specified depth-first order. |
| `cl_put`, `cl_define`, `cl_lookup` | [Names](verify/Names.lean) proves bounded character and record access, preservation of other slots, initialization of successive identifier bytes and a trailing NUL. Lookup in a valid table returns a terminated name or fails. |

The visitor emits a node's opening text at phase zero, separators after intermediate children and closing text after its last child. A single walk supplies both code generators and the trace. The proof assumes a live arena, immutable storage during a walk, and callbacks that return. A shared subtree can be visited more than once. The decreasing index bounds recursion depth, while total visits depend on the graph.

Run the standalone checker with a fresh directory or replay the bootstrap certificate.

```sh
./build/clean arena toolchain/arena.h build/arena-check
LEAN_PATH=build/verify lean -j2 -s65536 -DwarningAsError=true build/ArenaCertificate.lean
make arena-test
```

The [profile](verify/ArenaOps.lean) renders the supported C operations from their guards, field selectors and ordered recursive edges. The [certificate](verify/ArenaC.lean) requires byte equality with the complete header and proves the operations refine the arena model. The only configurable field is the record capacity, a positive 32-bit count written in canonical decimal form. The name limits stay at 16 slots of 64 bytes. Even formatting changes require updating the renderer. This is a narrow extension for these storage patterns. General C structures, pointer arithmetic and recursive C functions remain outside the language.

The checker emits `ArenaCertificate.lean` and `arena.log`. It releases `arena.h` only after the kernel proof, declaration audit and C syntax check succeed.

## What the translation certificate proves

Two successive compilers can agree on the same mistake. For example, a broken emitter might print `y - 0` for `y + 0` in both languages. The identity contract still holds and the optimizer can produce identical objects. CLean also requires the following evidence for each `clean build`.

| Evidence | What Lean checks |
| --- | --- |
| [Lexing](verify/Lex.lean) | Every byte in `input.c` belongs to the exact header, whitespace or a token with the required spelling and boundary. The independently derived markers match `tokens.trace`. |
| [Expressions](verify/Parse.lean) and [declarations](verify/Program.lean) | An independent parse consumes the entire token stream. Its grammar derivation records precedence, left associativity, grouping, scope, distinct parameters and valid conditional guards. |
| [Tree and output checks](verify/Validate.lean) | The prefix traversal in `parse.trace` matches the independent tree. The bytes of `checked.c` and `Definitions.lean` match the reference printers. |
| [Well-formedness](verify/Well.lean) and [semantics](verify/Emit.lean) | For every well-formed tree and every argument environment, both printers preserve its value under the formal rules for the emitted subset. The source grammar supplies the required well-formedness proof. |
| [Concrete certificate](verify/Main.lean) | `Translation.verified` binds all four captured strings to one program. A separate `Translation.bodyN` theorem equates each actual Lean definition with evaluation of its parsed expression for arbitrary 64-bit arguments. |

The executable checker first rejects mismatches with a specific diagnostic. The generated certificate then uses Lean kernel reduction to repeat validation on the embedded data. It needs no oracle for the result of the executable check. Each bootstrap stage audits 93 declarations across four reports, comprising 31 parser and cursor declarations, 29 arena declarations, 21 translation declarations and 12 scalar contracts.

Run these commands from the root after bootstrap to replay the second stage's embedded evidence and inspect its dependencies.

```sh
LEAN_PATH=build/verify lean -j2 -s65536 -DwarningAsError=true build/Translation.lean
LEAN_PATH=build/verify lean -j2 -s65536 -DwarningAsError=true build/Checked.lean
make self-test
```

Replaying a certificate checks its embedded snapshot. Run a new build to check files that have changed. Kernel reduction can be expensive for large units. An exhausted resource limit fails the build.

### Trust boundary

This is **translation validation** for accepted checked units, supplemented by proofs of the supported cursor, control and arena operations. These proofs assume that the C templates implement their formal semantics, the caller supplies initialized spans of the stated lengths, and there is sufficient stack and storage. Parser actions outside the control profile must return or reject without moving the cursor. Observers must leave the arena unchanged. The control model proves progress for the modeled paths. It does not prove that all valid C programs are accepted or that the entire executable is memory safe. The driver, file I/O, callbacks, certificate writers, Lean installation and integrity of private build files remain trusted.

The C semantics cover the restricted grammar with unsigned 64-bit words. The host compiler, headers, preprocessing, linking and ABI remain trusted. Use the same target with 64-bit `unsigned long long` throughout. Object comparison is a separate check on the host compiler's output. Other C translation units, the audio extractor and the archived map pipeline lie outside this certificate.

## Compile a checked unit

```sh
./build/clean build examples/min.c examples/Min.lean build/min
```

Use a new output directory. It holds the source snapshot, token and parser traces, both generated files, `Translation.lean`, `translation.log`, `obligations.txt`, `Checked.lean`, `audit.log`, `input.o` and `checked.o`. Trust the objects only after a successful exit. Passing additional trusted C files links an executable named `clean`. For a manual compiler build, verify the headers first and stage the frontend beside them.

```sh
./build/clean arena toolchain/arena.h build/next-src
./build/clean parser toolchain/cursor.h toolchain/parser.h build/next-parser
cp build/next-parser/cursor.h build/next-parser/parser.h build/next-src/
cp toolchain/frontend.c toolchain/internal.h toolchain/checked.h build/next-src/
./build/clean build toolchain/checked.c toolchain/Contracts.lean build/next \
  build/next-src/frontend.c toolchain/driver.c toolchain/map.c toolchain/audio.c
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
| `make arena-test` | Lean and native boundary cases, 12 altered headers and 4 altered instruction definitions |
| `make parser-test` | Cursor and progress proofs, guard-page tests, eight header edits and three altered instruction definitions |
| `make self-test` | Parser and arena tests, grammar cases, compiler decision contracts, 12 faulty native frontends and 4 altered certificates |
| `make frontend-test` | Two positive programs and 15 negative controls for the frontend, theorem binding and axiom audit |
| `make audio-proof` | 39 fixed-rate and 53 asynchronous model theorems, plus 4 theorems using extracted C expressions |
| `make mutations` | Four incorrect C expressions must fail a Lean proof. Two unsupported edits must fail extraction |
| `make verify` | Fixed M18 archive, fresh native map builds, 265 Lean declarations, demonstrations and 82,944 trace entries |
| `make replay` | Adds comparison of five archived objects using Debian Clang 19.1.7 (3+b1) |
| `make check-isolated` | Forces the normal check suite to rebuild with a short tool allowlist on PATH |

The [audio extractor](audio.c) translates the six expressions for end time, consumption, queue release, phase, pull prediction and admission. It checks the surrounding source, headers and coefficient table against a reviewed digest. The [bridge](AudioBridge.lean) relates their finite-width semantics to [Async48](../audio/proof/Async.lean) for a valid step, initial phase and queue snapshot, for every partition of at most 4,096 output frames. Control flow, snapshot validity, concurrent memory ordering and the actual FIR computations remain outside this proof. The fixed-rate implementation currently has model proofs and native tests only.

[Map replay](map.c) checks the original M18 manifest, uses the pinned M17 proof prefix and M18 schedule template, reads the three profile widths from freshly compiled C, reassembles the certificate and requires byte equality before calling Lean. This is a check of the frozen project. The older general scalar and heap translation paths, specialized map AST extraction, mutation suites and benchmark generation remain in the [M18 archive](../milestones/m18/). The native commands do not run those historical drivers.
