# Native CLean bootstrap

CLean's driver, frontends, C and Lean emitters, certificate writers and bootstrap are C17. Lean independently checks the translation and application proofs. FTLC is the default C backend. An installed CLean compiler can rebuild itself with those tools. Verification currently covers selected functions and operations. Eight host C units still contain trusted code.

## Build the compiler

From the repository root, run `make bootstrap` with FTLC, GNU Make, GNU binutils and Lean 4.24.0 on x86-64 Linux. Set `CC`, `FTLC` and `LEAN` to executable names or absolute paths. When using elan, `export LEAN="$(elan which lean)"` selects the actual executable for temporary working directories.

1. Make compiles nine C files into `build/seed`. The [native bootstrap](bootstrap.c) builds the independent Lean verification modules in an empty directory. The seed supplies no cached proof modules.
2. The seed verifies [arena.h](arena.h), [cursor.h](cursor.h) and [parser.h](parser.h). It passes [bytes.h](bytes.h) and its [contract](Bytes.lean) through the ordinary counted-loop frontend. The compiler uses the resulting inline function to copy each audit name, including the terminator. The driver checks the length against a 96-byte slot before calling it.
3. The seed parses [checked.c](checked.c) and emits C, Lean, the typed tree and a translation certificate. Lean checks the translation and the [twelve scalar contracts](Contracts.lean). The driver audits the axioms before compiling the checked code.
4. CLean compares FTLC instruction listings for the captured and regenerated C. With GCC or Clang the optimized objects must match. CLean stages the frontend and driver beside the checked headers. It links the regenerated scalar object with the eight host units. The first compiler then repeats all header and translation checks and builds a second compiler.
5. The native bootstrap compares both stages' checked headers, snapshots, traces, obligation names, code, certificates, audit logs, objects and executables. It installs the proof modules in `build/verify/`, saves the byte-copy evidence in `build/bytes/` and replaces `build/clean` last, by rename.

### Rebuild from an installed compiler

```sh
./build/clean bootstrap
make self-host-test
```

The first command needs the C and Lean sources in `toolchain/`, a working C backend and Lean. It invokes child processes directly and handles file copying, comparison, installation and cleanup in C. The Makefile is only needed to build the original seed or run convenience targets.

The second command creates a fresh tree containing the installed binary and toolchain sources. It omits the seed, Makefile, scripts and prior proof modules. The harness passes absolute paths for the compiler and prover, exposes only the assembler, linker and `objdump` on PATH during bootstrap and rejects Lean program execution with `--run`. It compares the rebuilt binary and certificates with the originals. A forced prover failure must preserve the binary and clean up the private staging directory.

The [scalar frontend](frontend.c), [buffer frontend](loops.c) and [procedure frontend](proc.c) use the same checked cursor functions. The scalar functions classify characters, recognize operators, assign precedence, test available capacity and accumulate decimal constants without overflow. For each supported operator, `cl_bind` computes the minimum precedence for the right operand, `cl_test` classifies comparisons and `cl_spelling` supplies the UTF-8 bytes for C or Lean. The proofs cover every operator, both target languages and every binding threshold.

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

Every scalar translation also writes `tokens.trace` with one ASCII marker per source byte. The markers are `H` for the header, `W` for each whitespace byte after the header, `I` for an identifier or keyword, `L` for a literal, `O` for an operator and `P` for other punctuation. A dot continues a multi-byte token or the header. Lean reconstructs the markers from its own lexical derivation and proves their byte count equals the source length. Changing only a token boundary invalidates the certificate even when the syntax tree and generated files are unchanged.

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

## What the scalar translation certificate proves

Two successive compilers can agree on the same mistake. For example, a broken emitter might print `y - 0` for `y + 0` in both languages. The identity contract still holds and the optimizer can produce identical instructions. CLean also requires the following evidence for each scalar build.

| Evidence | What Lean checks |
| --- | --- |
| [Lexing](verify/Lex.lean) | Every byte in `input.c` belongs to the exact header, whitespace or a token with the required spelling and boundary. The independently derived markers match `tokens.trace`. |
| [Expressions](verify/Parse.lean) and [declarations](verify/Program.lean) | An independent parse consumes the entire token stream. Its grammar derivation records precedence, left associativity, grouping, scope, distinct parameters and valid conditional guards. |
| [Tree and output checks](verify/Validate.lean) | The prefix traversal in `parse.trace` matches the independent tree. The bytes of `checked.c` and `Definitions.lean` match the reference printers. |
| [Well-formedness](verify/Well.lean) and [semantics](verify/Emit.lean) | For every well-formed tree and every argument environment, both printers preserve its value under the formal rules for the emitted subset. The source grammar supplies the required well-formedness proof. |
| [Native certificate writer](driver.c) | `Translation.verified` binds five captured strings to the C-generated typed term. `Translation.obligations` checks the ordered theorem names and function arities. Each `Translation.bodyN` equates the actual Lean definition with the corresponding parsed expression for arbitrary 64-bit arguments. |

The C driver writes `Preflight.lean`, which passes the five captured strings as data to [Lean validation](verify/Validate.lean). A mismatch fails before Lean elaborates any generated scalar definition. C writes `Translation.lean` from the same captured strings, the definitions and a typed tree emitted during the C traversal. The kernel repeats validation and checks the independently parsed result against this tree. A wrong constructor fails even if the C and Lean outputs and the parser trace agree.

Each bootstrap stage audits 102 declarations across six reports, comprising 31 cursor and parser declarations, 29 arena declarations, 22 scalar translation declarations, 12 scalar contracts, 7 buffer translation declarations and one byte-copy contract.

Run these commands from the root after bootstrap to replay the second stage's embedded evidence and inspect its dependencies.

```sh
LEAN_PATH=build/verify lean -j2 -s65536 -DwarningAsError=true build/Translation.lean
LEAN_PATH=build/verify lean -j2 -s65536 -DwarningAsError=true build/Checked.lean
make self-test
```

Replaying a certificate checks its embedded snapshot. Run a new build to check files that have changed. Kernel reduction can be expensive for large units. An exhausted resource limit fails the build.

### Trust boundary

This is **translation validation** for accepted checked units, supplemented by proofs of the supported cursor, control and arena operations. These proofs assume that the C templates implement their formal semantics, the caller supplies initialized spans of the stated lengths, and there is sufficient stack and storage. Parser actions outside the control profile must return or reject without moving the cursor. Observers must leave the arena unchanged. The control model proves progress for the modeled paths. It does not prove that all valid C programs are accepted or that the entire executable is memory safe. The driver, file I/O, callbacks, certificate writers, Lean installation and integrity of private build files remain trusted.

The scalar C semantics cover the restricted grammar with unsigned 64-bit words. The host compiler, headers, preprocessing, linking and ABI remain trusted. Use the same target with 64-bit `unsigned long long` throughout. Comparing generated code is a separate check on the host compiler's output. The [machine checker](Machine.md) adds an instruction-level proof for small ELF functions. Host C translation units, project orchestration, ELF extraction and [expression bindings](Bindings.md) remain outside the scalar certificate.

### Remaining self-verification work

The compiler can reproduce itself. A stronger goal is to prove a property of **every execution** of the source compiler on a supported platform, including rejection and resource failure. For each input, it should either report an error without exposing an unchecked result or publish exactly the verified program. Both paths must respect memory and resource ownership. The 102 declarations checked in each bootstrap stage measure proof obligations, not the fraction of C covered.

| Work in order | What would establish completion |
| --- | --- |
| 1. Connect the scalar emitters to the proofs | Relate each [native visitor](frontend.c) action to the [arena traversal](verify/Arena.lean) and the [reference printers](verify/Emit.lean). For every parser-produced tree, prove exact bytes for C, Lean, the prefix trace and the typed term. Show that partial writes and size limits fail safely. |
| 2. Verify the native frontends | Refine the [parser control model](verify/ParserControl.lean) with actual branch decisions, token boundaries, name lookup and node construction. Prove agreement with [the independent parse](verify/Validate.lean) on acceptance and safe termination on malformed inputs. Establish analogous results for [counted loops](loops.c), [arithmetic kernels](verify/LoopNumeric.lean), [procedures](proc.c) and [source bindings](bind.c). |
| 3. Bind the exact contract to the released result | Fix the required theorem types for compiler components. A reference to the function alone permits a tautology. Check the declarations and their dependencies in a trusted Lean environment and bind them to the same immutable input and output bytes that the [driver](driver.c) releases. Treat executable user proofs as trusted unless isolated. |
| 4. Prove lifetime and failure behavior | Track allocation, bounds, stack depth, streams, descriptors, child processes and temporary files on every return and failure path. Install the compiler and its proof modules as a unit so an interrupted [bootstrap](bootstrap.c) cannot leave mixed versions. |
| 5. Account for the complete binary | Verify the remaining host C, including the [project runner](project.c) and [ELF reader](machine.c). Specify the preprocessing, ABI, libraries and OS contracts. To cover native instructions, validate the linked machine code against the source semantics or use a verified backend. |

The first milestone can reuse the existing traversal order and printer semantics. Its missing link is the effect of `visit_node` and its callees on the four output streams. In particular, test that a truncated stream cannot be published even if all other streams match. The Lean kernel and the platform assumptions should remain explicit in the final guarantee.

## Working with more than one function

Use [procedures](Procedures.md) to prove calls, arbitrary loop invariants and termination over mutable fields and spans. Use [arithmetic loops](Vector.md) for pointwise operations and [verification projects](Projects.md) to import contracts from several checked units. Reusable proof libraries cover [regions](Region.md) and [channels](Channel.md). Application-specific declarations and schedules live in the examples.

## Compile a scalar unit

```sh
./build/clean build examples/min.c examples/Min.lean build/min
```

Use a new output directory. It holds the source snapshot, token and parser traces, both generated files, `Preflight.lean`, `Translation.lean`, `translation.log`, `obligations.txt`, `Checked.lean`, `audit.log`, `input.o` and `checked.o`. FTLC also produces `input.s` and `checked.s`. Use these files only after a successful exit. Passing additional trusted C files links an executable named `clean`. For a manual compiler build, verify the headers first and stage the frontends and driver beside them.

```sh
./build/clean arena toolchain/arena.h build/next-src
./build/clean parser toolchain/cursor.h toolchain/parser.h build/next-parser
cp build/next-parser/cursor.h build/next-parser/parser.h build/next-src/
./build/clean build toolchain/bytes.h toolchain/Bytes.lean build/next-bytes
cp build/next-bytes/checked.h build/next-src/bytes.h
cp toolchain/frontend.c toolchain/loops.c toolchain/proc.c toolchain/driver.c toolchain/internal.h toolchain/checked.h build/next-src/
./build/clean build toolchain/checked.c toolchain/Contracts.lean build/next \
  build/next-src/frontend.c build/next-src/loops.c build/next-src/proc.c build/next-src/driver.c \
  toolchain/project.c toolchain/bind.c toolchain/machine.c toolchain/bootstrap.c
```

The driver locates `verify/` beside its executable using Linux `/proc/self/exe`. For a separately linked compiler such as `build/next/clean`, set `CLEAN_VERIFY_DIR="$PWD/build/verify"` from the repository root or install the directory beside the binary. This directory contains executable Lean code and must be trusted.

The scalar unit begins with exactly `#include <stdint.h>` and a newline. Define 1 to 128 `uint64_t cl_name(...)` functions with 1 to 16 `uint64_t` parameters each. Identifiers use lowercase ASCII letters, digits and underscores, up to 63 characters. Parameters cannot use C keywords, `uint64_t` or a double-underscore prefix. Each body is a single return expression. The native parser limits each body to 512 nodes and recursion depth 64.

- Use unsigned decimal literals with an uppercase `ULL` suffix. Arithmetic wraps modulo 2⁶⁴.
- Use parentheses, addition, subtraction, multiplication, bitwise AND, OR or XOR. Comparisons can guard conditional expressions with two word-valued branches.
- Unsupported input fails closed. Examples include side effects, pointer operations, calls, preprocessor macros, loops, comments and implicit signed arithmetic in the checked unit.
- Each definition needs a named theorem such as `cl_min_spec` whose statement mentions `cl_min`. The compiler checks the declaration kind and direct reference, and allows only `propext`, `Classical.choice` and `Quot.sound` in the dependency audit. Reviewers still need to assess the strength of the statement. Lean files are executable trusted input.

The host C units have normal access to C, including pointers, OS APIs and vector intrinsics. The checked subset can grow without changing native code generation for the surrounding application.

## Counted buffer loops

Use a header when a kernel needs to inline into its caller. From the repository root, build the [example](../examples/buffers.h) and its [proof](../examples/Buffers.lean) with a fresh destination.

```sh
./build/clean build examples/buffers.h examples/Buffers.lean build/buffers examples/buffers_main.c
./build/buffers/clean
LEAN_PATH=build/verify lean -j2 -s65536 -DwarningAsError=true build/buffers/Translation.lean
make loops-test
```

CLean accepts an exact first line of `#include <stdint.h>` followed by annotated functions. After the include and whitespace, `struct` selects procedures and a `vector;` annotation selects arithmetic loops. Other `.h` files and annotated C files use the counted buffer grammar. Keep scalar and buffer functions in separate checked units. Here is a complete single-function unit.

```c
#include <stdint.h>

/*@ count n 1024; span data 2 2; */
static inline void cl_compact(uint32_t *restrict data, unsigned n) {
    for (unsigned j = 0; j < n; ++j) {
        data[j] = data[j * 2u + 1u];
    }
}
```

The count is a caller precondition. Here the caller provides up to 1,024 pairs. Reading the second value of pair `j` into slot `j` is safe because no earlier iteration overwrote that source. The first `n` values form the result. The rest of the input remains intact.

| Annotation | Meaning |
| --- | --- |
| `count n 1024;` | The required unsigned count parameter ranges from 0 to 1024 inclusive. |
| `stride step 64;` | Optional final unsigned parameter in 1 through 64. Omit it for a fixed layout. |
| `span data 2 2;` | Starting at the pointer, each iteration covers two elements at spacing two. |
| `span src step 1;` | Each iteration covers a single element at the runtime stride. The pointer can already point at the desired channel. |

A span with spacing `s` and width `w` requires zero elements for an empty call and `(n - 1) * s + w` otherwise. Width must be positive and at most the minimum spacing. Every subscript, including its intermediate product, must fit a 32-bit unsigned word for every legal call. Counts, spacings and limits are positive decimal constants in annotations, except for a named runtime spacing. Callers must supply live, aligned regions of these sizes, initialized for reads and disjoint across pointer parameters. Use the same parameter for an in-place update. Concurrency, allocation, pointer validity at the call site and arbitrary aliasing remain outside this model.

- Use 1 to 32 `static inline void cl_...` definitions per header and at most 16 KiB of source. Identifiers follow the scalar naming rules. Pointer parameters follow the annotated span order, each with `restrict` and with `const` for read-only input. Use one element type per function from `unsigned char`, `uint32_t`, `uint64_t` or `float`. Use all parameters.
- Each function takes 1 to 16 spans, the count and the optional stride. Write a single braced `for` loop exactly as above, choosing fresh names. Include 1 to 16 assignments. Each writable pointer is a destination exactly once per iteration. Each source is a read-only span, the current destination span or literal zero.
- Subscripts follow the span layout. Use `j`, `j * 2u` or `j * step`, optionally followed by a positive constant lane such as `+ 1u` below the width. Omit unit multipliers and zero offsets. A destination may also use plain `j` to compact a wider span. Arithmetic on the copied values, conditionals, calls, other comments and additional preprocessing are unsupported.
- The generated definition `cl_compact` has type `CLean.Loop.Kernel`. The theorem `cl_compact_correct` supplies the loop guarantees. Supply a `cl_compact_spec` theorem naming this definition. In `run zero kernel n stride initial`, `initial buf index` denotes the value before execution. Buffer numbers start at zero in pointer order. Use stride 1 for a fixed layout. The heap stores abstract values, so floating-point copies make no promises about NaN payloads.

### How a loop is verified

The [native parser](loops.c) uses the bootstrap cursor and bounded names to emit the complete C header and a list of typed functions. [LoopSource](verify/LoopSource.lean) independently computes the reference spelling and checks every output byte. The certificate requires the original source and rendered output to have identical tokens, including annotation delimiters, increment operators and word boundaries. It also ties the names and ordering of the individual Lean definitions to that same list. The renderer and modeling of the restricted C constructs form the semantic boundary.

The [loop proof](verify/Loop.lean) uses actual 32-bit indexing and reads the current heap after each preceding write. For all legal inputs, execution reaches the exit after exactly the requested count and every stopped trace has the same final heap. The proof checks every load and store against its span, shows the final destination values agree with the **initial** sources or zero, and preserves every cell outside the write set. Use these facts through `Correct.value`, `Correct.frame`, `Correct.terminates`, `Correct.exit` and `Checked.load` or `Checked.store`.

A successful build produces `checked.h`, a source snapshot in `input.c`, Lean declarations, the translation certificate, contract proofs and audit logs. For object comparison, the driver takes each inline function's address using `__typeof__` in separate probes. This forces GCC and Clang to emit the bodies. The resulting probe objects are for inspection only. With extra host units, the driver includes `checked.h` at compile time and links the executable without the probes. Callers compiling the header independently must use the same ABI with 32-bit unsigned integers. Verification adds no runtime checks, heap copies or Lean dependencies.

See the audio processor's [production functions](../examples/audio/src/transfers.h) and [contracts](../examples/audio/proof/Transfers.lean) for multiple destinations and runtime spacing. Its stereo contract catches a duplicate left channel even though the wrong copy is within bounds.

## Compiler selection

Both [Make](../compiler.mk) and the [C driver](driver.c) use `CC` when set, then `FTLC`, then `ftlc`. Set `FTLC` to the absolute path of [FTLC](https://rysana.com/ftlc) if it has a different filename or lives outside PATH. The tested release is 0.4.28 for x64 Linux. GNU `objdump` must be on PATH.

| Command | Effect |
| --- | --- |
| `make` | Builds the self-hosted compiler using FTLC by default. |
| `make CC=gcc check` | Runs the full suite with GCC, including the native object comparisons. |
| `make ftlc-test` | Forces FTLC for bootstrap, all frontends, audio proofs and static audio tests. Works without GCC. |
| `export CC=gcc` | Selects GCC for future Make and direct `./build/clean` invocations in this shell. |

FTLC stores source text in its `.o` files, so a formatting change can alter the file even when the instructions agree. The driver compares the complete `-S` listings and requires a label for every checked function. It removes `static inline` only for listing buffer kernels so unused bodies remain visible. Actual builds retain the original linkage. For builds with host units, CLean also links both versions and compares the complete executables.

Make tracks compiler selection in each build directory to prevent mixing object formats. With FTLC selected, the audio shared library, GNU linker wrapping tests and sanitizer targets use separate builds with `HOST_CC` (default `gcc`). The timer examples supply the missing Linux `TIMER_ABSTIME` constant when compiled with FTLC. Exact map object replay always uses the pinned Clang release.

## Project checks

| Command from the root | Scope |
| --- | --- |
| `make arena-test` | Lean and native boundary cases, 12 altered headers and 4 altered instruction definitions |
| `make parser-test` | Cursor and progress proofs, guard-page tests, eight header edits and three altered instruction definitions |
| `make self-host-test` | Rebuild from the installed compiler with fresh verification modules, compare binaries and check failure cleanup |
| `make self-test` | Parser and arena tests, grammar cases, compiler decision contracts, 13 faulty native frontends and 5 altered certificates |
| `make frontend-test` | Two positive programs and 15 negative controls for the frontend, theorem binding and axiom audit |
| `make loops-test` | Limit and frame proofs, native buffers, 30 parser rejections, five unsafe programs and four altered implementations or certificates, arithmetic kernels and vectorization tests |
| `make proc-test` | Total-correctness proofs, linked reverse fill, 33 input rejections and altered translations and contracts |
| `make project-test` | Multi-unit composition, proof imports, ownership, channel and expression bindings, module name and digest checks |
| `make machine-test` | Two x86-64 ELF return-value proofs and seven backend substitutions |
| `make audio-proof` | 39 fixed-rate and 53 asynchronous model theorems, 5 callback theorems, 13 queue budget theorems and three general buffer contracts |
| `make mutations` | Six incorrect C expressions must fail a Lean proof. Three unsupported edits and a changed ABI must fail extraction. A duplicate stereo lane must fail its contract |
| `make verify` | 32 pinned map inputs, fresh native builds, 265 Lean declarations, demonstrations and 82,944 trace entries |
| `make replay` | Also checks five original object digests using Debian Clang 19.1.7 (3+b1) |
| `make check-isolated` | Forces the normal check suite to rebuild with a short tool allowlist on PATH |

The [audio project](../examples/audio/project.clean) uses the [public expression binder](Bindings.md) to translate seven expressions for push admission, end time, consumption, queue release, phase, pull prediction and pull admission. It checks the surrounding source, headers and coefficient table against a reviewed digest. The [bridge](../examples/audio/proof/AudioBridge.lean) relates their finite-width semantics to [Async48](../examples/audio/proof/Async.lean) for a valid step, initial phase and queue snapshot, for every partition of at most 4,096 output frames. The [buffer proof](../examples/audio/proof/Buffer.lean) then applies both guards over a schedule of callbacks. See [the timing assumptions](../examples/audio/BUFFER.md) before applying it to a device.

Control flow, snapshot validity, concurrent memory ordering and the actual FIR computations remain outside this proof. Both audio paths use the general loop checker for sample transfers. The build compares complete linked asynchronous tests on FTLC and complete processor objects on GCC, using the original and regenerated transfer headers.

The [map project](../examples/map/project.clean) checks the [pinned inputs](../examples/map/SHA256SUMS) and the exact assembled Lean certificate. Its [native replay](../examples/map/tests/verify.sh) compares three profile schedules and checks the native trace against both the [historical digest](../examples/map/tests/replay.sha256) and the imported proof module. See the [map guide](../examples/map/README.md) for the scope of the replay and the historical experiments.
