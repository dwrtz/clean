# CLean

CLean pairs C with Lean 4 proofs. Write a function in a supported C subset, state its contract in Lean and build it with the CLean driver. The resulting program runs without Lean or runtime proof checks.

The C17 compiler uses its own [verification project](toolchain/self.clean) to rebuild itself. Lean checks the translations, contracts and selected compiler operations. [FTLC](https://rysana.com/ftlc) generates machine code by default.

## Quick start

Use x86-64 Linux with FTLC (tested with 0.4.28), GNU Make, binutils including `objdump`, coreutils and Lean 4.24.0. Put `ftlc` on PATH or set `export FTLC=/absolute/path/to/ftlc`. If using elan, run `export LEAN="$(elan which lean)"` at the repository root.

```sh
make
./build/clean build examples/min.c examples/Min.lean build/min
./build/clean build examples/buffers.h examples/Buffers.lean build/buffers examples/buffers_main.c
./build/buffers/clean
./build/clean verify examples/project.clean build/composed
```

The first build bootstraps the compiler twice and compares the outputs. Run `./build/clean bootstrap` to rebuild directly from the installed compiler. Give each example a fresh output directory. To use GCC for both Make and direct invocations, set `export CC=gcc` before running the commands.

- [Minimum](examples/min.c) shows how a [contract](examples/Min.lean) binds to a scalar function. Inspect `build/min/Translation.lean` and `build/min/Checked.lean` to see what Lean checked.
- [Buffer compaction](examples/buffers.h) keeps the second element of each pair in place. Its [proof](examples/Buffers.lean) relates the result to the original input and shows that the unused suffix stays intact.
- [Bounded fill](examples/procedure/BoundedFill.lean) combines a checked clamp with an in-place procedure. The proof covers all admissible lengths, including zero.

## Verify CLean itself

```sh
./build/clean verify toolchain/self.clean build/self-review
LEAN_PATH=build/current/verify:build/current lean -j2 -s65536 -DwarningAsError=true build/current/Release.lean
```

The first command runs the public verifier on CLean's scalar functions, byte-copy loop and audit policy, then checks how the compiler uses them. It also checks [direct-call policies](toolchain/Flow.md) across all eight host C files, including which paths can compile, link and publish. The second replays the installed release proof against the inputs recorded during bootstrap. The [verification guide](toolchain/Self.md) explains how to inspect each result.

For instruction-level checking on x86-64 Linux, `./build/clean bootstrap --machine` installs a GCC build with proofs for 14 linked functions. This profile is sensitive to the exact instructions emitted by GCC. Use `make bootstrap` to restore the default backend.

## Choosing a verification method

| C code or obligation | Start here |
| --- | --- |
| Unsigned scalar functions | [Scalar grammar and contracts](toolchain/README.md#compile-a-scalar-unit) and [C17 arithmetic](toolchain/CScalar.md) |
| Branches, loops, calls, struct fields and indexed memory | [Stateful procedures](toolchain/Procedures.md) |
| Compaction, gather, scatter and clear | [Counted buffer loops](toolchain/README.md#counted-buffer-loops) |
| Arithmetic on float or integer buffers and equivalence of batched execution | [Arithmetic loops](toolchain/Vector.md) and [binary32 error bounds](toolchain/Rounding.md) |
| Selected unsigned expressions inside larger C files | [Source bindings](toolchain/Bindings.md) |
| Contracts across files and reusable proof modules | [Verification projects](toolchain/Projects.md) |
| Allocation, disjoint subspans, reuse and stale handles | [Region ownership](toolchain/Region.md) |
| A bounded single-producer, single-consumer ring | [Channel semantics](toolchain/Channel.md) and [release/acquire ordering](toolchain/ReleaseAcquire.md) |
| x86-64 scalar operations, byte copying and four-lane SIMD | [Machine checker](toolchain/Machine.md) |

## Projects and tests

| Project | Start here | Run from the repository root |
| --- | --- | --- |
| [Toolchain](toolchain/README.md) | Supported C syntax, self-hosting and proof boundaries | `make self-test` |
| [Audio](examples/audio/README.md) | Multicore 48 kHz to 44.1 kHz conversion with independent clocks and a jitter buffer | `make audio-demo` |
| [SQLite](examples/sqlite/README.md) | Prove and tune SIMD implementations of `length(TEXT)` in the SQLite amalgamation | `make -C examples/sqlite -j2 demo` |
| [Grep and jq](examples/blood/README.md) | Verify and time SIMD log search and JSON filtering against Blood, ripgrep and jq | `make -C examples/blood check` |
| [Automatic tuning](examples/blood/tune/README.md) | Select C and compiler variants on training data and check promotion on separate inputs | `make -C examples/blood tune` |
| [Channel](examples/channel/README.md) | C11 ring buffer with verified guards and wraparound addressing | `make project-test` |
| [Concurrent map](examples/map/README.md) | Incremental resizing and reader-safe reclamation | `make demo` |

Run `make -j4 check-isolated` for a fresh build and the host's suite with a restricted PATH. On Linux the audio shared library, linker tests and optional ELF checks use GCC by default. Use `make ftlc-test` to run the bootstrap, frontend and project checks, audio proofs and static audio tests with FTLC alone. See [compiler selection](toolchain/README.md#compiler-selection) for overrides.

## Verification scope

CLean validates scalar translations against an independent Lean parser. For counted loops it proves access bounds, final values and preservation of untouched cells. Callers must supply valid spans and respect the declared bounds. The self-verification project checks the [parser](toolchain/NativeParse.md) and [emitter](toolchain/Visitor.md) models by replaying the actual scalar source through them. The resulting token markers, syntax tree, C, Lean and certificate term must agree with the independent translation.

The grep, jq, SQLite, audio and map examples use the same public verifier as other projects. Their recipes choose the proofs and pinned inputs. Their native test harnesses live under [examples](examples/).

The supported C grammars have explicit limits. Project proofs can reason about other code through models and selected bindings. Verifying one of those models does not automatically establish that every C statement, allocator, thread interleaving or compiled instruction satisfies it. The host proofs cover selected behavior. Full C semantics and memory safety across all inputs and failures remain open. See the [trust boundary](toolchain/README.md#trust-boundary) and [remaining self-verification work](toolchain/README.md#remaining-self-verification-work).

The audio example includes a [proof of how much buffer space is sufficient](examples/audio/BUFFER.md) under explicit bounds on callback timing and rate tracking. Run `make audio-proof` for the Lean checks and `make -C examples/audio budget` for the native boundary tests and trace replays.

## History and license

The [original design](https://github.com/dwrtz/clean/blob/dc47af21d20b0a8a046989b687a2f5c1357e8cc3/docs/C-Lean-Design-Spec.md) and [milestone snapshots](https://github.com/dwrtz/clean/tree/dc47af21d20b0a8a046989b687a2f5c1357e8cc3/milestones) remain available in Git history, including the earlier frontends, experiments and generated evidence.

CLean uses the [Apache License 2.0](LICENSE) and is independent of [Certora’s CLean](https://github.com/Certora/clean).

## Apple Silicon

Use Apple Clang, Make, Lean 4.24.0, sha256sum, rg and jq. On macOS
`make` builds the C seed, fresh Lean checker modules and a certificate
for the parser headers. Its launcher finds them without Linux procfs.
This development verifier uses the same project audit.

```sh
export LEAN="$(elan which lean)"
make
make short-check
make five-check
make adaptive-check
make compact-check
make layout-check
make workers-check
make stream-check
make claim-check
make -C examples/blood check
make -C examples/blood sanitize
examples/blood/build/cgrep --strict-fast -c the README.md
```

The [short-literal project](examples/blood/short.clean) proves the scalar,
AVX2 and native NEON C against one [reference](examples/blood/ShortSpec.lean).
The mutation suite checks all source variants and runs the native kernels
with and without sanitizers. See [the proof boundary](examples/blood/README.md#checked-short-literals).
The [separate five-byte trial](examples/blood/five/README.md) checks
reordered comparisons and selective early exits on NEON. Build the trial
CLI with `make -C examples/blood five-candidate`. A sparse-log regression
kept that version out of production.

The [adaptive follow-up](examples/blood/adaptive/README.md) proves every
dispatch choice and the bounds of the NEON prefix sample. Its CLI won
35/36 fresh pairs, but a short-input regression kept it out of production.
Use `make -C examples/blood adaptive-candidate` to build the isolated
trial or `make -C examples/blood replay-adaptive` to replay both votes.

The Apple CLI now uses the [compact five-byte scanner](examples/blood/compact/README.md)
for single-literal counts. It stops at the last legal start, including
when the final line has no LF. It won 16/16 short-input pairs and 94/96
kernel pairs. The full CLI improved by 1.417× on fresh five-byte logs.
Run `make -C examples/blood replay-compact` to rescore both votes.

The [single-lane short-count trial](examples/blood/layout/README.md)
reused that NEON reduction for one-to-four-byte literals. Lean verified
the rewrite and it won 112/120 kernel pairs. The whole-command test
won 78/128 short-count pairs and failed two five-byte protections.
Production stayed unchanged. Run `make -C examples/blood replay-layout`
to check the vote, placement controls and both Blood suites.

The [directory scheduling trial](examples/blood/lab/apple/workers/README.md)
won 86 of 96 fresh comparisons on the M4. It consumed 3.23% more CPU,
so cgrep retains the existing walker. Lean checks an abstract queue model.
The native pthread implementation has separate stress and sanitizer tests.
Use `make -C examples/blood replay-workers` to replay the vote and tables.

The [single-producer follow-up](examples/blood/lab/apple/stream/README.md)
adds proofs for the C queue arithmetic. Streaming file jobs won 81/96
fresh pairs and used 4.57% more CPU, so it stayed out of production.
Use `make -C examples/blood replay-stream` to check the comparison and
the separate directory and file I/O measurements.

The [M4 build](examples/blood/lab/apple/overlap/README.md) limits
unsorted parallel numbered searches to four workers. It won 95/96
fresh pairs, with 1.282× elapsed speedup and 45% less CPU time.
Run `make -C examples/blood m4` to build the promoted executable at
`examples/blood/build/m4/cgrep` beside the generic Apple CLI.
`make -C examples/blood replay-overlap` checks the vote without retiming.
Lean checks the C queue arithmetic. Native stress tests exercise the
pthread implementation.

A [matched M4 comparison](examples/blood/lab/apple/handoff/README.md)
retested the earlier prototype and two new file-opening strategies.
The fastest test-passing alternative passed its project proof but
won only 49/96 fresh pairs. The M4 release stayed in place.
Run `make -C examples/blood prove-handoff replay-handoff` to check
the queue transitions, source mutations and decision from a fresh checkout.

The [M4 query builds](examples/blood/lab/apple/queries/README.md) add
NEON literal searches and batched JSON selection. They won 92/96 and
96/96 fresh pairs against the previous Apple executables. Across two
direct comparisons, the pair beat Blood's median on all 20 process
workloads and 10 of 12 bbench tasks. The [workload tables](examples/blood/lab/apple/queries/RESULTS.md)
show which reached 2×. Run `make -C examples/blood prove-queries replay-queries`
to check the proofs and decisions, then `make -C examples/blood m4-queries`
to build the opt-in pair.

On Darwin, `make -j4 check-isolated` selects `check-apple`. It rebuilds
the source verifier and runs the parser, frontend, loops, procedures,
projects, driver bounds, decision, map, audio and short-literal checks.
The Linux self-host suite, including release and bootstrap-dependent
tests, and the ELF machine checks require a Linux build. The Blood CLI
and SQLite demo commands remain separate.

## Agent proposals

[Synthesize and prove a new byte scan](toolchain/Scans.md) on Apple
Silicon. The search builds NEON expressions and pass schedules from
scalar C. Lean checks both sources against an independent specification
and supplies counterexamples for failed expression rewrites.

```sh
make scan-check
python3 -B toolchain/scan/agent.py examples/scan --target apple-silicon --budget 240 --frozen
```

The [frozen optimizer](examples/transfer/README.md) transferred to two
new scalar ports and one randomly drawn signal query. The M4 kernels
won 108/108 fresh pairs against their scalar versions. For both ports,
Clang compiled the corrected expression and the shared NEON alternative
to the same binary. [Per-workload results](examples/transfer/RESULTS.md)
separate screening and confirmation. Run `make scan-replay` to regenerate
the proposals, repeat the proofs and check the original votes. The
optional `make scan-external` checks the ports against macOS wc and FFmpeg.

[Schedule loops under a fixed contract](toolchain/Scheduling.md) on Apple
Silicon. Try runtime loop interchange for an integer matrix product, or
tile, reorder, interleave and software-pipeline NEON byte scans. The
[paired measurements](examples/schedules/RESULTS.md) start from the
existing NEON kernels and the original matrix loop order.

```sh
make schedule-check
python3 -B toolchain/schedule/tune.py examples/schedules/product --kind product --budget 240
make schedule-replay
```

[Optimize strided numerical kernels](toolchain/Numeric.md) on Apple
Silicon. The compiler checks reduction dependencies, cache and register
tiling, panel packing, NEON instructions and software pipelining. Strict
binary32 keeps scalar rounding order. The [transfer study](examples/numeric/RESULTS.md)
uses the same frozen optimizer for convolution, FIR filtering, tensor
contraction, squared distances and a 3D stencil.

```sh
make numeric-check
python3 -B toolchain/numeric/opt.py examples/numeric/matrix --frozen --budget 360
make numeric-replay
```

[Optimize computation graphs](toolchain/Graphs.md) with ranked proof
checking and incremental Lean compilation. The graph checker supports
fused elementwise operations, ordered reductions, CSR reads, two levels
of tiling, alternate scratch layouts, disjoint worker partitions and
shape-dependent dispatch. The [transfer report](examples/graphs/RESULTS.md)
records ten applications, the squared-distance regression case and
the cost of checking the earlier 36 numerical sources.

```sh
make graph-check
python3 -B toolchain/graph/opt.py examples/graphs/dense --frozen --out build/my-layer
make graph-replay
```

[Compare new C implementations](toolchain/Optimization.md) under a fixed
contract, run the fresh holdout and replay the decision with Python 3.
The [promoted NEON counter](toolchain/Optimization.md#fused-neon-scan)
won 36/36 held-out kernel pairs on an M4 with a 1.61× aggregate speedup.

```sh
python3 toolchain/optimize.py examples/blood/short/optimize.json --target apple-silicon --budget 120
python3 toolchain/optimize.py examples/sqlite/length/optimize.json --target apple-silicon --budget 210
make -C examples/sqlite -j2 demo
```

The uncached Blood comparisons for the [production build](examples/blood/lab/apple/compact/README.md)
and [five-byte trial](examples/blood/lab/apple/five/README.md) use whole
commands. Run `make -C examples/blood replay-apple` to check the records.
