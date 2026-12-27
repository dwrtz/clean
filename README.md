# CLean

CLean pairs C with Lean 4 proofs. Write a function in a supported C subset, state its contract in Lean and build it with the CLean driver. The resulting program runs without Lean or runtime proof checks.

The compiler is written in C17 and can rebuild itself. Lean checks the translation, the contracts and selected parts of the compiler. [FTLC](https://rysana.com/ftlc) generates machine code by default.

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

## Choosing a verification method

| C code or obligation | Start here |
| --- | --- |
| Unsigned scalar functions | [Scalar grammar and contracts](toolchain/README.md#compile-a-scalar-unit) |
| Branches, loops, calls, struct fields and indexed memory | [Stateful procedures](toolchain/Procedures.md) |
| Compaction, gather, scatter and clear | [Counted buffer loops](toolchain/README.md#counted-buffer-loops) |
| Arithmetic on float or integer buffers and equivalence of batched execution | [Arithmetic loops](toolchain/Vector.md) |
| Selected unsigned expressions inside larger C files | [Source bindings](toolchain/Bindings.md) |
| Contracts across files and reusable proof modules | [Verification projects](toolchain/Projects.md) |
| Allocation, disjoint subspans, reuse and stale handles | [Region ownership](toolchain/Region.md) |
| A bounded single-producer, single-consumer ring | [Channel semantics](toolchain/Channel.md) |
| Return values computed by supported x86-64 object code | [Machine checker](toolchain/Machine.md) |

## Projects and tests

| Project | Start here | Run from the repository root |
| --- | --- | --- |
| [Toolchain](toolchain/README.md) | Supported C syntax, self-hosting and proof boundaries | `make self-test` |
| [Audio](examples/audio/README.md) | Multicore 48 kHz to 44.1 kHz conversion with independent clocks and a jitter buffer | `make audio-demo` |
| [Channel](examples/channel/README.md) | C11 ring buffer with verified guards and wraparound addressing | `make project-test` |
| [Concurrent map](examples/map/README.md) | Incremental resizing and reader-safe reclamation | `make demo` |

Run `make -j4 check-isolated` for a fresh build and the full suite with a restricted PATH. The audio shared library, linker tests and optional ELF checks use GCC by default. Use `make ftlc-test` to run the bootstrap, frontend and project checks, audio proofs and static audio tests with FTLC alone. See [compiler selection](toolchain/README.md#compiler-selection) for overrides.

## Verification scope

CLean validates scalar translations against an independent Lean parser. For counted loops it proves access bounds, final values and preservation of untouched cells. Callers must supply valid spans and respect the declared bounds. The compiler also checks its own cursor, parser progress, arena traversal, byte copying and twelve scalar functions.

The audio and map examples use the same public verifier as other projects. Their recipes choose the proofs and pinned inputs. Their native test harnesses live under [examples](examples/).

The supported C grammars have explicit limits. Project proofs can reason about other code through models and selected bindings. Verifying one of those models does not automatically establish that every C statement, allocator, thread interleaving or compiled instruction satisfies it. Eight host C units still contain trusted code. See the [trust boundary](toolchain/README.md#trust-boundary) and [remaining self-verification work](toolchain/README.md#remaining-self-verification-work).

The audio example includes a [proof of how much buffer space is sufficient](examples/audio/BUFFER.md) under explicit bounds on callback timing and rate tracking. Run `make audio-proof` for the Lean checks and `make -C examples/audio budget` for the native boundary tests and trace replays.

## History and license

The [original design](https://github.com/dwrtz/clean/blob/dc47af21d20b0a8a046989b687a2f5c1357e8cc3/docs/C-Lean-Design-Spec.md) and [milestone snapshots](https://github.com/dwrtz/clean/tree/dc47af21d20b0a8a046989b687a2f5c1357e8cc3/milestones) remain available in Git history, including the earlier frontends, experiments and generated evidence.

CLean uses the [Apache License 2.0](LICENSE) and is independent of [Certora’s CLean](https://github.com/Certora/clean).
