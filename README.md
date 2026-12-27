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
```

The first build bootstraps the compiler twice and compares the outputs. Run `./build/clean bootstrap` to rebuild directly from the installed compiler. Give each example a fresh output directory. To use GCC for both Make and direct invocations, set `export CC=gcc` before running the commands.

- [Minimum](examples/min.c) shows how a [contract](examples/Min.lean) binds to a scalar function. Inspect `build/min/Translation.lean` and `build/min/Checked.lean` to see what Lean checked.
- [Buffer compaction](examples/buffers.h) keeps the second element of each pair in place. Its [proof](examples/Buffers.lean) relates the result to the original input and shows that the unused suffix stays intact.

## Projects and tests

| Project | Start here | Run from the repository root |
| --- | --- | --- |
| [Toolchain](toolchain/README.md) | Supported C syntax, self-hosting and proof boundaries | `make self-test` |
| [Audio](examples/audio/README.md) | Multicore 48 kHz to 44.1 kHz conversion with independent clocks and a jitter buffer | `make audio-demo` |
| [Concurrent map](examples/map/README.md) | Incremental resizing and reader-safe reclamation | `make demo` |

Run `make -j4 check-isolated` for a fresh build and the full suite with a restricted PATH. The audio shared library and linker tests also require GCC. Use `make ftlc-test` to run the bootstrap, scalar and buffer checks, audio proofs and static audio tests with FTLC alone. See [compiler selection](toolchain/README.md#compiler-selection) for overrides.

## Verification scope

CLean validates scalar translations against an independent Lean parser. For counted loops it proves access bounds, final values and preservation of untouched cells. Callers must supply valid spans and respect the declared bounds. The compiler also checks its own cursor, parser progress, arena traversal, byte copying and twelve scalar functions.

These guarantees cover the checked operations. Six host C units still contain trusted code. See the [trust boundary](toolchain/README.md#trust-boundary) and [remaining self-verification work](toolchain/README.md#remaining-self-verification-work).

The audio example includes a [proof of how much buffer space is sufficient](examples/audio/BUFFER.md) under explicit bounds on callback timing and rate tracking. Run `make audio-proof` for the Lean checks and `make -C examples/audio budget` for the native boundary tests and trace replays.

## History and license

The [original design](https://github.com/dwrtz/clean/blob/dc47af21d20b0a8a046989b687a2f5c1357e8cc3/docs/C-Lean-Design-Spec.md) and [milestone snapshots](https://github.com/dwrtz/clean/tree/dc47af21d20b0a8a046989b687a2f5c1357e8cc3/milestones) remain available in Git history, including the earlier frontends, experiments and generated evidence.

CLean uses the [Apache License 2.0](LICENSE) and is independent of [Certora’s CLean](https://github.com/Certora/clean).
