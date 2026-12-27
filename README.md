# CLean

CLean pairs performance-oriented C with Lean 4 proofs. A native C driver translates supported functions into both C and Lean, checks the contracts, and compares the optimized objects from the original and generated C. The resulting programs run without a Lean runtime.

The [compiler](toolchain/README.md) is written in C17. Its [native bootstrap](toolchain/bootstrap.c) lets an installed compiler rebuild itself from source. C emits the code and proof certificates, Lean checks them, and a host C backend generates machine code. The active build and test suite use no Python. Older experiments remain in [milestones](milestones/) for reproducibility.

Both bootstrap stages check twelve scalar compiler functions, the [input cursor](toolchain/cursor.h), [parser control flow](toolchain/parser.h), [bounded storage and traversal](toolchain/arena.h) and a [byte-copy loop](toolchain/bytes.h) used by the compiler itself. The driver, orchestration and parts of the frontends still compile as trusted host C. Applications can verify both scalar expressions and [counted loops over borrowed buffers](toolchain/README.md#counted-buffer-loops).

The repository also includes a [multicore audio processor](audio/README.md) for converting 48 kHz capture to 44.1 kHz playback and the [M18 concurrent map](milestones/m18/README.md).

## Build and verify

Use x86-64 Linux, GCC, GNU Make, GNU binutils, coreutils and Lean 4.24.0. The root `lean-toolchain` selects the Lean version for elan. For tests in temporary directories set `LEAN` to the actual executable, for example with `export LEAN="$(elan which lean)"`.

```sh
make bootstrap
./build/clean build examples/min.c examples/Min.lean build/min
./build/clean build examples/buffers.h examples/Buffers.lean build/buffers examples/buffers_main.c
./build/buffers/clean
make -j3 check
```

The first command produces `build/clean` and its companion `build/verify/` after two successive builds agree byte for byte. To rebuild directly from the installed compiler, run `./build/clean bootstrap`. The [self-hosting test](toolchain/tests/rebuild.sh) repeats this in a fresh tree with no seed binary, project build scripts or cached proof modules.

The first example checks a [C minimum function](examples/min.c) against its [Lean contract](examples/Min.lean). Choose a fresh directory for each example run. Inspect `build/min/Translation.lean` for the source and translation certificate and `build/min/Checked.lean` for the contract.

The [buffer example](examples/buffers.h) keeps the second element of every pair in place. Its [contract](examples/Buffers.lean) proves the output equals the odd-indexed values of the original input and that the suffix remains unchanged. CLean includes the checked header when compiling the [host](examples/buffers_main.c).

The combined suite checks the compiler, archived manifests, M18 replay, audio proofs, native tests and deliberate errors. Use `make -j3 check-isolated` to force a rebuild with only the required executables on PATH. See the [bootstrap and verification guide](toolchain/README.md) for supported syntax, trust assumptions and the extra compiler requirement for exact M18 object replay.

## Run the native demos

```sh
make demo
make audio-demo
```

The map demo inserts 1,024 keys, checks that an overwrite survives a resize and reclaims an old generation once its reader finishes. The second demo runs two simulated devices for one second with about 300 ppm of relative drift. It adjusts the resampling ratio using a bounded jitter buffer. For a common clock, the [fixed-rate converter](audio/FIXED.md) processes float32 blocks in place.

## Verification scope

For scalar functions, the [translation theorem](toolchain/verify/Validate.lean) connects the source, parser trace, generated C and generated Lean. Both outputs preserve the parsed expression's value for every 64-bit input under the checked language semantics. The [self-tests](toolchain/tests/self.sh) deliberately break the compiler and alter certificates.

For buffer loops, Lean checks [source and output](toolchain/verify/LoopSource.lean) against one program and [proves](toolchain/verify/Loop.lean) exact loop counts, in-bounds accesses, non-wrapping indices, final values and preservation of untouched cells. Callers supply valid, disjoint spans and respect the count and stride bounds. The audio processor uses this path for [stereo splitting, gathering and scattering](audio/src/transfers.h). Its [contracts](audio/proof/Transfers.lean) specify which channel each output receives.

The [parser certificate](toolchain/verify/ParserControl.lean) checks bounds on length-delimited reads and advances, positive progress in loops and a decreasing recursion budget. The [arena certificate](toolchain/verify/ArenaC.lean) checks the fixed record array, parameter names and recursive traversal. The parser reuses 512 slots across functions. One walk generates C, Lean and the tree trace. These proofs assume the restricted C templates implement the modeled operations. The surrounding callbacks, driver and host compiler still require trust. See the [proof boundaries and replay instructions](toolchain/README.md#input-bounds-and-parser-progress).

The audio verifier translates six expressions from the [asynchronous callback](audio/src/async_stream.inc) into Lean. The [proof](toolchain/AudioBridge.lean) checks input consumption, phase carry and queue advancement under valid initial conditions across arbitrary tile partitions. A discarded phase or a one-frame over-release fails verification. Native synchronization, filter quality and timing require separate testing.

Historical releases live in [milestones](milestones/). This preserves the original sources, proof evidence and experimental scripts. The current C driver checks the pinned M18 project. It has yet to replace the historical scalar, heap and concurrent map frontends for general changes to those projects.

## Explore the repository

| Start here | What to look for |
| --- | --- |
| [M0](milestones/m0/) and [M1–M2](milestones/m1-m2/) | Byte distance, scalar loops and AVX2 implementations of the same contract |
| [M3](milestones/m3/), [M4](milestones/m4/) and [M5](milestones/m5/) | Owning vectors, optimization with proof replay and a ring buffer |
| [M6](milestones/m6/) | A small example of connecting a C function to a Lean contract |
| [M7](milestones/m7/), [M8](milestones/m8/) and [M9](milestones/m9/) | Buffer ownership, multiple allocations, failure recovery and open addressing |
| [M10](milestones/m10/) | Fork-join parallelism |
| [M11](milestones/m18/M11-README.md), [M12](milestones/m18/M12-README.md) and [M13](milestones/m18/M13-README.md) | A concurrent map, batching and dispatch by size or age |
| [M14](milestones/m18/M14-README.md) and [M15](milestones/m18/M15-README.md) | Lock-free reads and online reclamation |
| [M16](milestones/m18/M16-README.md), [M17](milestones/m18/M17-README.md) and [M18](milestones/m18/README.md) | Incremental resizing, segmented allocation and delayed contiguous resizing |
| [Audio](audio/README.md) | Streaming resampling, a jitter buffer controller and [clock experiments](audio/ASRC-Results.md) |
| [Design proposal](docs/C-Lean-Design-Spec.md) | Original design goals and proposed interfaces. The milestone READMEs document implemented commands. |

To inspect the M18 proof, start with the [C translation unit](milestones/m18/projects/table/unit.c), [Lean specification](milestones/m18/projects/table/Spec.lean) and [generated certificate](milestones/m18/evidence/delayed/Checked.lean). The [native implementation](milestones/m18/runtime/delayed_map.c) and [performance report](milestones/m18/RESULTS.md) show which tradeoffs matter in practice. Open the HTML reports locally after cloning to use the interactive plots.

This project is independent of [Certora’s CLean](https://github.com/Certora/clean).

## License

CLean is licensed under the [Apache License, Version 2.0](LICENSE).
