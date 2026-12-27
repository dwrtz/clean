# CLean

CLean pairs performance-oriented C with Lean 4 proofs. Write the hot path in C, state the contract in Lean and check that the implementation satisfies it within a supported model. The native programs run without a Lean runtime.

This repository contains a research toolchain through milestone 18 and a separate [audio processor](audio/README.md) for 48 kHz capture and 44.1 kHz playback. The toolchain supports specific C constructs and protocols. The audio project uses its own Lean models and native tests.

## Try it on Linux

On x86-64 Linux with GCC, GNU Make and pthreads, run these commands from the repository root.

```sh
make demo
make audio-demo
```

The first demo inserts 1,024 keys into a growing concurrent map. It checks that an overwrite survives a resize and that an old reader can finish before the old storage is reclaimed.

The second runs two simulated devices for one second. Their clocks drift apart by 300 ppm. The playback callback adjusts the resampling ratio using a bounded jitter buffer. It prints queue and timing statistics without opening any audio devices. For a common clock, the [fixed-rate converter](audio/FIXED.md) processes float32 blocks in place.

## Check the code and proofs

Use Python 3.12, Lean 4.24.0 with Std, Clang 19, GCC and GNU binutils. The root `lean-toolchain` pins the Lean version for elan. The verifier looks for `clang-19` by default. Set `CLANG` or `LEAN` to the corresponding absolute executable path if needed.

```sh
make integrity   # Check the published M6–M18 checksum manifests
make proof       # Check the archived M18 Lean file independently
make verify      # Extract from C again, check proofs and build fresh objects
```

For the combined test suite, install the audio test dependencies first.

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements-test.txt
make check
```

`make check` checks the manifests, runs the map demo, verifies M18 from source, runs the verifier unit tests and runs the [audio tests](audio/README.md), including Lean, filter response and clock simulations. Each earlier milestone has separate reproduction instructions.

For byte-for-byte replay, follow the [M18 environment instructions](toolchain/README.md#reproduce-the-checks) and run `make replay`. The archived evidence includes object files built with Debian Clang 19.1.7 (3+b1). Compiler changes can alter those bytes even when the generated proof is identical. The demos build from source.

## Explore the repository

| Start here | What to look for |
| --- | --- |
| [M0](milestones/m0/) and [M1–M2](milestones/m1-m2/) | Byte distance, scalar loops and AVX2 implementations of the same contract |
| [M3](milestones/m3/), [M4](milestones/m4/) and [M5](milestones/m5/) | Owning vectors, optimization with proof replay and a ring buffer |
| [M6](milestones/m6/) | A small example of connecting a C function to a Lean contract |
| [M7](milestones/m7/), [M8](milestones/m8/) and [M9](milestones/m9/) | Buffer ownership, multiple allocations, failure recovery and open addressing |
| [M10](milestones/m10/) | Fork-join parallelism |
| [M11](toolchain/M11-README.md), [M12](toolchain/M12-README.md) and [M13](toolchain/M13-README.md) | A concurrent map, batching and dispatch by size or age |
| [M14](toolchain/M14-README.md) and [M15](toolchain/M15-README.md) | Lock-free reads and online reclamation |
| [M16](toolchain/M16-README.md), [M17](toolchain/M17-README.md) and [M18](toolchain/README.md) | Incremental resizing, segmented allocation and delayed contiguous resizing |
| [Audio](audio/README.md) | Streaming resampling, a jitter buffer controller and [clock experiments](audio/ASRC-Results.md) |
| [Design proposal](docs/C-Lean-Design-Spec.md) | Original design goals and proposed interfaces. The milestone READMEs document implemented commands. |

To inspect the M18 proof, start with the [C translation unit](toolchain/projects/table/unit.c), [Lean specification](toolchain/projects/table/Spec.lean) and [generated certificate](toolchain/evidence/delayed/Checked.lean). The [native implementation](toolchain/runtime/delayed_map.c) and [performance report](toolchain/RESULTS.md) show which tradeoffs matter in practice. Open the HTML reports locally after cloning to use the interactive plots.

## What the proofs cover

Lean checks explicit properties of the models under stated assumptions. In M18 these include resize work bounds and the modeled concurrent history. Translation from C, the compiler, native synchronization and caller obligations remain part of the [trust boundary](toolchain/README.md). The audio models cover cursor arithmetic, buffer bounds and abstract sample correspondence. Native timing, spectral quality and controller behavior are measured separately. Passing these checks gives no general guarantee that arbitrary C is bug-free or that a device will meet its deadlines.

This project is independent of [Certora’s CLean](https://github.com/Certora/clean).

## License

CLean is licensed under the [Apache License, Version 2.0](LICENSE).
