# C + Lean M5 · A verified ring buffer

**Start with the runnable example.** The `selected/` directory contains the first finalist that cleared the local performance policy, the public C header, a malloc/free adapter and a demonstration. See `RESULTS.md` for the measurements, the scope of the proof and the cost of transferring the M4 workflow.

```sh
cd selected
cc -std=c17 -O3 demo.c ring.c allocator.c -o demo
./demo
cd ..
```

The demo leaves four words wrapped around an eight-slot allocation. The logical queue contains 7, 8, 9 and 10. It duplicates three words across the wrap without allocation, then duplicates four more after growth. An invalid slice is rejected. Finally it verifies each of the eleven words and destroys the owner. The example assumes a compiler with `__builtin_memcpy`, such as Clang or GCC. Exact proof binding and reported timings use the verifier's Clang flags.

The alternate `masked/` folder has the same layout and API. It uses masks without switching to bulk copies. Build one folder at a time. Both implement the same FIFO behavior. For very short transfers the masking-only path is the stronger baseline. `validation/Comparison.lean` is a standalone proof comparing these two runnable implementations directly.

## Contract

Each ring owns one header and at most one live allocation at an API boundary. The word type is `uint32_t`. The implementation assumes an x86-64 Linux LP64 ABI and a 32-byte header. Length and capacity count words. Capacity is zero or a power of two from 4 through 2⁶¹. Only the active logical range is initialized. Empty rings can retain both storage and a nonzero head. Zero-length external transfers accept a null data argument.

| Function | Behavior |
|---|---|
| `ring_init(r)` | Initialize a fresh unowned header to the empty state. |
| `ring_reserve(r, need)` | Retain existing storage when sufficient. Otherwise double from current capacity or four until the request fits. Copy the FIFO to offset zero in fresh storage before releasing the old owner. |
| `ring_write(r, src, n)` | Append all n external words in order, growing if required. |
| `ring_read(r, dst, n)` | Return and consume exactly n oldest words. If fewer than n are live, fail without writing any output. |
| `ring_append(r, offset, n)` | Duplicate n words from the ring itself, beginning at a logical offset measured from the old head. Require offset ≤ length and n ≤ length − offset. Recompute physical addresses after growth. |
| `ring_destroy(r)` | Release any allocation and reset. Repeated destruction and reuse are valid. |

An operation returning false preserves the header, allocation identity and FIFO contents. Read failure also preserves the caller's output. Check every Boolean result. Too large a request, an invalid slice, an insufficient read and an allocator refusal are defined failures.

**Aliasing matters.** Own the header exclusively. Never shallow-copy a live owner or call init over live storage. Keep external input and output buffers valid for n words and separate from the header and backing array. Use `ring_append` for an internal copy. The source and destination then share the allocation but occupy provably disjoint slots. A raw pointer into the old ring would become invalid if growth moved the buffer. Release borrows before mutations and call destroy on each exit path. The API assumes sequential use.

## Reproduce the checks

Run commands from the unpacked `clv5` root. The recorded environment used Linux x86-64, Python 3.12, Debian Clang 19.1.7 (3+b1) with resource headers, GCC 14.2.0-19 with ASan and UBSan runtimes, GNU binutils, glibc 2.41 and Lean 4.24.0 with Std. No network, model server or mathlib is needed. Set `CLANG` and `LEAN` to absolute executables as required. If using elan, install the pinned version first and export the toolchain so subprocesses launched in temporary directories find it.

```sh
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
lean -t0 -DwarningAsError=true evidence/01/Finalist.lean
python3 -B overview.py
python3 -B regression.py
python3 -B differential.py
python3 -B codegen.py evidence/01
python3 -B compare_proofs.py
```

The standalone Lean file contains both extracted programs and the mathematical definitions. The overview checks the recorded decisions. Regression exercises the positive and negative controls. The differential test executes the formal interpreter and two C builds on identical operation histories. The code-generation tool checks the exact object hashes before printing disassembly. The archive contains reference outputs under `validation/`.

```sh
python3 -B replay_all.py
for run in 01 02 03
do
    python3 -B contrast.py "evidence/$run" "contrasts/$run.json" --replay
done
```

Full replay regenerates proposals and proof attempts, runs the native tests, checks the standalone proof in a new process, and recomputes decisions from the paired raw timings. It verifies source, flags, tool versions and binaries. Other toolchains can produce different bytes. The secondary comparisons independently rebuild the masked loop and the original finalist. No retrospective measurement changes a recorded selection. The replay script optionally accepts `--jobs 3` for parallel rebuilds.

### Launch a fresh search

```sh
python3 -B m5.py search trial-04 --seed 606721
python3 -B m5.py replay trial-04
python3 -B contrast.py trial-04 trial-04-mask.json
python3 -B contrast.py trial-04 trial-04-mask.json --replay
```

Use a fresh directory and a positive 32-bit seed. The input seed controls exploration. The review process draws a separate confirmation seed only after recording the selected binary pair. New timings generally produce new results. Run experiments serially on an otherwise idle machine with CPU affinity support.

## What to inspect

- `baseline/ring.c` uses remainder per word. `generator.py` emits 22 configurations crossing two indexing choices with plain loops or ten bulk thresholds. At the threshold, reserve, read and write handle at most two contiguous spans. Self-append always uses an indexed loop.
- `frontend.py` recognizes the submitted typed AST by comparing it with the complete AST of the corresponding generated reference. It normalizes local names and Clang IDs and checks source tokens, markers and declaration identities. The frontend accepts a deliberately faulty missing-release variant for negative verification. Arbitrary new C algorithms require their own lowering rules.
- `lean/Loops.lean` and `lean/Ownership.lean` are the unchanged M4 modules. `Layout.lean` proves the physical address laws. `Ring.lean` verifies capacity growth, the circular representation and gathering. `Flow.lean` verifies copies, stores and ownership. `History.lean` composes the commands and supplies a leaking counterexample. `challenge.lean.in` binds the extracted programs.
- `m5.py`, `audit.py`, `validator.py` and `review.py` implement bounded search, checks, receipts and independent admission. The controller permits one invariant repair. It first tries the deliberately insufficient bound i ≤ k, then adds k ≤ capacity and the word-count bound. A fresh binding is mandatory and object bytes must remain identical.
- Each `evidence/NN` includes the baseline and eight complete submissions, proof attempts, native results, calibration and screening samples, a rejected leaking control, the frozen choice, a self-contained proof, the paired confirmation, the decision and receipts. The verifier builds from private temporary copies and never loads candidate-supplied scripts. Local checksums detect accidental drift. They are unsigned and do not protect against a hostile administrator.
- For the transfer comparison, pass the extracted M4 project to `python3 -B transfer.py ../clv4`. The archived measurement is `validation/transfer.json`. M4 is optional and unused by the M5 checker.
