# CLean M10 | Fork-join parallelism

Start with [RESULTS.md](RESULTS.md) for the findings and [bench/README.md](bench/README.md) for measurements. M10 verifies a parallel clip-and-count operation over two independent arrays. The [C worker](projects/clip/unit.c) uses the same restricted C17 frontend as M9. A new [fork-join verifier](fj.py) checks its access pattern, generates a pthread launcher from a pinned template, and checks the worker and its composition in Lean. The generic proofs cover disjoint slices. The CLI currently binds one concrete application.

## Run the C example

From the extracted directory on x86-64 Linux, the simplest run uses the included Clang objects and a C linker with POSIX threads. Only run code from sources you trust.

```sh
sha256sum --quiet --check SHA256SUMS
gcc -std=c17 -O3 -pthread example.c evidence/clip/unit.o evidence/clip/launcher.o -o /tmp/clean-clip
/tmp/clean-clip
```

The [example](example.c) requests four workers for eleven words and checks the count and every output.

```text
Clipped 5 of 11 words to a ceiling of 10.
0 5 10 10 10 3 10 10 10 9 10
```

To build from the C source without invoking the proof checker, use the generated launcher below. Rebuilding with different flags or an edited source invalidates the archived object hashes.

```sh
gcc -std=c17 -O3 -pthread example.c projects/clip/unit.c evidence/clip/launcher.c -o /tmp/clean-local
/tmp/clean-local
```

## API and obligations

```c
#include "parallel_clip.h"

size_t parallel_clip(const size_t *src, size_t *dst, size_t n,
                     size_t ceiling, size_t workers);
```

For each index below n, write the smaller of the input and ceiling. Return the number of inputs strictly above the ceiling. An input equal to the ceiling contributes zero. The input is preserved.

- Supply two separate, initialized, suitably aligned arrays of n live size_t words. Keep src stable and grant exclusive access to dst. No other thread may invalidate either region during the call. In-place operation and partial overlap are outside this contract. A zero length permits null pointers and returns zero without starting threads.
- The caller is included in workers. Zero or one runs on the caller. A larger request is capped by n, with no hardware or workload cutoff. Bound the request to a sensible number in the client. Each additional worker can require a native stack and a 48-byte descriptor. A very large representable request may exhaust system resources.
- If descriptor storage is too large or unavailable, the caller runs the entire job. On creation failure, already launched children keep their chunks. The caller does the remaining suffix and joins exactly the children that started.
- Ensure no cancellation, asynchronous interruption that abandons the call, or interference with join handles. See [example.c](example.c) for one way to disable caller cancellation. Unexpected join errors abort the process. The normal-return proof assumes valid successful joins. M10 offers no deadline guarantee.

## Verify and replay

The reference build used Linux x86-64, Python 3.12.16, Debian Clang 19.1.7 (3+b1), Lean 4.24.0 with Std, GCC 14.2.0, GNU binutils and glibc. No Python packages or Mathlib are needed. Put clang-19 and lean on PATH or use CLANG and LEAN for the executable paths. Use an installed toolchain visible from temporary working directories. With elan, set ELAN_TOOLCHAIN to the contents of lean-toolchain. The full run also needs pthreads, GCC sanitizer runtimes, Clang sanitizer instrumentation, GNU linker wrapping, Linux CPU affinity and permission to create threads.

```sh
python3 -B fj.py verify projects/clip
python3 -B fj.py verify projects/clip --out /tmp/clean-new-bundle
python3 -B fj.py replay projects/clip --out evidence/clip
python3 -B -u check.py
python3 -B -u check.py --full
```

Choose a fresh output directory for verify. The verifier checks the authority and both locks, validates the Clang IR, compiles the worker twice for annotation erasure and compiles the actual generated launcher. It assembles a single self-contained Lean file, requires successful checking and audits 28 named declarations. A bundle contains that file, both native objects, generated C, validated IR, obligation locations and a receipt. Replay requires exact inventory and bytes, including recorded compiler versions. A different build of Clang or Lean may verify the mathematics yet fail byte-for-byte replay.

The ordinary check includes the M9 hash table as a sequential regression plus four older fixtures, 46 unit tests, eight negated worker claims and seven scheduler examples. The full run also compares native stress, differential and mutation results with the archived JSON, links the demo and recomputes timing statistics. It smoke-tests locally available worker counts. Replaying the original benchmark binary hash requires a matching linker and build environment. Fresh measurements have their own command in [bench/README.md](bench/README.md).

The two standalone proof files have no local imports. Check them from the archive with the reference Lean flags.

```sh
for proof in evidence/clip/Checked.lean evidence/Negative.lean
do
    lean -t0 -DmaxHeartbeats=4800000 -DmaxRecDepth=4096 -DwarningAsError=true -Dlinter.unusedSimpArgs=false "$proof"
done
```

## Where to work

| File | Purpose |
|---|---|
| [projects/clip/unit.c](projects/clip/unit.c) | Sequential C loop written by the agent |
| [projects/clip/fork.json](projects/clip/fork.json) | Entry, worker, access roles, split, fallback and reduction |
| [projects/clip/Spec.lean](projects/clip/Spec.lean) and [Goal.lean](projects/clip/Goal.lean) | Reviewed sequential and parallel statements |
| [projects/clip/Proof.lean](projects/clip/Proof.lean) and [Parallel.lean](projects/clip/Parallel.lean) | Worker proof and application of the generic scheduler |
| [core/Partition.lean](core/Partition.lean) | Range bounds, ownership, coverage and reduction |
| [core/Interleave.lean](core/Interleave.lean) | Shared output, private states, per-word steps and correctness |
| [core/Lifecycle.lean](core/Lifecycle.lean) | Failure plan, storage and child lifetime |
| [core/Schedule.lean](core/Schedule.lean) | Combined events, progress, commutation and live reduction |
| [runtime/fork.c.in](runtime/fork.c.in) | Trusted POSIX implementation of the model |
| [tests/BadSchedules.lean](tests/BadSchedules.lean) | Illegal histories and failure recovery examples |
| [evidence/clip/receipt.json](evidence/clip/receipt.json) | Input and artifact hashes, flags and audited dependencies |
| [evidence/replay.txt](evidence/replay.txt) | Clean extraction test log |

When changing this application under its existing contract, edit the C and proof files on a working copy, then verify into a fresh directory. The worker must have the reviewed ABI, one forward loop, private counters, loads only from src at the cursor and a single store to dst at the cursor on every branch. The CLI rejects unsupported operations. The exact loop outcome, bounds, count and termination still require proofs. Use `python3 -B fj.py emit projects/clip` to inspect the assembled proof. Emitting alone performs no Lean check.

The freeze and lock commands are for establishing new reviewed baselines. A change to the launcher, proof rules, ABI, profile or goal requires review. Replacing a lock to make a failed candidate pass changes the question being verified. The release pins in check.py, evidence hashes and SHA256SUMS detect drift relative to a trusted copy. They do not authenticate the publisher. Lean project files are trusted inputs and must be reviewed or isolated before running them. The directive filter is a guardrail, with no security sandbox.
