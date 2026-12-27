# CLean M11 | A concurrent map in C and Lean

M11 adds mutex-protected shared state to CLean. Each shard owns an unchanged M9 open-addressed hash table, both of its dynamic arrays and a mutex. Get and put acquire the same mutex for a given key. No caller receives a pointer into those arrays.

Start with [M11-RESULTS.md](M11-RESULTS.md), [the C API](cmap.h), [the concurrent client](example.c) or [the checked theorem](core/Certificate.lean). [Histories.html](Histories.html) is an offline viewer for the recorded call histories. The [benchmark report](bench11/README.md) gives all distributions and controls.

## Try the program

From the extracted directory on x86-64 Linux, verify the checksums and link the sample to the recorded objects. Use a trusted source for the archive.

```sh
sha256sum --quiet --check SHA256SUMS
gcc -std=c17 -O3 -pthread example.c evidence/map/unit.o evidence/map/allocator.o evidence/map/cmap.o -o /tmp/cmap-demo
/tmp/cmap-demo
```

The expected output is

```text
4 clients, 16 shards, 16384 private keys and 1 contended key checked.
```

Each worker repeatedly writes and reads a distinct range of keys. Every worker also overwrites the same key. After joining the clients, the example verifies every private mapping, the miss behavior and rejection of key zero. Either client startup or an insert can fail. The example waits for all started clients before destroying the map.

To build a fresh executable solely from source, use

```sh
gcc -I. -std=c17 -O3 -pthread example.c runtime/cmap.c projects/table/unit.c runtime/allocator.c -o /tmp/cmap-source
/tmp/cmap-source
```

This command builds an ordinary C program. The release verification uses Clang with the exact commands and inputs recorded in [the receipt](evidence/map/receipt.json).

## Caller contract

```c
#include "cmap.h"

CMap *cm_create(size_t shards);
bool cm_put(CMap *map, size_t key, size_t value);
bool cm_get(CMap *map, size_t key, size_t *out);
void cm_destroy(CMap *map);
```

- Choose a fixed power of two from 1 to 256. Creation returns NULL for an invalid count, allocation failure or mutex initialization error. A partial initialization destroys precisely the initialized prefix in reverse order. Publish a successful handle through synchronization before other threads access it.
- Use a live map for every get and put. Keys are nonzero unsigned 64-bit words. Zero always misses and its insertion fails. Values can be zero or any other unsigned word. A failed put preserves the entire mapping. An existing key can be updated without allocating. Deletion and multi-key transactions are outside this API.
- Pass a private, initialized output word to get. A miss leaves it unchanged. The output word cannot overlap the map, any backing array or conflicting accesses by another client. Clients may run concurrently. Each operation holds at most one mutex, including during a resize. An application-level read followed by a write is two separate operations.
- Prevent cancellation and nonlocal exits during all calls. Unexpected mutex lock, unlock or destroy errors abort the process. The checked normal execution assumes that these operations succeed. Keep the map opaque, never copy it, and never call the sequential API directly on a live shard.
- Stop new callers and wait for every current caller to return before destroying the map exactly once. This includes threads awaiting a mutex. The implementation relies on this external lifetime discipline and does not count active callers. Destroying NULL is a no-op.
- Every selection uses key modulo shard count. Keys spaced at multiples of the count can all land on one lock. A large count also increases fixed memory cost and the number of separately growing tables. Workload measurements should guide this choice.

## Replay the proofs and tests

The reference environment used Linux x86-64, Python 3.12, Debian Clang 19.1.7 (3+b1), Lean 4.24.0 and Std, GCC 14.2, GNU binutils and glibc. The Python standard library is sufficient. Set CLANG or LEAN to the desired executable paths if necessary. With elan select the toolchain in lean-toolchain in the environment, since Lean also launches in temporary directories. The full run needs Linux CPU affinity, pthreads, GNU linker wrapping, sanitizer runtimes and permission to create threads.

```sh
python3 -B mutex.py verify projects/table
python3 -B mutex.py verify projects/table --out /tmp/m11-fresh-bundle
python3 -B mutex.py replay projects/table --out evidence/map
python3 -B -u check11.py
python3 -B -u check11.py --full
```

Use a fresh directory for verify. The CLI rebuilds the M9 certificate from the actual C and proof sources, compiles the selected wrapper and assembles the Lean modules around that certificate. Replay compares the exact inventory, objects, proofs and metadata. A different compiler or linker can produce different hashes even with correct source. The shipped release is pinned to the particular M9 and M11 files, including the mutex profile and native wrapper. Running freeze to establish a different authority requires a separate review of that new baseline.

The default check reproduces the two evidence bundles, 46 inherited tests, nine concurrency examples and the independent Lean validation of the archived histories. The full check adds the C example, fresh stress and sanitizer runs, mutation tests, benchmark smoke tests and reconstruction of all reported timing statistics. Fresh native histories can have different interleavings. Replay checks that they admit legal orders and compares deterministic resource counts. See [the replay log](evidence/replay.txt).

The main proof can also be checked without Python or a C compiler.

```sh
lean -t0 -DmaxHeartbeats=4800000 -DmaxRecDepth=4096 -DwarningAsError=true -Dlinter.unusedSimpArgs=false evidence/map/Checked.lean
```

## Source and evidence

| Path | Role |
|---|---|
| [runtime/cmap.c](runtime/cmap.c) | Pinned C adapter. Includes the separately compiled global-lock timing control. |
| [projects/table](projects/table) | M9 C implementation, specification, lock and proof |
| [core/Shard.lean](core/Shard.lean) | Actual body evaluations, allocation decisions, abstract view and single-call refinement |
| [core/History.lean](core/History.lean) | Public events, hidden points, call state, ownership and independent linearizability definition |
| [core/Linear.lean](core/Linear.lean) | Per-call and global projections, invariant preservation and proof of linearizability |
| [core/Isolation.lean](core/Isolation.lean) | Exclusive access, rollback, simultaneous locks and commutation |
| [core/Progress.lean](core/Progress.lean) | Progress and bounded remaining work after admissions stop |
| [core/Lifetime.lean](core/Lifetime.lean) | Partial startup cleanup and quiescent destruction |
| [core/Certificate.lean](core/Certificate.lean) | Combined guarantee from creation to release |
| [tests/Negative.lean](tests/Negative.lean) | Nine model checks with positive controls |
| [tests/stress.c](tests/stress.c) and [stress.py](tests/stress.py) | Native calls, controlled failures, lock checks and finite history search |
| [tests/Witness.lean](tests/Witness.lean) and [witness.py](tests/witness.py) | Independent replay of the recorded ordering and the proof of checker soundness |
| [evidence/histories.json](evidence/histories.json) | Observed invocation and response order, arguments, results and proposed sequential witnesses |
| [bench11/results.json](bench11/results.json) | Raw timings, checksums, controls, environment, configuration and computed statistics |

M11 is a standalone concurrent-map experiment. It includes the unchanged M9 sequential implementation that it needs. The M10 fork-join kernel remains separately available. The supplied checker accepts a fixed integration with the M9 table. A new wrapper, route, allocator or API needs a new correspondence review and evidence. Hashes detect changes relative to trusted copies. They cannot establish the correctness of that correspondence or authenticate an unknown archive. Review or isolate code before running it, including Lean elaboration.
