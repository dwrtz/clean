# CLean M12 · Batched concurrent map

A caller supplies up to 64 independent reads and writes. The map takes one mutex per distinct shard and places every reply in its original slot. The C implementation uses the unchanged M9 table and M11 mutex wrapper. Lean checks the grouping algorithm, concurrent execution model and observable results. The mapping from the two native adapters into this model remains trusted.

Start with [the measurements and guarantees](M12-RESULTS.md), [the C example](batch_example.c) or [the offline history viewer](Batch-Histories.html). The viewer opens on history 003, where one thread saw only one of a concurrent caller's two writes. The [full benchmark tables](bench/COMPARISON.md) contain both runs.

## Run the C example

From the extracted directory on Linux x86-64, check the files and build directly from source.

```sh
sha256sum --quiet --check SHA256SUMS
gcc -I. -std=c17 -O3 -pthread batch_example.c runtime/batch.c projects/table/unit.c runtime/allocator.c -o /tmp/clean-source
/tmp/clean-source
```

The ten [expected replies](evidence/batch-demo.txt) include two different reads of key 1 and a rejected write to key 0. The program also checks a scalar read after the batch. To use the Clang objects bound to the [M12 receipt](evidence/batch/receipt.json), run

```sh
gcc -std=c17 -O3 -pthread batch_example.c evidence/batch/unit.o evidence/batch/allocator.o evidence/batch/batch.o -o /tmp/clean-batch
/tmp/clean-batch
```

[batch.c](runtime/batch.c) includes [cmap.c](runtime/cmap.c) to share the private shard layout. Link batch.o only once and omit cmap.o. Both the scalar and batch APIs are available. Neither the native API nor the compiled table requires a Lean runtime.

## Caller contract

[batch.h](batch.h) includes [cmap.h](cmap.h). A successful `cm_create` accepts a power of two from 1 through 256. Safely publish its opaque handle to the workers. The supported ABI uses 64-bit size_t, 24-byte requests and 16-byte results.

```c
bool cm_batch(CMap *map, const CMRequest *req, CMResult *res, size_t count);
```

| Input | Meaning of res[i].ok | res[i].value |
|---|---|---|
| `{key, fallback, false}` | The lookup found the key | Stored value on a hit, fallback on a miss |
| `{key, value, true}` | The insertion or update succeeded | Supplied value, even on failure |

- An empty batch returns true without touching memory. For nonempty requests a null pointer or a count above 64 returns false before doing any work. True means every request produced a reply. Check each status separately.
- Supply a live map and separate, aligned arrays of at least count elements, private to the caller throughout the call and disjoint from map storage. Initialize all request fields. Read the results after return. Key zero is reserved and always misses or fails. Zero is a valid value.
- The implementation visits shards in ascending order and follows input order within each shard. Every request on a key sees the earlier successful writes to that key in its batch. A denied insertion leaves the mapping intact. Remaining requests still run. There is no batch rollback, multi-key snapshot or ordering guarantee by input position across shards.
- A call never holds two mutexes. Independent callers can operate concurrently. A thread can block during another caller's resize. Prevent cancellation and nonlocal exits. Unexpected mutex errors during locking, unlocking or destruction abort.
- Stop admissions and wait for **every** caller to return before destroying the map exactly once. Include callers waiting for a mutex. The API relies on external lifetime management. The [M11 notes](M11-README.md) cover initialization failure and the scalar contract.

## Check the release

The reference environment used x86-64 Linux, glibc, Python 3.12 with the standard library, Debian Clang 19.1.7 (3+b1), GCC 14.2, GNU binutils and Lean 4.24.0 with Std. Set CLANG and LEAN to absolute executable paths if necessary. Select Lean in the environment so it also works from a temporary directory. Full testing uses GNU linker wrapping, pthreads, sanitizer runtimes and CPU affinity. Reproducing all benchmark configurations requires eight available worker CPUs and a coordinator CPU.

```sh
python3 -B -u check12.py
python3 -B -u check12.py --full
```

The first command verifies pinned inputs, runs inherited unit tests, rebuilds the proofs and objects, compares the receipt and replays recorded histories. The second includes those checks plus the C example, stress and fault injection, integrity mutations, timed smoke tests and recomputation of both benchmark archives. See [the clean replay log](evidence/batch-replay.txt). Exact object hashes depend on the pinned toolchain. Replay checks the recorded observations and statistics. Collect fresh timings separately using the [benchmark instructions](bench/README.md).

To generate or verify the proofs independently, use a fresh output path for verify.

```sh
python3 -B batch.py verify projects/table --out /tmp/clean-m12-fresh
python3 -B batch.py replay projects/table --out evidence/batch
python3 -B batch.py emit projects/table > /tmp/M12.lean
lean -t0 -DmaxHeartbeats=4800000 -DmaxRecDepth=4096 -DwarningAsError=true -Dlinter.unusedSimpArgs=false /tmp/M12.lean
```

The same Lean command works for the standalone M12-Batch.lean and M12-Checks.lean. The first is [Checked.lean](evidence/batch/Checked.lean) with 96 audited declarations. The second includes nine model tests and four witness theorems for 109 total. Its digest and extra audits are in [batch-case-audit.json](evidence/batch-case-audit.json). Running the external recorded data through the checker also requires the Python replay above.

## Read the proof

| Module | Responsibility |
|---|---|
| [Grouping](core/Grouping.lean) | Bit mask equals modulo. Reverse insertion into 256 heads and up to 64 links produces the stable plan. Checked traversal covers every slot once and stops at sentinel 64. The single-item and single-shard paths agree. |
| [BatchHistory](core/BatchHistory.lean) | Each fresh call ID owns distinct logical slots. An admitted finite schedule projects to a prefix of each caller's start, shard groups and finish. |
| [BatchExec](core/BatchExec.lean) | Every planned slot runs the M9 operation on its selected shard. The resulting history obeys the M11 sequential map specification and real-time constraints. |
| [BatchCertificate](core/BatchCertificate.lean) | Batch.verified establishes existence of executions, map invariants, individual linearizability, exact completion and quiescent retirement. Batch.write_denied characterizes failed writes. |
| [BatchSwap](core/BatchSwap.lean) | Batch.reorder preserves state and results under adjacent swaps across distinct shards with allocation permissions fixed per request. Batch.interleaved transfers linearizability when this relation leads to an admitted schedule. |
| [BatchWitness](tests/BatchWitness.lean) | Validates finite records and proposed group orders. The non_atomic theorem rules out whole-call serialization for the checked example pattern. |

The M9 C frontend translates the table worker. The correspondence of the handwritten pthread adapter and batch loops to the modeled scheduler, buffers and grouping operations remains a review obligation. We also trust the frontend, ABI, toolchain, allocator and mutex behavior. Hash checks fix the reviewed inputs and reject changes. They cannot by themselves prove semantic equivalence. There is no machine-code proof, progress bound, starvation guarantee or guarantee about misuse of a retired handle. This verifier targets the supplied map and [profile](batch.json).

For the preceding scalar release use [M11 results](M11-RESULTS.md), [its benchmark](bench11/README.md) and `python3 -B -u check11.py --full`.
