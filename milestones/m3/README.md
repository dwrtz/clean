# C + Lean M3 · A vector that owns its memory

**Result.** Two annotated C17 implementations of the same dynamic array passed one ownership and contents contract in Lean 4.24.0. The main theorem covers every finite sequence of supported operations and every pattern of allocation successes and failures. Starting from a fresh header and ending with destruction, the modeled vector has no live allocation IDs and has released exactly as many blocks as it acquired.

This is a proof about the operations extracted by a small, trusted Clang frontend. The optimized C objects also passed native tests. The connection from C to the model and from C to machine code still depends on trusted software. This prototype covers one family of functions, with two copy strategies.

**Performance decision.** Keep the C loop as the default for this experiment. Clang vectorized it. It was faster for building small vectors in both runs. The guarded `memcpy` version reduced the vector object's code size by 49% and had a small advantage in both large growth trials, with substantial uncertainty in the second. Both objects stayed byte-for-byte identical after erasing the contract comments. Neither links a Lean runtime.

## Run it

From the extracted `clv3` directory, try the C program alone with a C17 compiler. Select one implementation per build because both export the same symbols.

```sh
clang-19 -std=c17 -O3 -Isrc src/vec.c src/allocator.c demo.c -o demo
./demo
```

The output is `99 99 99 42 7`, one number per line. Substitute `bulk/vec.c` for `src/vec.c` to try the other version. The demo grows through an allocation boundary, then drains the vector. Every exit path calls `vec_destroy`.

The checker uses Python 3.12 with the standard library, Linux x86-64 LP64, Clang 19 with its resource headers, GCC with glibc development headers, GNU binutils, and Lean 4.24.0 with Std. The recorded run used Debian Clang 19.1.7 (3+b1), GCC 14.2.0-19 and glibc 2.41. Set `CLANG` or `LEAN` to an absolute executable path if needed. If using elan, install the pinned toolchain and export its name for subprocesses running in temporary directories.

```sh
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
lean -t0 -DwarningAsError=true evidence/Checked.lean
python3 -B check.py verify
python3 -B regression.py
bash tests/sanitize.sh
```

The first command after the export checks the standalone proof. The Python verifier rebuilds that proof from the submitted C and Lean sources, audits 17 named theorem dependencies, compiles the two optimized objects, checks annotation erasure and runs both native harnesses. `regression.py` tests the bundled candidates and evidence. The sanitizer command requires GCC's sanitizer runtimes.

```sh
python3 -B check.py replay
python3 -B codegen.py
python3 -B check.py benchmark --out trial-01
python3 -B check.py replay --evidence trial-01
```

Replay compares the regenerated proof, tool versions, source hashes, compiled objects and test executable hashes to the recorded report. It also checks any included timing directories against the vector objects and recomputes the timing summaries from raw paired samples. A different toolchain or linker may fail exact replay. Use `verify` to check a fresh build or `benchmark` with a new directory to record a local trial. The code generation script disassembles each vector object after checking its hash against the bundled evidence. A source-only check of another pair of candidates can use `check.py verify --root DIR` with `DIR/src/vec.c` and `DIR/bulk/vec.c`. The trusted header and allocator still come from this package.

## Ownership rules for callers

A vector holds a pointer, a length and a capacity in 32-bit words. The header occupies 24 bytes on this target. The caller owns the header exclusively and the vector owns its backing allocation. A header with positive capacity must have a live buffer, even when its length is zero. Keep the header, payload and pop output in disjoint storage.

**Initialize only a fresh or unowned header.** Reinitializing a live owner can lose its only pointer. Do not shallow-copy a live vector or release its data yourself. End borrows before a call that can move or destroy the buffer. Keep an index if you need to find a value after growth. Pass a separate writable word to `vec_pop`. Destroy the vector on both normal and error exits. The prototype assumes exclusive, sequential access.

| Operation | Successful effect | Failure behavior |
|---|---|---|
| `vec_init(v)` | Empty, null data, zero capacity | Requires an unowned header |
| `vec_reserve(v, k)` | Keep current storage if it fits. Otherwise allocate exactly k words, preserve all live elements in order and release the old block | Return false if the byte count would overflow or allocation fails |
| `vec_resize(v, k, fill)` | Keep the first min(length, k) words. Fill every new position. Shrinking retains capacity | Same as reserve |
| `vec_push(v, x)` | Append x. Start at capacity 4 and double only when full | Return false if doubling cannot fit or allocation fails |
| `vec_pop(v, out)` | Write the last word and shorten by one, retaining capacity | On empty, return false and leave the output alone |
| `vec_destroy(v)` | Release any owned block and reset the header. Repeated destruction and reuse are valid | Requires an initialized vector |

Every false result preserves the pointer identity, length, capacity, visible contents and owned resources. The suffix past the length is outside the logical sequence. Resizing down and back up initializes the reintroduced words with the new fill value. The maximum element count is 4,611,686,018,427,387,903 on this target. A full push rejects capacities above half this bound before multiplying. This policy can reject a push even if a smaller growth increment would fit.

## What the proof establishes

The proof is split into small source files under `lean/`. The generated `evidence/Checked.lean` file contains all definitions, both extracted programs, theorems and axiom reports. It has no dependency beyond Lean's Std library.

1. **Initialized storage.** `Loops.lean` models the copy and fill loops using indexed reads, bounded writes and a contiguous initialized prefix. The invariant after i writes identifies the exact prefix produced so far. The proofs show that iteration completes within the supplied budget, reads defined elements, and avoids index wrap. Shrinking takes a prefix without reading the discarded words.
2. **Ownership.** `Ownership.lean` gives each successful allocation a fresh generation ID even if the allocator reuses an address. At operation boundaries, the live ID list must equal the header's optional ID. The release count plus the number of live IDs must equal the issued count. Releasing a consumed ID yields an execution fault. The model tracks one vector's portion of the heap.
3. **Growth and failure.** `Operations.lean` and `Stack.lean` separate execution from public postconditions. An execution fault is distinct from a legitimate false result. A successful relocation has a live source and fresh destination. It copies before consuming the old owner. The bulk path checks nonempty source, distinctness, lengths and byte arithmetic before applying the copy contract. `pop_lifo` recovers the last value and exact preceding sequence.
4. **Composition.** `History.lean` proves that every valid step succeeds in the model with the specified reply and remains valid. Each command can need at most one allocation, so a free Boolean choice for that command covers all success and failure schedules. Induction on the history yields the final state. `teardown` in the generated file adds initialization and final destruction. It also covers histories containing earlier destructions and reuse.
5. **Equivalence.** `same_reply` covers success flags, output values and state. `same_history` compares final states under identical commands and allocation choices. Logical IDs express matching ownership transitions across implementations. Actual pointer addresses and allocator latency can differ.

**Peak space.** `peak_payload` checks the maximum requested payload across the live IDs before allocation, while copying and after release for a successful full push. At positive capacity c the maximum is 12c bytes, compared with 8c bytes after growth. At zero capacity it is 16 bytes. For example, doubling 65,536 words temporarily requests 768 KiB and retains 512 KiB. This calculation excludes allocator metadata, rounding, the header and other owners.

## What the checker trusts

The C contract comments name fixed definitions, such as `Vec.push_v1`. `frontend.py` requires six annotated definitions in order, a fixed include, matching declarations, typed field and function identities, and specific control and data flow. The accepted variations include local renaming, equivalent unit strides and the two modeled copy strategies. Clang's typed AST determines the program operands and control choices. The checker pins the header and allocator by content. No C text is inserted as executable Lean syntax.

Lean proves the API from sufficient conditions on that program. Changing a growth factor can violate this policy even when another growth policy could be safe. A frontend rejection means a shape lacks support. A failed sufficient condition alone does not establish a bug. For the central failure cases there are also explicit, independently checked witnesses below.

The trusted boundary includes the Clang parser, Python recognizer and generator, correspondence between the restricted statements and the Lean semantics, Lean checker and standard logical foundations, the native compiler/linker, and the caller and allocator contracts. The axiom audit accepts only `propext`, `Classical.choice` and `Quot.sound`. The allocator may fail without acquiring a block or return fresh, disjoint, aligned storage of the requested size. Release consumes a live base pointer. The bulk variant also relies on `memcpy` for valid nonoverlapping ranges. Allocator internals, `errno`, physical addresses, arbitrary external aliases, other C code, concurrency and machine-code equivalence are outside the proof. Hashes support replay and detection of accidental drift. The bundle has no external signature.

## Broken programs and replay controls

The regression suite mutates source in a temporary directory, reparses it and checks the expected outcome at the intended stage. Broken programs never run as native binaries. All 38 checks passed. Four are positive controls, 15 C mutations fail the Lean conditions, 14 structural edits are unsupported, one admitted proof fails, one unexpected axiom fails the audit and three stale evidence cases fail binding. The full list is in `evidence/regression.txt`.

| Case | Mutation | Independent Lean witness |
|---|---|---|
| C10 | Omit release during successful reserve | `missing_free_leaks` starts with one live word. After growth the pool still contains IDs 1 and 0. Only ID 1 is reachable. |
| C11 | Release before attempting growth, then fail allocation | `early_free_loses_owner` gives an unchanged header whose ID has disappeared from the pool. The failure state violates ownership. |
| C12 | Always return false from push | `false_only_violates_push` uses a vector with spare capacity. The contract requires an append without consulting the allocator. |
| C12 | Release twice | `second_free_rejected` reaches an execution fault on the second consumption of an ID in either growth or destruction. |
| C12 | Copy capacity instead of length | `uninitialized_read` uses one live word and two slots. The second read has no initialized value. |

The suite also changes index arithmetic, byte counts, growth factors, allocation sizes, source and destination order, return values and marker placement. It tests equivalent spelling changes and rejects a stale proof, a changed compiler flag and timings attributed to a different object.

## Native evidence

The same deterministic test ran against each uninstrumented vector object. Four vectors were interleaved. After every operation the harness compared all four headers, live pointers and contents against reference sequences. The allocator checked the requested size and release identity. On growth it checked the copied prefix before releasing the old block. The sequence includes 50,000 pseudorandom operations plus boundary cases and teardown. Counts are **per implementation**.

| Observation | Count |
|---|---:|
| Operations | 58,296 |
| Successful allocations | 7,283 |
| Releases | 7,283 |
| Live blocks at final teardown | 0 |
| Maximum simultaneous blocks across four owners | 5 |
| Forced allocation failures | 3,625 |
| Failures during push, reserve and resize | 1,687 / 949 / 989 |
| Rejected oversized requests | 16 |
| Empty pops | 2,871 |

A second harness linked the real `malloc` and `free` adapter, grew to 220,000 words, checked every pop, destroyed twice and reused the vector. Both harnesses also passed separate AddressSanitizer and UndefinedBehaviorSanitizer builds. LeakSanitizer could not run on this worker and is disabled by default in `tests/sanitize.sh`. Native leak evidence comes from tracking the allocator calls in the first harness. For a host that supports LeakSanitizer, run `ASAN_OPTIONS=detect_leaks=1 bash tests/sanitize.sh`.

## Performance evidence

Both vector units used the same Clang 19 optimization settings, including `-O3 -fno-lto -ffreestanding`. The loop object's text was 1,153 bytes. Clang reported vector width 4 and interleave count 2 for both copying and filling. The bulk object's text was 593 bytes and included calls to external `memcpy`. These sizes exclude shared library code. See `evidence/codegen.txt` for the compiler diagnostics, object hashes and disassembly.

Two separate runs used the same optimized vector objects on a shared AMD EPYC 9V74 worker, pinned to one logical CPU with the same allocator and harness. Each workload used two warmup pairs and 16 measured pairs per run. Input seeds match within pairs and the order alternates. A build includes initialization, pushes, a result probe and destruction. A growth measurement times reserve from a full n-word vector to capacity 2n, including allocation, copying and release. Setup and validation for growth are outside the timer.

The table reports the median paired ratio of loop time to bulk time with a 95% bootstrap interval. Above 1 favors bulk. Counts are words.

| Workload | Run 1 | Run 2 |
|---|---:|---:|
| Build 32 | 0.900× [0.856, 0.944] | 0.875× [0.848, 0.950] |
| Build 4,096 | 1.016× [0.970, 1.065] | 0.999× [0.967, 1.017] |
| Build 65,536 | 1.004× [0.977, 1.046] | 1.008× [0.997, 1.036] |
| Grow 4,096 | 0.966× [0.904, 0.994] | 0.970× [0.953, 1.009] |
| Grow 65,536 | 1.066× [1.005, 1.109] | 1.019× [0.973, 1.071] |

At 32 words the first run took about 108 ns for the loop and 119 ns for bulk. The repeat took 107 ns and 116 ns. For large builds the intervals include parity. These local results depend on allocator behavior, host load, compiler and library dispatch. The two runs use the same seeded workload schedule. They provide an initial comparison on one host. The raw data and summaries live in `evidence/timing/` and `evidence/timing_repeat/`.

The next engineering priority is to let an agent propose a wider range of copy and growth strategies while keeping the public contract fixed. Each new shape currently requires an explicit frontend rule and a checked connection to the model. That limitation has a direct effect on the performance search space.
