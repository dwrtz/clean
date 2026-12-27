# CLean M8

M8 verifies C code that owns several independent allocations, including growth that can fail halfway through. The main example stores a hash table in separate key and value arrays. The declarations in the C file are ordinary C17. Contract comments identify the Lean specification, and the verifier generates an executable model of the source. [RESULTS.md](RESULTS.md) covers the guarantees, failure cases and performance.

## Run the collision example

On x86-64 Linux, run these commands from the extracted directory.

```sh
sha256sum -c SHA256SUMS
gcc -std=c17 -O3 demo.c evidence/table/unit.o runtime/tracking.c -o demo
./demo
```

The example inserts key 1, then tries key 65. The two keys land in the same full bucket. The test denies the first allocation once and the second twice. It checks every word, both allocation identities and both keys after each failure. The successful retry doubles capacity to 128, and destroy ends with six allocations, six releases and zero live blocks. See [the recorded output](evidence/demo.txt).

For normal use, link `evidence/table/unit.o` and `evidence/table/allocator.o` into a C caller. The demo uses the tracking replacement to force failures. Link only one allocator implementation. There is no Lean runtime or tracking library in the production build. A caller can use the following interface.

```c
#include <stdbool.h>
#include <stddef.h>
typedef struct { size_t *keys, *values, cap; } Table;
bool table_put(Table *t, size_t key, size_t value);
bool table_get(Table *t, size_t key, size_t *out);
bool table_destroy(Table *t);
```

Start with `Table t = {0};`. Key zero is reserved. All 64-bit values are supported. Put inserts or replaces, returning false on zero key, excessive growth or allocation failure. Get returns false for an absent key and leaves the initialized output unchanged. Destroy releases both buffers and resets the record for reuse. Always call it at the end of the lifetime. Keep the record private. Avoid shallow copies, aliases, overlapping outputs and concurrent use.

## Verify

The reference machine used x86-64 Linux, Python 3.12.16, Debian Clang 19.1.7 (3+b1), Lean 4.24.0, GCC 14.2, binutils 2.44 and glibc 2.41. Install those tools separately. Python and Lean use their standard libraries. Full replay requires GCC's ASan and UBSan runtimes. Point the environment variables at compiler executables. For elan users, select the actual binary with `export LEAN="$(elan which lean)"` in this directory, since some checks run in temporary directories.

```sh
export CLANG="$(command -v clang-19)"
export LEAN="$(command -v lean)"
python3 -B clv.py verify projects/table
python3 -B clv.py replay projects/table --out evidence/table
python3 -B check.py --full
```

The default `check.py` checks the pinned files, 46 tests, five exact bundle replays, the retry client and six proof-based refutations. Use `--fresh` to rebuild the verified programs without requiring historical object bytes. The Lean sources and recorded proof audits must still match. Full replay adds the demo, tracking and production traces, sanitizers, CLI mutations, four-way comparisons and benchmark consistency checks. Repeating the original timing measurements is optional. See [bench/README.md](bench/README.md).

To reproduce the historical compatibility tests with the two earlier archives extracted alongside M8, add `--m6 ../C-Lean-M6 --m7 ../C-Lean-M7`. This re-verifies those sources and compares the exact typed IR, generated Lean and optimized objects against their earlier bundles. The archives are separate.

### Lean only

The following command checks the entire generated table, all application proofs and the retry client. The standalone M8-HashTable.lean distribution is the same concatenation. Each Checked.lean is self-contained. The separate Refutations.lean contains the generated semantics and formal counterexamples for the six defective implementations. Use the CLI to regenerate the model from C and check it against the saved evidence.

```sh
cat evidence/table/Checked.lean clients/Retry.lean > /tmp/M8-HashTable.lean
"$LEAN" -t0 -DmaxHeartbeats=4800000 -DmaxRecDepth=4096 -DwarningAsError=true -Dlinter.unusedSimpArgs=false /tmp/M8-HashTable.lean
"$LEAN" -t0 -DmaxHeartbeats=4800000 -DmaxRecDepth=4096 -DwarningAsError=true -Dlinter.unusedSimpArgs=false evidence/refutations/Refutations.lean
```

## Add a verified multi-buffer unit

1. Start from [fixtures/pair](fixtures/pair). Keep the two includes and the three allocator declarations. With those externs and at least two pointer fields, the verifier selects schema 3. The record holds independent arrays of size_t and scalar metadata. Each function takes one record pointer plus any supported scalars or borrowed buffers. One contract label must end in `.destroy`. That function takes only the record and cannot allocate.
2. Use an initialized record and a distinct fresh local for each replacement. Declare allocations outside loops. Each fresh local has one static move to its owner and each owner can receive at most one such local per function. Before committing, test each pointer against zero and release every already-acquired temporary on failure. A nonzero copy must read initialized words from the matching old owner into its replacement. Release each old owner before installing its replacement. An owner released without replacement must be cleared by assigning zero. The verifier rejects unsupported pointer expressions.
3. Define `invariant` and `initial` in Spec.lean. Define `post` in every `F_function` namespace. The schema 3 permit is a function from static allocation-site index to Bool. The first declaration has index 0. An early return can leave some bits unused. Inspect `regions.json` to check destinations and indices. The tracker instead uses the one-based ordinal of the next executed calls. These indices correspond in the included examples because calls follow declaration order and stop on denial.
4. Run `python3 -B clv.py emit DIR > Draft.lean` to inspect the model. Review the contract and run `python3 -B clv.py lock DIR` to pin that spec together with the ABI, field layout and contract labels. Preserve a trusted copy of the lock. A new lock requires a separate destination or explicit removal of the existing lock.
5. In Proof.lean, supply `theorem proved : Claim` in each function namespace. The typed model checks bounds, arithmetic, lifetime and return paths. Supply loop invariants and termination proofs as needed. Schema 3 names continuations after loops, so the table shares the search argument between put and get. The helpers in core/Multi.lean cover commitment, cancellation, borrow preservation and accounting.
6. Run `python3 -B clv.py verify DIR --out NEW_DIR`. Review the emitted IR, regions, obligations, standalone theorem file, object files and receipt. The verifier adds a satisfiable-input witness per function, derives aggregate accounting and composes whole-lifetime execution from the function claims. Rebuild with `python3 -B clv.py replay DIR --out NEW_DIR` on a clean copy. Only run projects you trust or use a separate sandbox. Lean project inputs are executable.

## Trusted boundary

- Lean checks the generated semantics. The frontend, C-to-IR and IR-to-Lean translations, toolchain, platform, runtime contracts and linkage remain trusted. This is a restricted LP64 C17 profile. It handles exclusive arrays, checked word arithmetic, selected control flow and simple borrows. General aliasing, shared ownership, arbitrary calls, allocation inside loops, realloc, concurrency and nested heap graphs are outside its scope.
- Callers supply initialized, aligned, disjoint storage, with writable output buffers of at least one word. Owned arrays must be private, correctly sized, allocated by the same runtime, and live. The production runtime uses calloc, free and a guarded memcpy. Counts are in words. Correct linkage and allocator behavior are assumed.
- The unsigned receipts and archive checksums detect changes relative to trusted copies. The verifier authority SHA-256 is `d51232d38eb6ae2a0b37987f1ddabbd88cc8c1ffe8620d72b6cb2ee3a55e5b9e`. The recorded before and after digests agree. They supply no independent timestamp. Contract review and trust in the Lean inputs remain necessary.
- Files in evidence/refutations are intentionally broken. The refutation test re-extracts the altered C, rebuilds each claim using the original specification, checks the concrete counterexample in Lean, and runs the independent interpreter. Keep these files out of production links.
