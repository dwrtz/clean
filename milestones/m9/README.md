# CLean M9

M9 is an open-addressed hash table in C17 with Lean proofs for linear probing, wraparound, rehashing, failed allocations, recovery and destruction. It uses the verifier and allocator shipped in M8 unchanged. The record gained a live-key count. Recompile clients with [table.h](table.h) and initialize a fresh record. Never reinterpret an M8 record as M9.

Start with [RESULTS.md](RESULTS.md) for the findings. The [benchmark notes](bench/README.md) include the timing distributions, paired comparisons, probe counts, peak storage and reproduction instructions. The [C implementation](projects/table/unit.c), [contract](projects/table/Spec.lean) and [proof](projects/table/Proof.lean) are separate files.

## Try the table

From the extracted directory on x86-64 Linux, verify the archive contents and link the production example against the recorded Clang objects.

```sh
sha256sum -c SHA256SUMS
gcc -std=c17 -O3 example.c evidence/table/unit.o evidence/table/allocator.o -o example
./example
```

The example inserts 1,024 keys, retrieves 3,072 at key 1,024 and frees the table. It links no Lean runtime or tracking code. To rebuild the original C locally, replace the two object paths with `projects/table/unit.c runtime/allocator.c`. A different toolchain can produce different machine code.

Use `Table t = {0};` and do not edit, shallow-copy or share the record while it owns storage. Every nonzero size_t is a valid key, and values may include zero. Put returns false for key zero, a rejected size or an allocation failure. Existing keys can be updated at the growth limit without allocating. Get writes the first output word only on a hit. Provide a separate, initialized, writable output. Call destroy when finished, including on error paths. Destroy resets the record for reuse.

## Force failures and retry

```sh
gcc -std=c17 -O3 demo.c evidence/table/unit.o runtime/tracking.c -o demo
./demo
```

The [demo](demo.c) uses the same optimized object as the production example and links a test allocator. It fills a wrapped cluster of seven keys, updates twice without allocating, denies the first allocation once and the second twice, retries and destroys the table. Each failure checks all words, allocation identities, the mapping, the output on a miss and the allocation counts. Compare with [the recorded output](evidence/demo.txt).

## Replay from source

The reference machine used x86-64 Linux, Python 3.12.16, Debian Clang 19.1.7 (3+b1), Lean 4.24.0, GCC 14.2, GNU binutils 2.44 and glibc 2.41. Python and Lean use their standard libraries. Install the toolchains separately. Full replay also requires GCC's ASan and UBSan runtimes. If using elan, select the actual compiler binary with `export LEAN="$(elan which lean)"` from this directory, since some checks run in temporary directories.

```sh
export CLANG="$(command -v clang-19)"
export LEAN="$(command -v lean)"
python3 -B clv.py verify projects/table
python3 -B clv.py replay projects/table --out evidence/table
python3 -B check.py --full
```

Default `check.py` checks verifier files, 46 unit tests, five exact verification bundles, the client proofs and eight formal refutations. Use `--fresh` to rebuild without requiring historical native bytes. The Lean model and client audit must still match. Full mode also replays the demo, stress, negative and differential suites and checks the benchmark executables, workloads and statistics. For the optional historical regression check, add `--m8 ../C-Lean-M8` to point to an extracted M8 archive. The M8 benchmark source, object and receipt are already included under bench.

### Lean only

The standalone M9-HashTable.lean file combines the checked semantics and program with two downstream clients. Retry.lean proves repeated failure, successful retry, lookup and destruction, and constructs a reachable wraparound example. ProbeBound.lean bounds the exact number of lookup guard evaluations. Their checks use the same Lean kernel as the application.

```sh
cat evidence/table/Checked.lean clients/Retry.lean clients/ProbeBound.lean > /tmp/M9-HashTable.lean
"$LEAN" -t0 -DmaxHeartbeats=4800000 -DmaxRecDepth=4096 -DwarningAsError=true -Dlinter.unusedSimpArgs=false /tmp/M9-HashTable.lean
"$LEAN" -t0 -DmaxHeartbeats=4800000 -DmaxRecDepth=4096 -DwarningAsError=true -Dlinter.unusedSimpArgs=false evidence/refutations/Refutations.lean
```

The standalone files check proofs against their embedded models. To rebuild the model from C and verify the receipt, run the CLI. The archived core still identifies itself as M8 because M9 makes no changes to the verifier.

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
