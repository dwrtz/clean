# CLean M9 | Verified linear probing and dynamic rehashing

**M9 passed the correctness and rollback tests using the unchanged M8 verifier.** With 1,023 random keys and almost identical backing storage, M9's median successful lookup took 2.78 ns, down from 7.43 ns for M8. The paired speed ratio was **2.67×**. Building from empty took 15.13 ns per insertion, up from 12.81 ns.

**Choose based on the workload.** M9 helps most when the low bits of the keys concentrate M8's traffic into a few buckets. M9 still has predictable collisions of its own. For 64 keys spaced 255 apart, M9 took 32.51 ns per hit against M8's 1.94 ns. That case rules out a general speedup claim.

## What changed

M8 uses 64 fixed buckets, with a stride of 64 words between successive candidates. One full bucket forces both arrays to grow. M9 uses circular linear probing in contiguous slots. It starts at `key % capacity`, advances by one, and wraps from the last slot to zero. The two arrays still have separate ownership. The record adds `used`, so M9 requires a newly initialized record and a recompiled caller.

The first insertion allocates 15 slots per array. I chose odd capacities that grow by `2 * capacity + 1` so a simple power-of-two key stride can reach every home position. I capped occupancy at half to keep spare slots available. A put searches before considering growth, so overwriting an existing key never needs a new block. A missing key at the threshold triggers allocation and migration. A successful rehash recomputes every occupied key's position before releasing the old arrays. Zero remains the vacancy marker. Values use the full unsigned 64-bit range. There is no deletion.

The abstract map update and failure-atomicity requirements carry over from M8. M9 has a new contract lock for its changed layout, occupancy invariant and growth policy. Removing the C annotations produced byte-identical optimized code. The measured executable uses the ordinary C allocator without Lean or proof bookkeeping.

## Matched performance

All times are median nanoseconds per API call, shown as **M8 → M9**. Build cost averages all inserts from an empty table through the final key, including any resizes. The supplied benchmark covers ten key distributions and four operations.

| Keys and distribution | Hit | Miss | Update | Build per insert |
|---|---:|---:|---:|---:|
| 64 sequential | 1.82 → 2.09 | 1.82 → 2.01 | 2.91 → 2.97 | 3.41 → 18.77 |
| 64 with stride 64 | 16.49 → 2.09 | 29.78 → 2.06 | 18.89 → 2.95 | 236.83 → 11.90 |
| 64 with stride 255 | 1.94 → 32.51 | 1.89 → 60.41 | 2.91 → 34.47 | 3.41 → 44.11 |
| 1,023 random | 7.43 → 2.78 | 11.59 → 3.76 | 8.08 → 3.49 | 12.81 → 15.13 |
| 1,024 random | 7.48 → 2.83 | 11.79 → 2.77 | 8.26 → 3.29 | 12.93 → 24.78 |
| 1,024 with stride 64 | 354.50 → 2.49 | 702.62 → 2.17 | 355.13 → 3.06 | 681.25 → 19.41 |

**The 1,024th random key matters.** At 1,023 keys, M9 has 2,047 slots and cannot insert another absent key without growing. The next insert expands capacity to 4,095 and migrates every prior entry. The quoted build cost is the average over the whole build. An individual insertion at the growth boundary can be much slower.

| Keys and distribution | Retained array bytes | Peak array bytes | Most probes for an absent key on this layout |
|---|---:|---:|---:|
| 64 with stride 64 | 65,536 → 4,080 | 98,304 → 6,112 | 64 → 17 |
| 64 with stride 255 | 1,024 → 4,080 | 1,024 → 6,112 | 1 → 65 |
| 1,023 random | 32,768 → 32,752 | 49,152 → 49,120 | 29 → 24 |
| 1,024 random | 32,768 → 65,520 | 49,152 → 98,272 | 29 → 11 |
| 1,024 sequential | 16,384 → 65,520 | 24,576 → 98,272 | 16 → 1,025 |

Peak storage includes the old and new arrays when both are live. Byte counts exclude allocator metadata and the record. The final column scans every possible home position on the resulting layouts. A timed miss can be much cheaper. After inserting 1 through 1,024, the M9 timing trace lands on vacant slots. An absent query for 4,096 starts at slot 1 and scans all 1,024 occupied slots before reaching a vacancy.

The two optimized versions ran in separate workers pinned to one logical CPU of a shared AMD EPYC 9V74, using Clang 19.1.7 and the same allocator object with LTO disabled. Each workload used three warmups and 30 paired rounds with balanced order. The 95% bootstrap interval for the 1,023-key random hit speed ratio was 2.62×–2.78×. Traces repeat and can train branch predictors. The largest half-run drift was 44% for M8 misses at 1,024 random keys. Read the measurements as descriptive of these key sets and this host. The benchmark directory contains raw samples, the full comparison, probe and allocation audits, and replay code.

## Machine-checked guarantees

- **Search.** Every occupied key is reachable along the circular probe sequence, with no earlier vacancy or duplicate of that key. The proof covers wraparound and uniqueness. Get returns the unique mapped value, preserving the other output words. A miss preserves the full input and proves absence.
- **Cost.** `Project.F_table_get.lookup_bound` proves the minimum successful execution budget is at most `used + 1`. Get has one loop and consumes one unit per guard evaluation. Smaller budgets than the exact probe count fail, and every sufficient budget returns the same checked result. A zero key or empty table takes no probes. The theorem bounds slot probes, independent of CPU timing. The sequential layout above attains the bound.
- **Migration.** `Project.F_table_put.rehash` proves that the new arrays represent exactly the entries from the old prefix visited so far, including wrapped collisions. At completion the entire original mapping and count are preserved. The outer scan and all inner searches terminate. The final insertion changes only the requested mapping and increments the count exactly once.
- **Rollback.** Growth beyond the safe byte limit and first-allocation denial preserve all state. On second denial, the temporary keys block is released. Both old owner fields, all words, the capacity and the entry count are unchanged. The allocation history gains one successful issue and one release.
- **Retry and lifetime.** Any finite mixture of first and second denials can precede a successful retry when growth is admissible and both blocks become available. Lookup then returns the new value. For every admissible finite call sequence from empty, appending explicit destroy leaves both owners empty, no temporary and equal total allocations and releases.

The verifier core and production allocator still match the M8 authority digest `d51232d38eb6ae2a0b37987f1ddabbd88cc8c1ffe8620d72b6cb2ee3a55e5b9e`. The new application has 101 nonblank C lines, 53 contract lines and 759 proof lines. Another 271 nonblank lines cover the client proofs and their audit commands. Five bundles contain 23 audited declarations, with six additional checks for rollback, uniqueness, recovery, the collision example and lookup cost. All used only approved Lean axioms.

## What was tested

| Check | Result |
|---|---|
| Four-way differential execution | 6,260 table calls and 656 two-owner fixture calls agreed across generated Lean, the independent typed interpreter, unoptimized C and optimized C. |
| Native stress | 48,972 tracked calls, including 1,726 first denials and 1,726 second denials. All 5,178 successful allocations were released. The single-threaded test interleaved operations on four live tables. |
| Growth and collision cases | 14,679 migrated entries, 537 wrapped migrations, 1,487 updates at the growth threshold, a 255-key cluster and a 256-probe miss. |
| Production and sanitizers | The 45,520 ordinary calls matched the production objects. AddressSanitizer and UndefinedBehaviorSanitizer reproduced both traces. The tracker supplied native leak counts. LeakSanitizer was disabled on this host. |
| Rejection checks | 22 altered inputs rejected, three positive controls accepted, and eight separate Lean proofs that defective implementations violate their claims. |
| Regression and replay | 46 unit tests, exact replay of five bundles, and 15 byte-identical artifacts from re-verifying all five M8 units. The timing check reproduced both worker binaries and recomputed the statistics for 40 paired workloads. |

The eight counterexamples cover a leaked temporary, double release, missing null check, loss of a live owner, a corrupted old value during rollback, a missing value migration, rehashing under the old modulus and a missing count increment. The old-modulus bug is particularly revealing. Key 15 still exists at slot 0 after growth to 31, but its correct home slot 15 is vacant. A lookup would stop there. A proof that checked only the set of stored pairs could miss that error.

The native demo and `Project.Retry.collision` use seven keys of the form `464 + 465 × j`. Every key starts at the last slot under both capacities 15 and 31. The demo forces three failed attempts to add the eighth, checks every original word after each failure, then succeeds and destroys the table. The final counters are six allocations, six releases and zero live blocks.

## Scope and next decision

Lean verifies the generated model of a restricted C17 program. The frontend, translation, compiler, ABI, linkage, allocator implementations and trusted Lean project inputs remain part of the trust boundary. Callers supply valid, initialized, disjoint storage, exclusive ownership and an explicit final destroy. The result does not cover arbitrary C, shared ownership, concurrent mutation or machine code independently of the compiler.

**Recommended M10 experiment.** Keep the logical map, rollback and probe-bound requirements fixed while separating them from the choice of home slot and capacity policy. Compare several inexpensive, verified integer indexing functions on held-out strides and real traces. Add preallocation for known-size builds and measure it independently. The existing results identify separate costs from clustering and repeated rehashing. Changing both at once would obscure which change helped.
