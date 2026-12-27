# CLean M8 | A growing hash table that survives partial allocation failure

**The acceptance test passed.** When the new keys array is allocated and the new values array fails, the verified C program releases the temporary keys array. The model preserves both old arrays, their allocation identities, every word and the capacity. The successful allocation and its release both remain in the history. The operation returns false.

The follow-up proof covers any finite sequence of first- or second-allocation failures. When both allocations are finally permitted, the retry installs the new mapping, a lookup returns the inserted value, and explicit destruction balances all allocations. This conclusion assumes a valid table, a nonzero key requiring growth and a capacity that can safely double.

**Performance finding.** The proof has no runtime component. Removing the contract comments produced the identical optimized object. The choice of data layout matters considerably. At 64 keys the table used 1 KiB with an even distribution and 64 KiB with all keys in one bucket. Median successful lookup took 2.12 ns and 23.00 ns respectively on this machine.

## What the caller sees

A zero-initialized table has no storage. Inserting key 1 with value 9 creates two 64-word arrays. Key 65 lands in the same bucket. Its insertion must grow both arrays. The native demo forces the following sequence against the exact optimized table object.

| Event | Capacity | Live block IDs | New allocations | Releases | Observable result |
|---|---:|---|---:|---:|---|
| Insert 1 | 64 | 1, 2 | 2 | 0 | 1 maps to 9 |
| Deny first request | 64 | 1, 2 | 0 | 0 | Both arrays unchanged |
| Deny second request | 64 | 1, 2 | 1 | 1 | Both arrays unchanged |
| Deny second again | 64 | 1, 2 | 1 | 1 | Both arrays unchanged |
| Allow both | 128 | 5, 6 | 2 | 2 | 1 maps to 9 and 65 maps to 42 |
| Destroy | 0 | None | 0 | 2 | Six allocations, six releases |

IDs come from the native test allocator. The two short-lived blocks consumed IDs 3 and 4. Lean distinguishes an owner by its field and local generation. The full equality of those fields in the rollback theorem preserves their identities and data without imposing an address on the allocator.

## What Lean checked

| Declaration | Guarantee |
|---|---|
| `Project.checked_table_put` | A valid call terminates. Success gives the exact finite-map update for all keys and values. The contract separates zero key, growth limit, first denial, second denial, in-place writes and successful migration. |
| `Project.checked_table_get` | A hit returns the associated value in the first output word and preserves the rest. A miss proves absence and leaves the arguments unchanged. |
| `Project.checked_table_destroy` | Both owners are empty, no mapping remains and cumulative issues equal releases. The cleared record is valid for reuse. |
| `Project.F_table_put.second_failure` | A failed second allocation yields both original owner fields and capacity exactly, with one extra issue and release. |
| `Project.Retry.collision` | A real put from empty reaches the populated state that forces growth for key 65. |
| `Project.Retry.failures` and `recover` | For any finite list of denials, the only accumulated change is one cancellation for each second denial. A subsequent permitted put, get and destroy execute in sequence with the stated results. |
| `Project.accounted` and `Project.lifetime` | At valid boundaries, successful allocations equal releases plus live owners. Every finite list of admissible requests from empty has a terminating modeled execution satisfying each postcondition. Appending destroy leaves no live owner or outstanding temporary. |

The table assigns key `k` to bucket `k % 64`. Successive candidates are 64 words apart. Key zero marks vacancy. All 64-bit values, including zero, are valid. Each occupied slot is in its proper bucket. Earlier positions in that bucket contain different nonzero keys. The proof uses this invariant to establish uniqueness, justify a miss at the first vacancy and share a terminating, overflow-safe probe loop between put and get. The update theorem describes an abstract map independently of its physical layout.

The first allocation creates 64 slots per array. Later growth doubles capacity and copies the old prefixes into zero-initialized storage, so old positions are stable. Growth is rejected when the old capacity exceeds 1,152,921,504,606,846,975 words. That bound ensures the doubled word count fits in bytes for a 64-bit size_t. Even within that bound the allocator may fail. The theorem allows both outcomes. No experiment attempts a near-address-space-sized allocation.

## Implementation and evidence

The verifier now supports several independently owned arrays in one record. Every fresh pointer has a statically determined destination field. Each allocation site has its own Boolean outcome. An owner can hold a live block and one uncommitted replacement. Discarding that temporary restores the owner's previous generation. A separate mathematical counter records the allocation and release, leaving prior borrows intact. Fresh pointers cannot be used after transfer or discard. All this bookkeeping exists only in the model and diagnostic tools.

The source table has 67 nonblank C lines, 59 specification lines and 423 proof lines. A separate 98-line Lean client proves the retry sequence and the collision witness, including its audit commands. A second, smaller replacement example exercises independent ownership even when only one old buffer is present. The verifier and production runtime matched the frozen snapshot after both projects were checked.

| Evidence | Result |
|---|---|
| Five verification bundles | Nine functions, nine input witnesses, three lifetime theorems and two accounting theorems. The CLI audited all 23 declarations. Five more audits cover the retry client, rollback and uniqueness. Only propext, Quot.sound and Classical.choice were needed. |
| Independent executions | 2,256 table calls and 656 pair calls agreed in the typed interpreter, generated Lean execution, Clang -O0 and the exact -O3 objects. Includes 287 second denials. |
| Stateful native trace | 34,823 calls across four tables. Each of 1,724 growths was preceded by a first denial and then a second denial. All 5,172 successful allocations were released. The test also checked 213,060 sentinel writes in unused value slots. |
| Sanitizers and production | An ASan and UBSan build matched the tracked trace. LeakSanitizer was disabled. Native leak counts came from the test allocator. The production objects matched all 31,375 ordinary calls. |
| Negative tests | 20 CLI mutations rejected and three positive controls accepted. Six separately generated defective implementations have Lean proofs of the negation of their put claim. |
| Regression checks | 46 unit tests. All six M7 and ten M6 examples retained their exact typed IR, generated Lean and optimized objects on re-verification. |

The six formal counterexamples omit the rollback free, free the temporary twice, omit the second null check, overwrite an owner without releasing it, corrupt an old value during rollback, or omit the value copy on successful migration. In the last two cases a populated table holds 64 ↦ 7 before inserting 128 ↦ 9. The wrong program changes the old value to zero. Lean checks the negation directly against the locked contract and generated body, without relying on any failure of the old proof script.

## Measured performance

Median nanoseconds per call, with the two production objects linked directly. Build cost divides an entire build from empty by the number of inserts, including allocation, copying and growth. Final teardown and result validation are outside the timer.

| Keys | Occupied buckets | Final array bytes | Hit | Miss | Update | Build per insert |
|---:|---:|---:|---:|---:|---:|---:|
| 64 | 64 | 1,024 | 2.12 | 2.08 | 2.92 | 5.81 |
| 64 | 8 | 8,192 | 4.31 | 4.42 | 5.15 | 33.14 |
| 64 | 1 | 65,536 | 23.00 | 29.51 | 26.59 | 252.29 |
| 1,024 | 64 | 16,384 | 5.87 | 7.76 | 7.52 | 9.92 |

Each case used 24 measured blocks in randomized order on one pinned logical CPU of a shared AMD EPYC 9V74. Misses deliberately search occupied buckets. The measurements include caller loops, use repeated warmed traces and do not subtract overhead. Some half-run medians differed by about 12%. Collision depth, locality and allocation footprint change together. Treat the numbers as workload measurements. The archive includes the raw rows, percentile ranges, executable benchmark and a replay of the statistics.

## Limits and next decision

The theorem covers the generated model of this restricted C program. It assumes correct extraction, translation, compiler, ABI, allocator primitives, linkage and caller discipline. Callers must use initialized, exclusive, disjoint storage and explicitly destroy the table. The verifier imposes one static replacement per owner per operation and excludes allocation inside loops. It does not verify arbitrary external aliases, concurrent access, arbitrary C or native machine instructions.

**The fixed 64 buckets are the main scalability limit.** I chose them to isolate two-buffer migration and rollback with stable indices. A full bucket forces both arrays to grow even if every other bucket is empty. With 64 keys in one bucket, each array holds 4,096 slots. Search time grows linearly with the number of keys in the bucket. There is no deletion.

**Recommended M9 experiment.** Keep the same abstract map update, denial guarantees and retry tests. Implement a contiguous, open-addressed table with bounded probing and a growing bucket count. Prove rehashing preserves all old mappings and check growth failure before releasing either original array. Compare throughput, worst probe count, retained bytes and peak bytes on uniform, low-bit-skewed and colliding keys. This tests whether the verifier can support the layout the workload needs.
