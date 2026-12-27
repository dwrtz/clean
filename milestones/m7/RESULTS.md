# CLean M7 | Ownership across a container's lifetime

**The acceptance test passed.** Two agents independently implemented a growing stack and a dynamic counter table after the verifier was frozen. The same verifier checked both, plus an alternative counter implementation with an explicit copy loop. The C implementations use a three-function allocator interface. Erasing their contract annotations produced byte-identical optimized objects.

The main advance over M6 is a generated theorem about a whole sequence of operations. The strongest negative result is also useful for agent workflows. Lean proved the contracts of nine deliberately defective programs **false** on concrete inputs. This distinguishes a real counterexample from an unsuccessful proof attempt.

## The lifetime guarantee

Start with a zero-initialized record. Choose any finite sequence of admitted calls and a success or denial choice for each allocation attempt. The generated Lean proof constructs a terminating execution of the modeled calls, with their postconditions and ownership invariants preserved at each boundary. Append an explicit destroy. The final state has no owned block, no outstanding temporary and equal cumulative counts of successful allocations and releases. The proof covers repeated destruction, empty objects and reuse after destruction.

**The caller still needs to invoke destroy.** The proof applies to the generated program under the allocator and caller contracts. It does not enforce cleanup by an arbitrary caller or certify the machine code independently of the C translation and compiler.

| Unit | Checked behavior | Nonblank lines of C / spec / proof |
|---|---|---:|
| Stack | Push appends a value, pop returns the last one. Growth starts at four words and doubles. An empty pop, an oversized growth request or allocation denial leaves state unchanged. | 49 / 40 / 126 |
| Counters | An increment changes exactly one count. Missing indices read as zero. Growth preserves prior values and zeroes the gap. Count overflow, unrepresentable sizes and allocation failure leave state unchanged. | 45 / 31 / 107 |
| Counters with a loop | The same contract, checked using induction over the old prefix copied into the new allocation. | 49 / 31 / 154 |

These counts include declarations and comments and exclude generated Lean. The agents still supplied substantial application-specific reasoning. The shared code emits the operation claims, input witnesses and history theorem.

## How the model accounts for memory

Each object owns at most one persistent block. A call can allocate one temporary replacement while the previous block is live. The successful path allocates zero-filled storage, copies the old prefix, releases the old owner, then installs the replacement. On denial, the code returns without altering the original object. No temporary can remain outstanding on return.

A live block has a generation number independent of its physical address. A local borrow retains the generation observed when it was bound. A read through a retired generation fails, even if new storage has the same address and contents. The independent Python interpreter uses an explicit map of live generations. Lean uses an allocation ledger specialized to a single owner and one temporary. Separate preservation lemmas account for intermediate states where two blocks can coexist.

The shared semantics checks word-count bounds before allocation, arithmetic range, access bounds, copy extents and pointer state. An empty copy may have a null source. This is the zero-length exception to the short copy-site label in obligations.json. The runtime skips memcpy in that case.

## Nine formal counterexamples

The counterexample generator changes the C, checks the same locked contract, re-extracts the program and discards the original application proof. It then proves the negation of the altered claim. No defective C is executed natively.

| Defect | Contradiction on a valid input |
|---|---|
| Skip the release during stack growth | The new allocation would overwrite a live owner. |
| Release the old owner twice | The second release targets a dangling pointer. |
| Save an alias, grow and read through the alias | The saved generation has been retired. |
| Copy one word too many | A full four-word stack cannot supply a fifth word. |
| Ignore allocation denial | The copy attempts to use a null destination. |
| Return immediately after successful allocation | The fresh temporary is unclaimed. |
| Clear a live counter pointer without freeing it | Clearing would discard a live block. |
| Return success from a no-op destructor | The one-word owner remains live. |
| Reset stack length on allocation denial | A failed push changes the length from four to zero. |

The separate CLI suite accepted three controls and rejected fifteen mutations covering C, proof, contract, runtime, verifier and receipt changes. Some defects overlap with the formal counterexamples.

## Performance with the same locked contract

Each growth measurement increments the first absent counter. It includes allocation, copying, updating the counter and releasing the old storage. Preparing the original object, validating every word and finally destroying it are outside the timer. The in-place experiment cycles through a 256-word table.

| Operation | Explicit C loop, ns | memcpy build, ns | Paired loop time / memcpy time, 95% interval |
|---|---:|---:|---:|
| In-place increment | 1.45 | 2.03 | 0.71× [0.70, 0.74] |
| Grow 8 to 9 | 13.95 | 13.27 | 1.06× [1.03, 1.11] |
| Grow 256 to 257 | 182.73 | 71.15 | 2.58× [2.42, 2.64] |
| Grow 4,096 to 4,097 | 2,830.26 | 1,186.49 | 2.41× [2.37, 2.45] |
| Grow 65,536 to 65,537 | 55,012.27 | 28,893.98 | 1.88× [1.86, 1.99] |

**Choose with the actual workload.** The memcpy build won every growth size. The loop build won the in-place workload, where neither path copies. Their generated instruction layouts and register saves differ. This experiment does not isolate the cause. The counter table allocates exactly the requested extent, so increasing indices one by one can cause quadratic total copying. A growth policy with spare capacity is a worthwhile separate experiment.

Measurements used the recorded Clang 19.1.7 objects and the same production allocator on a shared AMD EPYC 9V74 host. Runs were pinned to one logical CPU, with four warmups and 30 measured pairs in balanced order per case. Times are medians. Intervals resample matched ratios 10,000 times and apply to this experiment. The shortest measured block was about 2.14 ms. See bench/README.md and evidence/timing.json for details.

## Validation and scope

- Six translation units cover 13 function implementations, 13 witnesses and four lifetime theorems. The four heap units are the replacement probe, stack and both counter implementations. All 30 audited declarations used only the approved standard Lean axioms.
- Lean execution, the Python interpreter, unoptimized C and optimized C agreed on **11,780 isolated calls**. The Python interpreter caps successful buffer materialization at 1,048,576 words. A largest-size legal request was exercised only with forced failure.
- The stateful tracking runs covered **170,126 calls**, including **11,734 forced allocation failures**. All **11,726 successful allocations** were released. Separate ASan and UBSan builds reproduced the same traces. Production allocator runs matched the 158,392 ordinary calls. LeakSanitizer was disabled. Native leak evidence comes from explicit allocation tracking.
- A clean extraction passed the full replay, including 31 unit tests and the benchmark statistics. All ten earlier M6 examples retained identical typed IR, standalone Lean sources and optimized objects.
- The frozen verifier and production allocator matched the pre-application snapshot with authority digest `bab43bd2a792c58c13e7b10a63234873b8723714861f116644d215cfa4601269`. The receipts are unsigned and rely on independently trusted pins.

The current profile assumes single-threaded exclusive ownership, initialized and disjoint storage, LP64 C and trusted allocator primitives. The Clang frontend, IR translation, emitted model, compiler, linking environment and executable project Lean inputs remain trusted. The result does not extend to arbitrary C, external aliases, multiple persistent buffers per object, shared ownership or concurrency.

**Next target.** Verify an object with two independently owned buffers and two allocation attempts in one operation. Force failure at each allocation separately. In particular, prove that second-allocation failure releases the first temporary and preserves both old buffers. That is the next meaningful test of rollback and compositional ownership.
