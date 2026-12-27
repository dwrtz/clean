# C + Lean M5 · Moving from a vector to a ring buffer

**Result.** The same search and verification workflow handled a growing circular FIFO. The selected C implementation was **7.73× faster than a per-word modulo loop** on the synthetic workload. Against an already optimized masked loop, its measured advantage was **1.69× overall**. The masked loop won on tiny transfers. Both versions compile as ordinary C and have a checked equivalence proof.

**Recommendation.** Use `selected/` as the starting point for bulk transfers. Use `masked/` as the starting point for latency-sensitive small messages. Both directories are self-contained. The performance figures come from one shared machine. Production workload weights and an independent host would be needed for a deployment decision.

## The transfer experiment

The previous milestone optimized a vector whose live words form a contiguous prefix. A ring has a logical head and a live interval that may cross the end of its allocation. Growth can move storage while a caller is duplicating part of that same logical interval. The proof must explain which physical slots correspond to the original sequence before, during and after these operations.

| Part of the workflow | What carried over | What changed |
|---|---|---|
| Search, independent review, timing analysis | 662 of 716 nonblank lines matched their M4 counterparts, about 92% | New strategy variables, workloads, code-size limit, timing calibration and paths |
| Ownership and loop proofs | Both M4 files were reused byte-for-byte, 242 lines and 10 theorem declarations | The ring instantiates the allocation ledger, generation IDs, release lemmas and bounded copy loop |
| Ring-specific reasoning | Four additional Lean modules contain 594 lines and 39 theorem declarations | Physical addressing, split transfers, power-of-two growth, FIFO replies, failure handling and lifetime composition |
| Frontend and candidate generation | The Clang extraction and trusted challenge workflow remained | A new ring-specific recognizer checks complete typed ASTs against regenerated references. The emitter and accepted grammar were written for this API. |

The counts use `transfer.py` and `validation/transfer.json`. The nonblank-line comparison uses exact matching blocks within corresponding files, with no identifier normalization. The 39 declarations include adapted arguments as well as new lemmas and exclude the generated challenge. Whole-file reuse includes some vector-specific definitions unused by the ring. These measurements describe code reuse, not engineering hours or the fraction of arbitrary C that could be proved automatically.

**The main constraint on generalization is still the mapping from C to a checked model.** Search and evidence collection transferred with few changes. A new data layout required substantial reasoning about addresses and initialization. Moving the typed span, queue and allocation rules into a common intermediate representation would be the next useful engineering investment.

## What the selected implementation does

1. Capacities are zero or powers of two from 4 to 2⁶¹ words. For a live allocation, the optimizer replaces each index remainder with a bitwise AND against capacity minus one.
2. A transfer of at least four words uses one contiguous copy to the end of the allocation and, when needed, a second copy from slot zero. Shorter transfers use a masked loop. Growing a wrapped buffer puts its words in FIFO order starting at zero before releasing the old allocation.
3. `ring_append` duplicates a live slice into the same ring using a logical offset. It resolves the offset after any growth. The destination is outside the live source range, so earlier stores cannot corrupt later reads. External read and write buffers must be disjoint from ring storage.

The disassembly of the exact timed objects contains integer division in the original implementation and none in either masked version. Executable text was 1,812 bytes for the modulo loop, 1,777 bytes for the mask-only loop and 1,199 bytes for the selected hybrid. The hybrid calls external `memcpy`. Shared library code is excluded from these object sizes. Erasing the six contract comments left each tested object byte-identical.

## Independent confirmation

Each search considered eight alternatives from a space of 22 configurations. The three searches evaluated 24 proposals representing 17 distinct C sources. Each finalist was frozen before a new seed was drawn for confirmation. The frozen comparison was against the original modulo loop.

| Search | Split-copy threshold | Weighted speedup and 95% interval | Largest half or order shift | Policy decision |
|---|---:|---:|---:|---|
| 01 | 4 words | 7.725× [7.630, 7.820] | 7.32% | Local pass |
| 02 | 32 words | 7.965× [7.692, 8.240] | 14.44% | Retain incumbent |
| 03 | 512 words | 8.436× [8.065, 8.710] | 11.61% | Retain incumbent |

All three finalists used masking. The two larger estimates exceeded the predeclared 10% timing-drift limit, so only the first qualified. The first search's weighted time fell from 352.78 ns to 45.66 ns per synthetic job. This is the origin of the 7.73× result.

### A stronger baseline changes the interpretation

A separate matched experiment compared that same selected object directly with the masked per-word loop. Each row below comes from that secondary experiment. Absolute times differ between runs, so the ratio is computed within each pair of arms.

| Job | Synthetic weight | Masked loop | Selected hybrid | Masked time / hybrid time |
|---|---:|---:|---:|---:|
| Write and read eight wrapped words | 90% | 13.71 ns | 20.48 ns | 0.669× |
| Write and read 1,024 contiguous words | 2.5% | 832.52 ns | 111.38 ns | 7.475× |
| Write and read 1,024 wrapped words | 2.5% | 826.32 ns | 114.03 ns | 7.247× |
| Grow a wrapped 4,096-word ring | 0.5% | 4,313.03 ns | 2,993.01 ns | 1.441× |
| Duplicate 512 live words internally | 4.5% | 277.99 ns | 285.73 ns | 0.973× |
| **Weighted mean** | **100%** | **87.88 ns** | **51.89 ns** | **1.694×** |

The weighted interval was 1.645× to 1.745×. The hybrid took about **49% longer** for the eight-word case. The self-append interval included parity. The 32-word and 512-word finalists achieved secondary weighted ratios of 1.810× and 1.841×. Both also lost the tiny case. None of the three would pass the same per-workload guard against the mask-only implementation. These diagnostic comparisons did not change the frozen decisions. Search 01's secondary trial also had 12.64% maximum drift. Its exact magnitude warrants caution.

The result illustrates why the workload matters. Eight-word jobs made up 90% of calls but a much smaller fraction of elapsed time. Expensive large copies had a disproportionate effect on the weighted mean. The measurements do not establish an optimal cutoff for arbitrary lengths or a universal speedup.

## What Lean and the native tests checked

- **Representation.** The slot for a logical position is its offset from the head, reduced modulo capacity. Lean proves equivalence to masking for powers of two, injectivity over one turn, wraparound after a read, split address bounds, and the order of the two spans. Index addition and byte-count bounds use 64-bit target arithmetic.
- **Growth.** A bounded doubling loop reaches a sufficient legal capacity. The old owner remains live throughout copying. A successful growth releases it once and installs the new allocation. A refused allocation returns false without consuming the original owner.
- **Contents and teardown.** For every valid finite history with matching allocator choices, the extracted programs yield the same replies and final state. Failed calls leave the original ring and return no words. Final destruction leaves no live allocation IDs and equal acquisition and release counts. A concrete wrapped two-word counterexample shows that omitting a release leaves two live IDs.
- **Proof repair.** Each search deliberately starts one proposal with an insufficient index invariant. The controller strengthens it using capacity and word-count bounds, rechecks the proof and verifies that the executable object is unchanged. The accepted theorem closures use only standard Lean axioms.
- **Differential testing.** The Lean interpreter and native Clang builds at `-O0` and `-O3` agreed on one deterministic 1,612-operation trace for each of the 22 configurations. All 44 native runs matched the replies, FIFO contents, head, length, capacity, and allocation and release counts after every command. The optimized object digests matched all 24 screened proposals.
- **Native stress tests.** Each checked proposal exercised 50,188 operations across four owners with 1,939 forced allocation failures, 524 internal appends requiring growth and 6,221 in-place appends. All 5,646 allocations were released. The libc harness reached 131,072 live words. ASan and UBSan passed. Native leak evidence comes from explicit allocator accounting because LeakSanitizer was unavailable on the worker. All 94 regression checks and the three full decision replays passed.

## Experimental conditions and limits

The shared Linux x86-64 worker reported an AMD EPYC 9V74. Timing processes ran sequential comparisons pinned to one logical CPU. The C units used Clang 19.1.7 with `-O3 -fno-lto -ffreestanding`, the same allocator and identical harness flags. Each screen used three measured blocks. Confirmation used five warmups and 30 matched measured blocks, balanced order and 10,000 whole-block bootstrap draws. Because the modulo loop can take tens of times longer, the harness calibrated both arms and used the larger repetition count for both. All primary timed batches exceeded 10 ms.

The policy requires a speedup lower endpoint above 1.02×, a joint upper bound on worst critical slowdown at most 1.05×, at most 4,096 bytes of executable text, acceptable drift and correlation, and at most 15 short measured batches. Intervals describe each comparison on this host. There is no correction for multiple searches. Individual searches took 83–87 seconds including proof and holdout evaluation. They required 11 search proof attempts each, with a separate clean review. The peak recorded child RSS was about 694 MiB. These figures exclude building the proof infrastructure.

The proof covers the restricted model under the caller, allocator and copy contracts. The typed AST recognizer, its reference generator, the correspondence of the model to the accepted C shapes, compiler, linker and runtime remain trusted. Writes use a logical-store abstraction backed by a physical-slot theorem. This is a single-owner sequential API. It provides no concurrency guarantee and does not allow arbitrary external pointers into live ring storage. The search is a bounded generator with one repair rule. It cannot invent a new representation and prove its semantics autonomously.
