# CLean M6 | A frozen verifier for new C programs

**The transfer test passed.** Two agents independently implemented a fixed-capacity unordered bag and two stacks sharing a buffer. Neither changed the verifier. Both used ordinary C for execution and separate Lean files for their specifications and proofs. Erasing the contract comments yielded identical optimized object files for every translation unit tested.

**The most useful performance result was proof reuse.** Seven different C cutoffs for switching from linear to binary search produced seven distinct objects. The same locked specification and the same Lean proof script checked all seven. The compiler could specialize the small loop in one variant and leave it rolled in another. Optimizing that parameter required no change to the proof.

## What changed from M5

M5 could verify several variants of a growing FIFO. The frontend had to know that API and match its expected implementations. In M6 the frontend translates typed operations, including branches, indexed loads and stores, and loops. There is no list of recognized data structures or approved algorithms. The reusable part has a narrower memory model than M5. This experiment uses caller-owned storage and leaves heap lifetime reasoning for a subsequent integration.

The team developed the verifier with scalar, buffer and generic record probes. Before the application work, it froze the CLI, frontend, independent IR checker and interpreter, Lean emitter, semantics, package initializer, toolchain selector and flags. The authority SHA-256 was `46efbc6e6fda0ed20a90460326f2bd5454c64fc7ea2ef2479d8efc1bc8ad4f36`. The final files matched the saved snapshot byte for byte. Each successful receipt identifies this same authority. The snapshot comparison is a local experiment record with no third-party timestamp or signature.

| Project | What Lean checked | C lines | Spec lines | Proof lines |
|---|---|---:|---:|---:|
| Unordered bag | Insert, erase by index, clear and peek. Exact state and duplicate-aware counts | 39 | 61 | 100 |
| Two stacks | Push and pop from each end. Exact state, output and separation of the two live ranges | 44 | 74 | 97 |
| Prefix fill | Finite execution, exact prefix, unchanged tail and returned count | 12 | 12 | 45 |
| Scalar minimum | Unchanged inputs and selection of a minimum argument | 8 | 7 | Generated |
| Cursor advance | Remainder and explicit wrap implementations for every positive capacity and valid position | 7 / 9 | 7 each | 10 / 14 |
| Sorted lower bound | Linear and binary search with duplicates and empty prefixes | 10 / 16 | 11 each | 40 / 56 |
| Hybrid lower bound | Two algorithms in one function with an 8 or 64 key cutoff | 22 each | 11 each | 112 shared |

The line counts include nonblank lines, comments and declarations in the input files. They exclude the verifier and generated code. Both data structures need substantial project-specific proof work. For the bag, a counted-prefix lemma establishes that replacing a deleted slot with the last element removes exactly one copy of the original value, including when the values are equal. For the stacks, the size invariant implies every live left address is below every live right address. Failed operations leave the entire modeled state unchanged.

## How to read a proof

The C comment identifies the contract. The lock pins its Lean source, label, record layout, parameters and return type. The implementation and the proof can evolve without changing the lock. The CLI validates the extracted typed tree, emits an application of the shared Lean command semantics for each instruction, and generates a claim for each function.

For every admissible state satisfying the precondition, the claim requires a finite evaluation returning a value and a final state satisfying the postcondition. An evaluated out-of-bounds access, unsigned wrap, division by zero or exhausted loop budget cannot count as success. A separate witness must exhibit at least one valid input. A witness alone cannot establish that the contract captures the intended behavior.

In the binary search proof, all keys before the lower index are smaller than the query and all keys from the upper index to the end of the prefix are at least the query. The midpoint is in the remaining interval, which shrinks on either branch. When the interval closes, the partition uniquely identifies the first qualifying index, or the prefix length if no key qualifies. The linear proof handles the short circuit that prevents an access at the end. The hybrid proves both paths for every valid input. That is why changing only the dispatch threshold preserves the proof script.

The minimum example exercises bounded proof repair. Plain simplification left an unsolved goal. A second generated script split control flow and used arithmetic reasoning. It passed. The other examples supplied agent-written proofs. General proof synthesis and automatic discovery of loop invariants remain open.

## Performance

### A verified change to a hot operation

Both cursor functions implement `(pos + 1) % cap` where `pos < cap`. The second uses a comparison to wrap to zero. The x86-64 object shrank from 34 to 14 bytes of executable text. It uses a conditional move and has no division instructions. The original object has two possible division sites, selected according to operand size.

| Capacity | Remainder, ns | Explicit wrap, ns | Paired speedup and 95% interval |
|---:|---:|---:|---:|
| 3 | 3.24 | 1.76 | 1.85× [1.79, 1.90] |
| 4,096 | 3.29 | 1.56 | 2.12× [2.03, 2.16] |
| 4,294,967,311 | 3.25 | 1.54 | 2.10× [1.98, 2.17] |

Each timing covered 12 million dependent calls starting at the last valid position. Capacities were runtime arguments. There was no allocation proportional to the capacity.

### A cutoff that worked at one size and failed at others

The initial direct comparison favored linear search at 8 keys and binary search at 128 and 4,096 keys. An eight-key cutoff switched too early. A new query sequence showed that linear search was still faster at 16, 32 and 64 keys. We chose 64 for one more candidate, kept both implementations, then compared all four on a third query sequence. The table gives medians in nanoseconds per lookup in this last run. Bold marks the lowest observed median, including close results.

| Keys | Linear | Binary | Scan through 8 | Scan through 64 |
|---:|---:|---:|---:|---:|
| 4 | 5.79 | 5.42 | **4.91** | 5.83 |
| 8 | 8.39 | 10.16 | **7.19** | 8.38 |
| 12 | 10.02 | 12.37 | 12.70 | **9.91** |
| 16 | 11.43 | 14.27 | 14.47 | **11.39** |
| 32 | 15.18 | 18.91 | 19.35 | **14.99** |
| 48 | 18.47 | 21.58 | 21.75 | **17.48** |
| 64 | **20.97** | 24.06 | 23.37 | 21.08 |
| 96 | **25.28** | 26.17 | 26.37 | 26.26 |
| 128 | 32.60 | **29.06** | 30.02 | 29.85 |
| 256 | 52.66 | **33.92** | 34.59 | 34.07 |
| 4,096 | 638.55 | **53.59** | 54.56 | 55.80 |

The 64-key cutoff delivered a paired 1.14–1.30× speedup over the eight-key cutoff across the tested sizes from 12 to 64. At 32 the ratio was 1.295× [1.276, 1.324]. At eight it fell to 0.883× [0.844, 0.898]. Clang unrolled the short scan in the eight-key hybrid. Its executable text occupied 198 bytes compared with 87 for the 64-key hybrid. At 4,096, the 64-key hybrid achieved 11.70× [11.33, 12.09] versus linear search, with direct binary search slightly faster still.

**Choice for this workload.** Start with the 64-key version for mixed lengths, consider the eight-key version for mostly tiny arrays, and use direct binary search if arrays are consistently large. The measured crossover depends on key distribution, hardware, inlining and workload weights. This study used no production distribution and established no universally optimal threshold.

### Measurement details

All comparisons ran on one logical CPU of a shared AMD EPYC 9V74 host under Linux. Clang 19.1.7 compiled each candidate at -O3 without LTO. GCC linked the exact checked objects to the same harness for each comparison. The measurements include a function call and driver loop. The native path has no Lean runtime. The sorted arrays hold each even key twice. Each query stream has 32,768 deterministic pseudorandom targets from zero through the prefix length. The harness checks every target before timing and verifies a checksum afterward. This is a repeated warm-data workload.

Each comparison used four warmup blocks. The two- and three-way experiments used 30 balanced measured blocks per size. The final four-way comparison used all 24 execution orders once per size, with sizes shuffled within blocks. The shortest final batch was 12.8 ms. Ratios are medians of paired times, so they can differ from ratios of table medians. Intervals are percentile estimates from 10,000 resamples of matched blocks. They describe this run with no multiplicity correction. The measurements compare algorithms. The separate byte-identity check directly tests whether annotations changed the executable.

## Evidence and remaining trust

- Ten units contain 16 function implementations, counting variants separately. Each has a checked claim and a witness. The 32 audited declarations used only standard Lean axioms. There are 83 mapped sites for guarded operations, returns and loop termination. These locations are navigation aids.
- The Python IR interpreter, generated Lean execution, unoptimized C and exact optimized C agreed on **16,109 isolated calls** across the ten units. The tests compare return values and all caller-visible contents, including unused slots. Lean and Python also agree on internal state.
- A separate stateful harness exercised **216,807 calls per build** on the two structures. It checked 77,965 unsuccessful operations, duplicate values, full and empty states, output preservation, guard words and reference models. The checked objects and a separate ASan/UBSan build agreed. LeakSanitizer was disabled. The verified C profile has no dynamic allocation.
- Fourteen unit test methods cover accepted and rejected frontend forms, typed IR validation, arithmetic boundaries, alias rejection and fuel. Eight end-to-end controls passed and fourteen mutations were rejected, including wrong-end writes, an off-by-one fill, an upper-bound substitution, reversing a bounds guard, stale contracts, invalid witnesses, edited verifier code and altered receipts.
- All proofs apply to the generated model under its caller assumptions. Live, correctly typed, aligned, initialized, disjoint storage with truthful lengths must be supplied. Clang, the C-to-IR mapping, the Lean emitter, compiler and environment remain trusted. Project Lean inputs require review. These tests cannot establish compiler correctness, arbitrary C safety or a universal absence of leaks.

## Next engineering target

Port the allocation, ownership transfer and failure-path reasoning from M3–M5 into the common representation. The next acceptance test should freeze that extension, then verify two independently written growing containers through allocation success, forced allocation failure and destruction. Include a missing-release mutation and an invalidated-pointer mutation. Keep the native compiler path and require exact evidence replay for both.
