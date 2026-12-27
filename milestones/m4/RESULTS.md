# C + Lean M4 · Can a search improve C while keeping the proof?

**One of three finalists passed the local performance policy.** On a synthetic workload of dynamic vector operations, the passing version took **461.05 ns per weighted job**, down from **548.04 ns**. That is **15.9% less elapsed time**, or **1.189× speedup**. The paired 95% bootstrap interval for the speedup was 1.173× to 1.205×.

The change was one line in `vec_push`. A full vector needs the expensive allocation path. Most pushes have room.

```diff
-    if (v->len == v->cap) {
+    if (__builtin_expect(v->len == v->cap, 0)) {
```

The hint preserves the comparison's value. An unexpected full vector still takes the growth path. The search retained the original copy loop, growth factor, allocation checks and ownership rules.

**Why it helped here.** The disassembly shows that Clang originally inlined the growth logic into `vec_push` and jumped over it for a normal push. With the hint, the normal push falls through to the store and returns. The infrequent growth branch calls `vec_reserve`. The function now starts with three register pushes instead of five. The symbol shrank from 330 to 97 bytes. The complete object’s executable text shrank from 1,153 to 929 bytes. These are observed compiler decisions for this build. The experiment does not isolate the effect of each instruction.

The recommended local candidate is in `selected/vec.c` inside the archive. Its exact submission is `evidence/03/v1/submission/vec.c`. The matching proof is `evidence/03/Finalist.lean`. The M3 baseline remains unchanged. No production deployment was made.

## Held-out results

Three searches started independently from the M3 vector. Each explored five configurations, then used screening scores to propose three neighbors of the current best candidate. Together they evaluated 24 proposals representing 18 distinct sources. The controller froze one finalist per search before generating new confirmation inputs. The same fixed tests and performance rules applied in all three searches.

| Search | Selected change | Weighted speedup and 95% interval | Worst slowdown upper bound | Decision |
|---|---|---:|---:|---|
| 01 | Prevent inlining of reserve | 1.146× [1.104, 1.189] | 1.283× | Retain baseline |
| 02 | Prevent inlining and switch to bulk copy at 64 words | 1.189× [1.158, 1.225] | 1.085× | Retain baseline |
| 03 | Mark growth unlikely | 1.189× [1.173, 1.205] | 1.040× | Local pass |

The first two finalists improved the estimated average. Their results left too much uncertainty about individual regressions. They also failed the stability check. Maximum half-to-half or order variation was 17.67% for search 01, 10.01% for search 02 and 5.50% for search 03. The limit was 10%. Search 03 was the only candidate to pass all gates. The intervals summarize each trial separately. They are not adjusted for multiple searches.

### Where the passing candidate saved time

A build starts empty, pushes the specified number of 32-bit words, checks a value and destroys the vector. Growth times a reserve operation from a full vector to twice its capacity, including allocation, copying and releasing the old storage. Growth setup and verification are outside the timer.

| Operation | Synthetic call weight | Baseline | Candidate | Speedup and 95% interval |
|---|---:|---:|---:|---:|
| Build 32 | 82.0% | 116.72 ns | 95.43 ns | 1.223× [1.183, 1.276] |
| Build 4,096 | 1.0% | 10.22 μs | 7.71 μs | 1.324× [1.295, 1.361] |
| Build 65,536 | 0.1% | 159.73 μs | 120.06 μs | 1.330× [1.311, 1.347] |
| Grow 4,096 | 16.6% | 362.58 ns | 353.34 ns | 1.026× [0.961, 1.107] |
| Grow 65,536 | 0.3% | 43.42 μs | 42.31 μs | 1.026× [0.992, 1.063] |

The three build cases account for most of the savings. Both growth-only intervals include parity. This agrees with the code change being in the push path. The synthetic weights were chosen to give both small and expensive operations meaningful contributions. No production trace was available. Changing the mix can change the result substantially.

## Correctness and search controls

**The public contract stayed fixed.** Lean established that the two extracted programs give identical replies and final states for every valid finite history with matching allocation outcomes. The model accounts for initialization, reserve, resize, push, pop and destruction. On failure it preserves the original owned resources and contents. Teardown leaves no live allocation IDs. A full push's peak requested payload is unchanged at 12 times the old positive capacity in bytes, or 16 bytes for the first allocation.

**Proof repair was exercised in every search.** The first proposal starts deliberately with the incomplete invariant `i ≤ k`. That alone cannot show that writing index i is safe. When Lean reports a missing bound, the controller retries with `i ≤ k ∧ k ≤ cap ∧ cap ≤ maxCap`. This is used in the loop safety proof. The public theorem and object bytes stay fixed while the proof binding changes. A separate variant that skips releasing the old allocation fails the required release-count obligation. It never reaches native execution.

**Each candidate ran through the same native checks.** The deterministic harness exercised 58,296 operations on four vectors, including 3,625 forced allocation failures. It recorded 7,283 allocations and 7,283 releases, with zero live blocks at teardown. A separate libc run reached 220,000 words. ASan and UBSan passed. LeakSanitizer was disabled on this host, so native leak checking used allocator instrumentation. Removing the annotation comments left the optimized object bytes unchanged.

**All 55 regression checks passed.** The suite includes attempts to submit contract, policy, weight and cache overrides, alter the copy extent, admit a proof, introduce an axiom, replace a finalist, substitute an executable, and alter paired records. The verifier also rejected the deliberately leaking control in each run. Rebuilding from a separate working copy reproduced all three final and all three earlier calibration decisions, including their proof, binary and timing bindings.

## Measurement and calibration

The benchmark ran serially on one pinned logical CPU of a shared AMD EPYC 9V74 worker. It used Clang 19.1.7 with `-O3 -fno-lto -ffreestanding`, a common GCC-linked timing harness and the same allocator. Screening used three matched blocks after one warmup. Confirmation used an independently seeded schedule, five warmup blocks and thirty measured blocks with balanced randomized order. Each confirmation block compared both versions on matching inputs across all five workloads. Every timed batch in the final three searches exceeded 10 ms.

The score divides the weighted mean baseline time by the weighted mean candidate time. The analyzer resamples whole matched blocks 10,000 times. The lower 95% speedup endpoint must exceed 1.02×. The 97.5th percentile of the largest per-workload slowdown in each resample must stay at or below 1.05×. Other limits include 1,536 bytes of vector text, at most 15 short timed batches, absolute lag-one correlation at most 0.60 and the 10% drift limit. Calibration and all gate settings are recorded.

**Earlier experiments are retained.** The initial pilot recorded 99 of 300 batches below 10 ms. Raising the calibration target from 14 to 24 ms alone left 60, 87 and 86 short batches in the next three searches. In the first of those, the incumbent's 4,096-word growth took about 2.7 μs during calibration and about 0.35 μs in repeated use. All four results were rejected. The final controller exercises the full workload twice on the incumbent before calibrating it. Three fresh searches used new seeds and new confirmation inputs. No acceptance threshold changed, and no earlier failure was reclassified.

## Scope and cost

The final searches took 35.7, 34.3 and 34.8 seconds on this worker. Each used 11 search proof attempts, including one repair and one deliberate rejection, then a fresh standalone review. The first checked and natively tested incumbent was available in 3.2 to 3.5 seconds. The largest recorded child-process peak RSS was about 660 MiB. This excludes the engineering work to build the model and search rules. The search itself uses no model calls. The archive includes raw timings, compiler output and replay instructions.

The prototype is a bounded, feedback-driven optimizer. It can choose among 40 predefined C configurations and repair a specific missing invariant. Open-ended generation of new algorithms and general proof synthesis remain future work. The Clang frontend, the mapping into Lean, native compilation, allocator and caller assumptions remain trusted. The Lean proofs cover the extracted operational model. Physical machine-code correctness and speed on other hosts remain unverified. The local result warrants a fresh measurement on the intended deployment CPU and workload before adoption.
