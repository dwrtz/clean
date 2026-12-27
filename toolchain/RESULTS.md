# CLean M18 · Delayed contiguous allocation

**M18 recovered M15’s flat lookup path and improved insert p99 against M17 in all 36 paired growth trials. Keep M15 as the general default.** M15 and M16 both had lower insert p99 in all 36 comparisons with M18. Concurrent throughput varied too much to establish a general win. M18 makes a useful option when the application needs to spread out large resizes and often stops growing before the next reservation.

M18’s strongest result was a smaller delay on the call that publishes a new table. With 16 shards and seven readers, median publication took about half a microsecond. M15 needed 36–71 µs. Across all insertions, however, M18 recorded **560 calls of at least 100 µs**, versus 471 for M17 and 328 for M15. Shorter publication calls did not eliminate long waits elsewhere.

## What changed

The map stays in ordinary C17. A writer reserves one contiguous private successor, initializes it gradually, and then scans a bounded slice of the old table per new key. Readers see one published array. The writer mirrors any update to a slot already scanned, including an insertion into an empty slot. The final transfer, insertion of the triggering key and root publication occur together under the shard lock. Epoch guards protect readers still using a retired generation.

We tested three compile-time schedules. The first number is the initialization budget in new cells. The second is the transfer budget in old slots. Those phases are separate. All three schedules share one parameterized Lean proof. The default **64/16** retained a late reservation while cutting the peak number of source visits in half relative to M17.

## What the comparison shows

Two runs used the same deterministic keys and six builds on the same shared AMD EPYC 7763 host. Each live trial grew from 8,192 to 196,608 keys with one writer, seven readers and an online collector. The table gives A / B and uses 565,248 timed inserts per build per run. Memory is measured separately in requested bytes. Timed runs had no allocator tracking hooks.

| 16-shard build | Insert p99, ns | Median publishing insert, ns | Inserts ≥100 µs | MB after collection |
|---|---:|---:|---:|---:|
| M15 bulk copy | 421 / 471 | 70,512 / 35,907 | 164 / 164 | 8.407 |
| M16 contiguous, 16/8 | 682 / 692 | 381 / 391 | 181 / 259 | 25.185 |
| M17 segmented, 64/32 | 1,352 / 1,403 | 931 / 1,011 | 156 / 315 | 8.412 |
| M18 contiguous, 64/32 | 1,133 / 1,162 | 811 / 842 | 211 / 211 | 8.407 |
| M18 contiguous, 32/16 | 872 / 871 | 521 / 561 | 202 / 300 | 17.845 |
| **M18 contiguous, 64/16** | **852 / 902** | **501 / 571** | **229 / 331** | **8.407** |

**Layout.** Keeping the 64/32 schedule and switching from M17’s segmented storage to a contiguous array lowered pooled insert p99 by 16–17%. This changes both the addressing path and the pattern of allocation. On the pinned build, all three M18 variants have the same 157 machine-code bytes for cm_lookup as M15 and M16. The M17 function is 183 bytes. The test checks the symbol boundaries and excludes text relocations inside that function.

**Budget.** Moving from contiguous 64/32 to 64/16 brought another 22–25% reduction in pooled p99. It spread transfer over about twice as many insertions. The combined reduction from M17 was 37% in A and 36% in B. Across the full growth suite, 64/16 had lower p99 than both M17 and 64/32 in 36 of 36 paired trials. Against 32/16 it won 16 of 36.

**Long waits.** No M18 publishing insert reached 100 µs in the 16-shard live workload. Among the 229 / 331 default M18 inserts that did, ordinary writes accounted for 119 / 166, transfer for 86 / 141 and initialization for 24 / 24. The maximum delay also depends on contention and host scheduling. In the one-shard test through publication at 262,144 keys, the median of trial maxima fell from 73.8 / 40.2 ms for M15 to 24.8 / 10.4 ms for M18. M16 and M17 also shortened the largest resize stalls. No measured value constitutes a latency bound.

## How late can a resize start?

For current capacity c, the successor has 2c + 1 slots. With budgets I and S, initializing the new table requires at least ceil((2c + 1)/I) distinct insertions and copying requires at least ceil(c/S). Subtract both from the publication key count to obtain the last safe pre-insertion count for starting work. Lean proves this is the latest possible start under the separate-phase, fixed-budget rules. An overwrite never advances either phase.

For a shard moving from 2,047 to 4,095 slots, all profiles publish on key 1,024.

| Profile | First reservation | First transfer | Fresh keys spent initializing | Fresh keys spent transferring | Private table retained after this many insertion positions |
|---|---:|---:|---:|---:|---:|
| 64/16 | 833 | 897 | 64 | 128 | 191 |
| 64/32 | 897 | 961 | 64 | 64 | 127 |
| 32/16 | 769 | 897 | 128 | 128 | 255 |

The last column counts positions where growth could pause with a live private table. The final insert publishes it. Any pause could last indefinitely.

## The memory tradeoff

At 196,608 keys across 16 shards, individual counts ranged from 12,067 to 12,436. Nine shards had crossed the 32/16 reservation threshold at local key 12,289. They held 9,437,256 extra bytes. The 64/16 build began at 13,313 keys per shard. None had started a successor, so storage after collection matched M15 exactly at 8,407,296 bytes. During this growth interval 64/16 made 64 allocation requests versus M17’s 1,025.

The following separate one-shard checkpoints show the cost of giving up gradual allocation. Each row follows collection of retired generations.

| Distinct keys | M15, MB | M16, MB | M17, MB | M18 default, MB |
|---:|---:|---:|---:|---:|
| 196,608 | 8.405 | 25.182 | 8.409 | 8.405 |
| 212,992 | 8.405 | 25.182 | 8.409 | 8.405 |
| 212,993 | 8.405 | 25.182 | 8.409 | 25.182 |
| 237,568 | 8.405 | 25.182 | 16.806 | 25.182 |
| 245,760 | 8.405 | 25.182 | 25.195 | 25.182 |
| 262,144 | 16.794 | 16.794 | 16.802 | 16.794 |

The default requests a full 16,777,224-byte successor on key 212,993. A failed request leaves the map unchanged. If growth stops after a successful request, the successor survives collection. Where memory pressure can arise at that point, M17’s smaller requests remain useful. All figures exclude allocator metadata, page residency and harness storage.

## Throughput remains unresolved

Each run used three paired rounds for each configuration. The ratios below are medians of the within-round M18/M17 rate ratios. An independent fixed-capacity workload performed lookups across the full population with seven readers and no writer or collector.

| 16 shards, 196,608 keys | Run A | Run B |
|---|---:|---:|
| Concurrent insert rate | 94.7% | 124.8% |
| Concurrent read rate | 119.4% | 75.2% |
| Fixed-capacity read rate | 80.8% | 153.0% |

The direction reversed in every row. A supplementary single-thread experiment used thread CPU time with six paired rounds per run. M18 used about 6% less CPU time per lookup and 9–14% less CPU time per insert than M17 on the 16-shard stream. Insert CPU time was still 9–22% higher than M15. At the complete one-shard growth boundary the comparison with M17 reversed between runs. All performance comparisons here use controls measured together in M18. Earlier releases ran on a different host.

## Verification and reproduction

- Lean 4.24.0 checked the complete M18 proof with 265 declaration audits, including the latest start, work totals, failure rollback, exact allocation charge, public history projection and guarded reclamation. The audit allows propext, Classical.choice and Quot.sound.
- The typed C checker covered all three configurations. It rejected 128 independently compiled changes. Release checks rejected 54 source, proof and evidence changes. C and Lean agreed on 82,944 instrumented writes at nine shard widths. The interactive resize viewer follows 777 native checkpoints.
- All 36 native executables passed across ordinary builds, AddressSanitizer with UndefinedBehaviorSanitizer and separate ThreadSanitizer builds. Each profile exercised 27 allocation denials, nine failed mutex initializations, 514 teardown positions and 14 forced interleavings. LeakSanitizer was disabled. The allocation audit independently tracked addresses and byte counts, with zero outstanding tracked bytes after teardown.
- The model relies on faithful C translation, native memory and event correspondence, the compiler, ABI, allocator, pthreads, guard ownership and exclusive shutdown. Comparing machine-code bytes checks a specific build. It does not prove that the compiler preserves the modeled behavior.

The accompanying archive contains C and Lean sources, build receipts, the original timing data, two offline viewers and reproduction scripts. Run the following from the extracted directory with the toolchain in README.md.

```sh
sha256sum --quiet --check SHA256SUMS
python3 -B -u check.py --full
```

The benchmark archive contains 648 measured timing trials, 72 accounting trials, 264 memory checkpoints and 144 supplementary CPU-time trials. Each growth timing mode covered 45,416,448 inserts. The checks rebuild the providers, validate the stored observations and run fresh smoke trials. See bench18/README.md for the experiment design and raw data format.

## Recommended M19 experiment

**Add a verified capacity reservation API for callers that know their expected load.** Compare a correctly sized map, an underestimate that forces a resize, and an overestimate on identical uniform and skewed key streams. Report setup time, allocation failures, steady-state throughput, peak bytes and long calls separately. This puts a direct price on dynamic growth and tests whether the fastest practical path for predictable workloads is to skip it. Keep the existing provider for callers without a size estimate.
