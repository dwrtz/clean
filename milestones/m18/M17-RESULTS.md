# CLean M17 · Segmented allocation

**Keep M15 as the default for throughput. Choose M17 when long resizes are expensive and the map often stops growing between resizes.** M17 kept nearly the same storage as M15 at the original 196,608-key stopping point. In the 16-shard concurrent workload the two runs recorded 28 insertions taking at least 100 µs, down from 341 with M15. The price was 25–30% lower paired insert throughput than M15 and a higher p99 than either predecessor.

M17’s key result is about **when** to build the next table. A segmented version with M16’s early start still held nearly three times M15’s memory at that stopping point. Waiting longer delivered most of the saving. It also concentrated the same transfer work into fewer operations.

## The decision in numbers

One writer grew a map from 8,192 to 196,608 distinct keys. Seven readers continuously looked up keys while a collector swept retired tables. Each cell gives run A / run B where values differ. MB means one million requested bytes. M15 copies an entire table at publication. M16 builds a contiguous successor early. Early uses M16’s timing with segmented storage. M17 delays its segmented successor.

| 16 shards, seven readers | M15 | M16 | Early | M17 |
|---|---:|---:|---:|---:|
| Storage after collection, MB | 8.407 | 25.185 | 25.132 | 8.412 |
| Median peak, MB | 9.456 / 8.932 | 25.447 | 25.132 | 12.608 |
| Million inserts/s | 6.99 / 12.19 | 5.25 / 6.94 | 4.87 / 6.80 | 5.44 / 8.44 |
| Million reads/s | 525.81 / 560.92 | 575.66 / 568.55 | 492.73 / 526.93 | 491.39 / 500.20 |
| Median insert, ns | 81 / 90 | 171 / 180 | 160 / 170 | 90 / 100 |
| Insert p99, ns | 311 / 360 | 401 / 410 | 421 / 451 | 721 / 751 |
| Insert p99.9, µs | 0.601 / 0.631 | 7.000 / 0.630 | 0.771 / 0.791 | 1.022 / 0.992 |
| Insert p99.99, µs | 96.994 / 110.534 | 24.597 / 22.683 | 24.076 / 24.507 | 23.926 / 21.653 |
| Median insert that publishes, µs | 31.287 / 33.350 | 0.331 / 0.321 | 0.421 / 0.370 | 0.661 / 0.671 |
| Inserts ≥100 µs per 1,507,328 | 145 / 196 | 13 / 18 | 6 / 11 | 22 / 6 |
| Slowest insert, ms | 4.692 / 5.438 | 2.758 / 0.466 | 0.247 / 0.710 | 5.213 / 0.430 |

**Against M16**, M17 reduced storage after collection by 66.6% and median peak storage by about half. Its paired insert rate improved by 6.1% and 19.9%, winning 12 of 16 rounds. Paired read throughput dropped by 13.2% and 13.5%. M17 lost all 16 read-rate comparisons. The two segmented implementations both add a directory lookup. Growth rates also changed how long readers spent at each capacity, so this experiment cannot assign the read penalty to that lookup alone.

**Against M15**, M17 needed only 4,224 additional bytes after collection but still had a higher peak. It retained 75.5% and 69.9% of paired insert throughput. Large pauses became rarer, although a 5.21 ms ordinary insert in run A exceeded M15’s worst call in that run. A small publication cost does not imply a fixed latency limit.

The rate rows are medians of eight trials. Relative rates use the median of eight within-round ratios. They can differ from ratios of the displayed medians. Latency percentiles pool all measured inserts in each run, in a separate timing pass. The two runs used the same shared host. The variability between runs matters, particularly at p99.9 and beyond.

## Why a later start helps

A shard currently holding 524,287 slots publishes a new generation when its distinct key count reaches 262,144. M16 reserves all 1,048,575 new cells at key 131,073. M17 waits until key 229,377, requests an 8,224-byte directory plus one 16,384-byte segment and acquires another segment every 16 new keys during initialization. In this separate one-shard test we swept every retired table and checked every stored key at each of 42 stopping points.

| Distinct keys | M15, MB | M16, MB | Early, MB | M17, MB | M17 state |
|---:|---:|---:|---:|---:|---|
| 131,073 | 8.405 | 25.182 | 8.434 | 8.409 | No successor |
| 196,608 | 8.405 | 25.182 | 25.195 | 8.409 | No successor |
| 229,377 | 8.405 | 25.182 | 25.195 | 8.434 | First segment attached |
| 237,568 | 8.405 | 25.182 | 25.195 | 16.806 | Half initialized |
| 245,760 | 8.405 | 25.182 | 25.195 | 25.195 | Ready to copy |
| 262,143 | 8.405 | 25.182 | 25.195 | 25.195 | Final transfer pending |
| 262,144 | 16.794 | 16.794 | 16.802 | 16.802 | Published and collected |
| 262,145 | 16.794 | 50.348 | 16.835 | 16.802 | No successor |

Segmentation reduces the initial request and lets memory use rise gradually. Delaying allocation keeps the map small for a larger fraction of its growth cycle. Once every segment is attached, a stalled writer retains the entire private table. Collection cannot discard it.

## Does the gain survive a complete cycle?

We extended the one-shard run to 262,144 keys. All builds had then done the work of publishing the same capacity. M17 used 8,200 more bytes than M16 after collection. With seven readers its median peak was 25.19 MB versus 29.38 MB for M16. With the writer alone and no online collection the peaks were 33.06 MB and 33.05 MB.

| One shard through publication | Run A | Run B |
|---|---:|---:|
| M17/M16 paired insert rate, writer alone | 94.3% | 92.8% |
| M17/M16 paired insert rate, seven readers | 96.9% | 108.2% |
| M17/M16 paired read rate | 88.3% | 84.3% |
| M15 median trial maximum insert, seven readers | 8.38 ms | 8.04 ms |
| M17 median trial maximum insert, seven readers | 61.7 µs | 126.6 µs |

Across both one-shard stopping points M17 had a lower maximum insert time than M15 in all 32 paired live trials. Across all three traces its p99 was worse than M16 in all 48 paired live trials. Both findings are relevant to choosing a provider.

The writer performs up to 64 initialization stores of key/value pairs or scans up to 32 old slots per fresh key. M16’s budgets are 16 and eight. In the 16-shard live workload, the median M17 copying insertion took 490 / 541 ns versus 210 / 220 ns for M16. The 7,176 later segment attachments in each M17 run had a median of 450 / 461 ns and none reached 100 µs. An ordinary insertion produced the longest M17 delay in each run. The evidence supports reducing the per-insert copy budget in the next experiment.

## What was checked

- **Lean 4.24.0** checked a standalone proof with 275 declaration audits. The schedule, slot addressing, write refinement, allocation prefix, rollback, publication, logical map updates, guarded histories and release accounting are covered in the model. The physical storage result counts directory and segment requests. Only propext, Classical.choice and Quot.sound are permitted by the audit.
- The Clang checker accepts the default implementation profile and emits 13 definitions from the typed C structure. All 170 altered programs compiled and were rejected. Another 43 edits to sources, proofs, configuration and evidence failed release checks. Instrumented C and executable Lean agreed on 27,648 writes across all nine supported shard widths.
- Native tests covered 159 injected allocation refusals plus two additional failures in the instrumented build, 538 teardowns including 136 with incomplete work, and 19 forced pauses. A delayed reader survived publication, overwrite and collection. The allocator audit checked release identity and zero outstanding tracked bytes. The 12 executables included AddressSanitizer with UndefinedBehaviorSanitizer and separate ThreadSanitizer runs. The suite disables LeakSanitizer. A separate attempt to enable it ended in a LeakSanitizer runtime error with a ptrace warning. No leak-scan result is available. The zero-balance result comes from the allocation audit.
- The checker trusts the frontend and the correspondence between C executions and the model, including native storage, event order, compiler, ABI, allocator, locks, guard ownership and exclusive shutdown. This work does not establish end-to-end correctness of compiled machine code or a general absence of bugs in C programs.

## How to reproduce

The accompanying C-Lean-M17.zip contains the sources, objects, pinned evidence, proof and raw timing archives. Run the following from the extracted directory on the toolchain described in README.md.

```sh
sha256sum --check --quiet SHA256SUMS
python3 -B -u check17.py --full
```

The full suite rechecks both archived sweeps and runs 48 smoke trials. For independent timings use the commands in bench17/README.md. The archive contains 768 measured trials, 168 memory checkpoints and 80,740,352 inserts in each of the two timing modes. Full runs used nine logical CPUs on a shared AMD EPYC 9V74 host with balanced provider order. Readers pinned once per 64 lookups, with about 5% misses and hits drawn from the prefill. The writer inserted fresh keys. Separate correctness tests covered overwrites and concurrent writers.

Requested bytes exclude allocator overhead and resident-page effects. Allocation tracking used a mutex and added work, particularly for the segmented builds. Results apply to these traces. They provide no guarantee for another machine, key distribution or service-level deadline.

## Recommended M18 experiment

**Test a delayed contiguous successor with a smaller copy budget.** First keep M17’s 64/32 schedule and change only the layout. Then compare 64/16 and 32/16 schedules with appropriately earlier starts, using the same stopping points. Add a fixed-capacity read-only test and a timing pass without allocation tracing. This would show how much of M17’s read cost comes from the directory and whether an intermediate schedule can recover p99 while preserving most of the memory benefit. Keep M15 as the reference for throughput and very long pauses.
