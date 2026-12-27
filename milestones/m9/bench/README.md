# M9 and M8 on matched key sets

**At nearly equal memory use on 1,023 random keys, M9 improved successful lookup by 2.67× and took longer to build.** The 1,024th key triggers a complete M9 rehash. M8 stays at its existing capacity. The difference between those two rows shows why the location of the growth boundary matters.

For 64 keys spaced 64 apart, M9 eliminated the original single-bucket bottleneck. Spacing the keys 255 apart reverses the advantage. All those keys share one starting position in the final M9 array. With stride 16,320 both designs put all keys in one chain. M9 saves space and builds faster in that case, while lookups in the long chain cost more.

## Native timings

Each cell gives **M8 → M9**, in median nanoseconds per call over 30 blocks. Build divides all time spent inserting from empty by the number of inserts. It includes allocation, copying or rehashing, and freeing prior arrays. The other three operations run on a populated table.

| Keys and distribution | Hit | Miss | Update | Build per insert |
|---|---:|---:|---:|---:|
| 64 sequential | 1.82 → 2.09 | 1.82 → 2.01 | 2.91 → 2.97 | 3.41 → 18.77 |
| 64 stride 8 | 3.98 → 2.08 | 4.06 → 2.09 | 4.63 → 2.90 | 31.90 → 18.22 |
| 64 stride 64 | 16.49 → 2.09 | 29.78 → 2.06 | 18.89 → 2.95 | 236.83 → 11.90 |
| 64 random | 2.78 → 2.69 | 3.13 → 2.80 | 3.04 → 3.27 | 14.56 → 20.77 |
| 64 stride 255 | 1.94 → 32.51 | 1.89 → 60.41 | 2.91 → 34.47 | 3.41 → 44.11 |
| 64 stride 16,320 | 17.01 → 31.62 | 29.89 → 60.11 | 19.48 → 34.05 | 236.85 → 36.63 |
| 1,024 sequential | 5.45 → 2.06 | 7.63 → 2.08 | 6.61 → 2.99 | 6.73 → 18.80 |
| 1,024 stride 64 | 354.50 → 2.49 | 702.62 → 2.17 | 355.13 → 3.06 | 681.25 → 19.41 |
| 1,023 random | 7.43 → 2.78 | 11.59 → 3.76 | 8.08 → 3.49 | 12.81 → 15.13 |
| 1,024 random | 7.48 → 2.83 | 11.79 → 2.77 | 8.26 → 3.29 | 12.93 → 24.78 |

## Allocation and probe audit

The following values are per table, **M8 → M9**. A separate executable uses linker wrappers around the two allocator entry points. It sums requested sizes of live arrays and records the highest sum, including periods when old and new storage coexist. The record itself, allocator metadata, page residency and caller storage are excluded. The final column counts growth events, including initial allocation.

| Keys and distribution | Retained bytes | Peak bytes | Growths |
|---|---:|---:|---:|
| 64 sequential | 1,024 → 4,080 | 1,024 → 6,112 | 1 → 5 |
| 64 stride 8 | 8,192 → 4,080 | 12,288 → 6,112 | 4 → 5 |
| 64 stride 64 | 65,536 → 4,080 | 98,304 → 6,112 | 7 → 5 |
| 64 random | 4,096 → 4,080 | 6,144 → 6,112 | 3 → 5 |
| 64 stride 255 | 1,024 → 4,080 | 1,024 → 6,112 | 1 → 5 |
| 64 stride 16,320 | 65,536 → 4,080 | 98,304 → 6,112 | 7 → 5 |
| 1,024 sequential | 16,384 → 65,520 | 24,576 → 98,272 | 5 → 9 |
| 1,024 stride 64 | 1,048,576 → 65,520 | 1,572,864 → 98,272 | 11 → 9 |
| 1,023 random | 32,768 → 32,752 | 49,152 → 49,120 | 6 → 8 |
| 1,024 random | 32,768 → 65,520 | 49,152 → 98,272 | 6 → 9 |

The audit walks the final arrays and counts key slots visited, including any vacant slot used to conclude a miss. It verifies every key, value and absent query against the native API. The first two columns show the largest count among the requested keys for each operation. The last tests every possible starting position on this particular layout.

| Keys and distribution | Max hit | Max measured miss | Max miss over all homes |
|---|---:|---:|---:|
| 64 sequential | 1 → 1 | 1 → 1 | 1 → 65 |
| 64 stride 8 | 8 → 1 | 8 → 1 | 8 → 3 |
| 64 stride 64 | 64 → 1 | 64 → 1 | 64 → 17 |
| 64 random | 4 → 5 | 4 → 9 | 4 → 9 |
| 64 stride 255 | 1 → 64 | 1 → 65 | 1 → 65 |
| 64 stride 16,320 | 64 → 64 | 64 → 65 | 64 → 65 |
| 1,024 sequential | 16 → 1 | 16 → 1 | 16 → 1,025 |
| 1,024 stride 64 | 1,024 → 1 | 1,024 → 1 | 1,024 → 17 |
| 1,023 random | 28 → 13 | 29 → 14 | 29 → 24 |
| 1,024 random | 28 → 7 | 29 → 8 | 29 → 11 |

One fast trace can hide a long cluster. With keys 1 to 1,024, M9 answers the measured misses at the first slot because keys 1,025 to 2,048 land on vacant slots. Querying absent key 4,096 starts at slot 1 in an array of 4,095 slots and examines 1,025 slots before finding the first vacancy.

## Paired speed ratios

Each entry gives the median of 30 matched M8 time / M9 time ratios, followed by its descriptive 95% bootstrap interval. Values above one favor M9. Taking each ratio before computing the median can give a different number from dividing the two timing medians above. The seeded bootstrap resamples matched blocks 10,000 times within each workload.

| Keys and distribution | Hit | Miss | Update | Build per insert |
|---|---:|---:|---:|---:|
| 64 sequential | 0.87 [0.83, 0.91] | 0.90 [0.87, 0.96] | 0.98 [0.96, 1.00] | 0.18 [0.18, 0.19] |
| 64 stride 8 | 1.90 [1.85, 1.94] | 1.97 [1.91, 2.02] | 1.59 [1.57, 1.63] | 1.72 [1.65, 1.76] |
| 64 stride 64 | 7.82 [7.73, 7.95] | 14.45 [14.19, 14.74] | 6.21 [5.98, 6.68] | 20.00 [19.51, 20.56] |
| 64 random | 1.05 [1.02, 1.07] | 1.13 [1.10, 1.18] | 0.94 [0.93, 0.95] | 0.70 [0.69, 0.73] |
| 64 stride 255 | 0.06 [0.05, 0.06] | 0.03 [0.03, 0.03] | 0.09 [0.08, 0.09] | 0.08 [0.07, 0.08] |
| 64 stride 16,320 | 0.54 [0.50, 0.58] | 0.49 [0.48, 0.51] | 0.57 [0.55, 0.59] | 6.65 [6.45, 6.78] |
| 1,024 sequential | 2.68 [2.62, 2.72] | 3.69 [3.50, 3.77] | 2.25 [2.15, 2.32] | 0.34 [0.33, 0.36] |
| 1,024 stride 64 | 143.75 [140.12, 145.80] | 334.00 [321.93, 338.56] | 117.43 [115.21, 119.20] | 34.82 [34.21, 36.93] |
| 1,023 random | 2.67 [2.62, 2.78] | 3.23 [2.51, 3.80] | 2.26 [2.08, 2.43] | 0.87 [0.83, 0.88] |
| 1,024 random | 2.72 [2.50, 2.81] | 3.72 [3.34, 4.95] | 2.43 [2.26, 2.62] | 0.52 [0.50, 0.53] |

## Method and limitations

- Each run rebuilds the units with the pinned Clang flags and checks the bytes against the available evidence. M8 uses its saved C source, object and receipt alongside this file. The M9 unit lives in projects/table. Its object hash is recorded in results.json for comparison with the verified bundle. GCC links one worker per ABI, each with the same production allocator object and LTO disabled. Only the independent memory audits use allocation wrappers.
- For a stride of D the resident keys are 1 + D × j for j from zero through N − 1. Absent queries continue this sequence for another N keys. Sequential means D = 1. The random fixtures draw disjoint, nonzero 64-bit keys from a deterministic generator. The two large random traces use identical prefixes of keys, values and missing queries. Each row uses one key set across the experiment.
- Timed lookup and update blocks repeat a precomputed shuffled trace with equal frequency per key, 1,024 requests or 1,023 for the 1,023-key case. Both workers receive the same trace seed for each matched pair. Each timed build fills a batch of independent empty records with identical key order. Results, checksums, complete array comparisons and final cleanup are checked outside timing. Timed loops include return-value accumulation, lookup checksums and caller loop costs. No overhead is subtracted.
- The shared AMD EPYC 9V74 host used logical CPU 8. Affinity was checked at both ends of each block. Separate pilots chose repetitions per implementation targeting 8 ms of measured work per block. The shortest trial lasted just over 5 ms. After three warmup rounds, 30 rounds randomly permuted the workloads. M8 ran first in 15 paired blocks of each workload and M9 ran first in the other 15. The host used Debian Clang 19.1.7, GCC 14.2.0, glibc 2.41 and Python 3.12.16.
- The intervals describe variation in this run only. Shared-host contention, branch training, allocator reuse, capacity and locality affect results. The median absolute difference of first-half relative to second-half medians was about 2.5% across all 80 timing series. The largest was 44% for M8 misses on 1,024 random keys. Ratios for misses on these keys should be read with particular care. No timing represents a tail-latency bound or a guarantee across key sets.

## Replay

From the extracted M9 root on Linux, with the pinned Clang, GCC, Python and GNU linker available, run

```sh
python3 -B bench/run.py --check
python3 -B bench/run.py > /tmp/m9-local-timing.json
```

The first command runs the allocation and probe audits, checks all 80 combinations of implementation and workload, and recomputes the recorded schedule, medians and bootstrap intervals from raw rows when results.json is present. The bundled replay should report both `replayed` and `m9_receipt` as true. The second command takes fresh measurements. The results file contains the profile definitions, trace digest, sample order, seeds, calls, elapsed nanoseconds, CPU placement, build hashes and statistics. Recomputing statistics checks internal consistency. It cannot authenticate the original measurements.
