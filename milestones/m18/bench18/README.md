# M18 · What did delayed contiguous storage change?

[Explore all six builds offline](Performance.html) · [Growth trial code](race.c) · [Analysis and replay](run.py) · [Run A](run1.json) · [Run B](run2.json) · [Single-thread measurements](cpu.json)

**The default M18 profile reduced insert p99 in every paired trial against M17.** It also kept the same requested storage as M15 after the 196,608-key sweep. M15 and M16 each beat M18 on insert p99 in every paired trial. The measurements do not support a general throughput improvement.

## Separating the layout change from the work budget

One writer starts with 8,192 keys, grows to 196,608 keys across 16 shards and runs alongside seven readers and an online collector. A / B are separate runs on the same shared host. Each row has 565,248 measured inserts per run. The last three rows share the M18 contiguous layout and differ only in compile-time constants. Budgets give maximum cells initialized or old slots scanned per new key in separate phases.

| Build | Budget | Median insert, ns | Insert p99, ns | Median transfer insert, ns | Median publishing insert, ns | MB after sweep |
|---|---|---:|---:|---:|---:|---:|
| M15 bulk | Entire table | 150 / 171 | 421 / 471 | — | 70,512 / 35,907 | 8.407 |
| M16 early | 16/8 | 220 / 230 | 682 / 692 | 341 / 360 | 381 / 391 | 25.185 |
| M17 segmented | 64/32 | 181 / 191 | 1,352 / 1,403 | 961 / 1,042 | 931 / 1,011 | 8.412 |
| M18 fast | 64/32 | 180 / 200 | 1,133 / 1,162 | 831 / 852 | 811 / 842 | 8.407 |
| M18 smooth | 32/16 | 200 / 210 | 872 / 871 | 531 / 531 | 521 / 561 | 17.845 |
| **M18 default** | **64/16** | **181 / 200** | **852 / 902** | **511 / 551** | **501 / 571** | **8.407** |

Switching from segmented to contiguous storage with unchanged 64/32 timing lowered pooled p99 by 16–17%. Halving the scan step to 16 and beginning earlier lowered it by another 22–25%. The new schedule spread the transfer phase across 30,827 inserts per trial instead of 15,433. The 32/16 alternative started earlier still and required additional private tables on nine shards. The default 64/16 schedule avoided that extra reservation at this stopping point.

| Growth case | M17 insert p99, ns | M18 insert p99, ns | M18 lower than M17 | M18 lower than 64/32 |
|---|---:|---:|---:|---:|
| 16 shards to 196,608, readers active | 1,352 / 1,403 | 852 / 902 | 6/6 | 6/6 |
| 16 shards to 196,608, writer alone | 942 / 1,002 | 671 / 711 | 6/6 | 6/6 |
| 1 shard to 196,608, readers active | 1,313 / 1,432 | 791 / 901 | 6/6 | 6/6 |
| 1 shard to 196,608, writer alone | 1,002 / 1,021 | 711 / 701 | 6/6 | 6/6 |
| 1 shard to 262,144, readers active | 1,573 / 1,593 | 942 / 942 | 6/6 | 6/6 |
| 1 shard to 262,144, writer alone | 1,112 / 1,202 | 712 / 752 | 6/6 | 6/6 |

The default profile won 16 of 36 p99 comparisons against 32/16. Against each of M15 and M16 it won zero of 36. Publication calls and global tails behaved differently. The following measurements return to the 16-shard live workload.

| Build | Insert p99.9, µs | Insert p99.99, µs | Inserts ≥100 µs | Of those, publications | Inserts ≥1 ms |
|---|---:|---:|---:|---:|---:|
| M15 | 0.902 / 1.373 | 406 / 1,036 | 164 / 164 | 65 / 54 | 33 / 58 |
| M16 | 1.774 / 20.20 | 1,460 / 943 | 181 / 259 | 1 / 0 | 74 / 52 |
| M17 | 2.414 / 26.77 | 1,967 / 1,640 | 156 / 315 | 0 / 1 | 88 / 90 |
| 64/32 | 2.445 / 3.016 | 1,279 / 731 | 211 / 211 | 0 / 0 | 71 / 42 |
| 32/16 | 2.154 / 20.58 | 3,127 / 2,047 | 202 / 300 | 0 / 0 | 102 / 102 |
| M18 | 2.645 / 23.48 | 2,119 / 2,035 | 229 / 331 | 0 / 0 | 101 / 128 |

No M18 publication crossed 100 µs in either run here, yet the default recorded more long writes than M17 or M15. Ordinary inserts accounted for 119 / 166 of M18’s ≥100 µs calls. The long end of this distribution includes scheduling and contention effects. Use the explorer to inspect the other traces before choosing a policy.

## Storage depends on the stopping point

A single shard with 524,287 current slots will next publish on key 262,144. Each number below counts requested bytes immediately after a sweep, including the map and any private successor. Those builds that allocate a contiguous successor acquire all 16,777,224 additional bytes at once.

| Keys | M15 | M16 | M17 | 64/32 | 32/16 | M18 |
|---:|---:|---:|---:|---:|---:|---:|
| 131,073 | 8,405,256 | 25,182,480 | 8,409,360 | 8,405,256 | 8,405,256 | 8,405,256 |
| 196,609 | 8,405,256 | 25,182,480 | 8,409,360 | 8,405,256 | 25,182,480 | 8,405,256 |
| 212,993 | 8,405,256 | 25,182,480 | 8,409,360 | 8,405,256 | 25,182,480 | 25,182,480 |
| 229,377 | 8,405,256 | 25,182,480 | 8,433,968 | 25,182,480 | 25,182,480 | 25,182,480 |
| 237,568 | 8,405,256 | 25,182,480 | 16,806,192 | 25,182,480 | 25,182,480 | 25,182,480 |
| 245,760 | 8,405,256 | 25,182,480 | 25,194,784 | 25,182,480 | 25,182,480 | 25,182,480 |
| 262,144 | 16,793,864 | 16,793,864 | 16,802,064 | 16,793,864 | 16,793,864 | 16,793,864 |

M18 gives up M17’s gradual allocation between keys 212,993 and 245,759. At 196,608 keys the 16-shard test averaged 12,288 keys per shard. Individual counts ranged from 12,067 to 12,436. The 32/16 policy began on local key 12,289. Nine shards crossed that threshold, adding 9,437,256 private bytes. The default began on local key 13,313, so no shard held a successor. After collection M18 and M15 requested exactly 8,407,296 bytes. M17 used 8,411,520 and M16 used 25,184,640. The default also made 64 allocation calls during this growth interval, compared with 1,025 for M17.

## Throughput and reader cost

The 16-shard live workload showed strong run-to-run variation. The fixed-capacity columns come from a separate test with seven readers, the same 196,608 keys, and no writer or collector.

| Build | Inserts, million/s | Concurrent reads, million/s | Fixed reads, million/s | Fixed read p99, ns |
|---|---:|---:|---:|---:|
| M15 | 1.16 / 2.46 | 75.39 / 107.11 | 77.30 / 26.19 | 361 / 451 |
| M16 | 0.75 / 0.80 | 173.40 / 124.28 | 100.45 / 33.97 | 371 / 441 |
| M17 | 1.97 / 1.39 | 96.85 / 167.36 | 49.50 / 24.68 | 340 / 461 |
| 64/32 | 2.38 / 1.84 | 144.75 / 137.66 | 82.32 / 60.29 | 340 / 461 |
| 32/16 | 1.43 / 1.17 | 124.95 / 121.05 | 58.92 / 39.98 | 361 / 450 |
| M18 | 1.49 / 1.73 | 110.42 / 122.58 | 62.11 / 35.68 | 350 / 470 |

M18’s paired insert rate relative to M17 was 94.7% / 124.8%. Its paired concurrent read rate was 119.4% / 75.2% and its fixed read rate was 80.8% / 153.0%. The direction reversed between runs for all three. The fixed-capacity measurements still include guard traffic and host scheduling. Comparisons with earlier releases should use the controls measured in these runs because the host changed.

**Supplementary single-thread diagnostic.** To reduce sensitivity to other threads waiting for CPU time, we separately measured current-thread CPU time on one pinned logical CPU. The diagnostic used six paired rounds in each of two runs and measured both growth without online collection and 1,048,576 lookups after a complete sweep. Each group of 64 reads held a guard. The code checked all values and every final mapping. The ratios below compare CPU time per operation, so lower is better. They are paired medians across six trials per run.

| Case | M18 write time / M17 | M18 read time / M17 | Lower write time | Lower read time |
|---|---:|---:|---:|---:|
| 16 shards, 196,608 keys | 86.0% / 91.2% | 94.4% / 94.4% | 7/12 | 9/12 |
| 1 shard, 262,144 keys | 85.7% / 114.4% | 87.2% / 154.7% | 7/12 | 6/12 |

On the 16-shard stream M18’s read cost was modestly lower than M17’s. Its paired insertion CPU time still exceeded M15 by 22.4% / 8.5%. At the complete one-shard cycle the direction of both comparisons with M17 reversed. CPU clocks cannot eliminate frequency changes, cache effects or contention on a shared machine. These measurements do not establish a general throughput win.

## How to reproduce the evidence

Run from the release directory on Linux x86-64 with the pinned toolchain. The two checks use the archived observations and fresh smoke tests.

```sh
python3 -B bench18/run.py --check
python3 -B bench18/view.py --check
```

The first check rebuilds all six objects, verifies their release hashes, ensures renaming did not alter any text section and checks that allocator wrappers appear only in the accounting executable. It measures 264 storage checkpoints and runs 108 timing and 36 accounting smoke trials. It then checks the two archive configurations against that build, validates every archived trial and regenerates their summaries. The second check reproduces the offline explorer byte for byte. Smoke tests can share two or more logical CPUs. A full measurement needs nine.

To repeat the experiment and preserve the original archives, write new results separately.

```sh
python3 -B bench18/run.py --run 1 > /tmp/delayed-A.json
python3 -B bench18/run.py --run 2 > /tmp/delayed-B.json
```

### Workload

Each growth trial prefills 8,192 distinct keys, sweeps all retired tables, then inserts another 188,416 or 253,952. One writer runs alone or with seven readers and an online collector. In the latter case the writer signals progress every 1,024 inserts, omitting the last block. A coordinator reacts to the latest signal and coalesces notifications if it falls behind. A final sweep follows join. Writer-only trials defer collection until join. The collector counts freed generations. A single generation in M17 can own many blocks.

Each reader repeatedly pins a guard, performs 64 lookups and releases its guard. Hits are sampled from the 8,192 prefilled keys. About 5% are known misses that must preserve a zero fallback. Read operations validate every result. After each trial the harness checks every inserted mapping and the checksum of the map. This exercise uses fresh keys and one writer. Stress tests in the release separately cover contention among writers, duplicate keys and failing allocations.

For fixed-capacity tests the entire final population is inserted and swept before starting seven readers. Each reader performs 1,048,576 lookups during the throughput pass and 262,144 in the separate latency pass. Hits sample the entire population. No collector or writer runs concurrently. The pins, groups of 64, deterministic 65,536-operation streams and miss checks are otherwise the same.

### Measurement and limits

Each trial runs on a shared AMD EPYC 7763 host. Workers pin to distinct logical CPUs and start at or after a common target. Different wall-clock durations leave different opportunities for host descheduling. The writer’s throughput uses its own duration. Read throughput counts all completed reads from the first worker start to the last finish. The raw data preserve every worker’s start, finish, operation count, stream fingerprint and miss count per period.

Runs A and B contain three paired rounds each for every workload and pass. Together they form a randomized balanced Latin square for each comparison. Each build occupies each order position once and immediately follows every other build once. A separate warm-up precedes each group in each run. Every measured trial is included. A provider’s rates are medians of three observations. Paired ratios take the median of within-round ratios and may differ from ratios of the displayed medians.

The timed binary has no allocation hooks or linker wrappers. We use CLOCK_MONOTONIC_RAW around each operation only in latency passes. A group’s first lookup pays for pinning and the final lookup pays for release. Histograms preserve exact nanosecond bins for inserts. Reads have exact bins below 4,096 ns and logarithmic bins above, reported at the upper edge. Reported percentiles pool the three trials in that run and use nearest rank. Within-round wins compare the corresponding individual trial percentiles. With one shard only 12 or 15 inserts per provider and run publish a table, so the publication p99 is the maximum.

The separate memory executable intercepts provider allocations and frees and checks each address and requested size. A runtime oracle predicts the complete ordered sequence of requests and compares it to observations. Python independently reconstructs phase counts, request sequence checksums, key placement, table sizes, reader fingerprints and retirement counts. Each memory pass has one trial per workload and provider. The separate single-shard storage curve inserts, sweeps, checks all keys and resumes at each of 44 checkpoints. Requested bytes include the map, current, private and retired storage. Allocator overhead, resident memory and harness storage are excluded.

### Archive format

Each JSON file stores build identity, tool versions, input parameters, reference results and the storage curve in `config` and `host`. The `meter` array records allocation runs. The `raw` array records unwrapped timing runs including warm-up, identified by trial −1. Each row contains case, counters, reader records, sweep records, read histogram, six write histograms and selected operation durations. Every case lists mode, trial, shard count, reader count, implementation and stopping point. Each histogram stores the maximum and a zlib-compressed Base64 stream of little-endian unsigned 64-bit bin and count pairs. Zero storage columns in unwrapped runs are intentional. Storage results come from the separate accounting measurements.

The supplemental diagnostic has its own checks and archived observations. Run `python3 -B bench18/cpu.py --check` to verify its build, reanalyze 144 measured trials and execute 12 fresh checks. To rerun the experiment, use `python3 -B bench18/cpu.py > /tmp/delayed-cpu.json`.
