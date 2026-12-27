# M17 · When should the next table be built?

[Explore the results offline](Performance.html) · [C harness](race.c) · [Build and replay](run.py) · [Run A](run1.json) · [Run B](run2.json)

**Delaying the next resize saved substantial memory when growth paused.** In the 16-shard test with seven readers, M17 held 8.41 MB after collection at 196,608 keys. M16 held 25.18 MB. Across two runs, the paired insert rate improved by 6% and 20% over M16. The tradeoffs were a 13–14% drop in read throughput and a higher p99 insert time in every paired trial.

The stopping point matters. On one shard we extended the run until every build published its next table. M17 and M16 then held almost identical amounts of storage. M17’s paired writer-only throughput was 6–7% lower. I would keep M17 optional for maps that may pause between growth steps and need short publication calls. M15 still had the fastest median insert rate in every workload here. Its long pauses during large resizes were the main cost.

## Separating layout and scheduling

Four builds process the same insertion and lookup streams. **Early** is a benchmark control, compiled from the M17 source with `-DCM_EARLY`. It keeps the earlier schedule and changes how storage is supplied. Comparing Early with M17 holds the storage layout fixed while changing the starting point and slice sizes together.

| Build | Successor allocation | Initialization budget | Transfer budget |
|---|---|---:|---:|
| M15 | Entire table at publication | Entire table | Entire old table |
| M16 | Entire table early in the growth cycle | 16 cells | 8 old slots |
| Early | Directory and segments on the M16 schedule | 16 cells | 8 old slots |
| M17 | Directory and segments later in the cycle | 64 cells | 32 old slots |

The two budgets apply to different phases. For a current capacity of `8q − 1` cells, publication occurs as the distinct key count reaches `4q`. Before inserting, M16 and Early start at `2q` and begin transfer at `3q`. M17 uses `r = ceil(q / 4)`, starts at `4q − 2r` and begins transfer at `4q − r`. This concentrates more work on each participating insertion. Costs such as probing, allocation, lock waits and scheduling delays remain variable.

## If the writer pauses and resumes

We paused one shard at 42 checkpoints per build. Each time we collected retired generations, checked a second sweep returned zero, looked up **every** key, recorded storage and resumed insertion into the same map. The table shows selected checkpoints, in requested bytes. No readers or collector thread ran during this separate experiment.

| Keys | M15 | M16 | Early | M17 | M17 private |
|---:|---:|---:|---:|---:|---:|
| 131,072 | 8,405,256 | 8,405,256 | 8,409,360 | 8,409,360 | 0 |
| 131,073 | 8,405,256 | 25,182,480 | 8,433,968 | 8,409,360 | 0 |
| 163,840 | 8,405,256 | 25,182,480 | 16,806,192 | 8,409,360 | 0 |
| 196,608 | 8,405,256 | 25,182,480 | 25,194,784 | 8,409,360 | 0 |
| 229,376 | 8,405,256 | 25,182,480 | 25,194,784 | 8,409,360 | 0 |
| 229,377 | 8,405,256 | 25,182,480 | 25,194,784 | 8,433,968 | 24,608 |
| 229,392 | 8,405,256 | 25,182,480 | 25,194,784 | 8,433,968 | 24,608 |
| 229,393 | 8,405,256 | 25,182,480 | 25,194,784 | 8,450,352 | 40,992 |
| 237,568 | 8,405,256 | 25,182,480 | 25,194,784 | 16,806,192 | 8,396,832 |
| 245,760 | 8,405,256 | 25,182,480 | 25,194,784 | 25,194,784 | 16,785,424 |
| 262,143 | 8,405,256 | 25,182,480 | 25,194,784 | 25,194,784 | 16,785,424 |
| 262,144 | 16,793,864 | 16,793,864 | 16,802,064 | 16,802,064 | 0 |
| 262,145 | 16,793,864 | 50,348,304 | 16,834,864 | 16,802,064 | 0 |

The control isolates two effects. At key 131,073, M16 requests another 16,777,224 bytes. Early requests an 8,224-byte directory and one 16,384-byte segment. By key 196,608, Early already has **all** successor segments. At that point M17’s savings come from delaying preparation. By key 245,760, M17 also holds the entire successor. Collection cannot discard that private work. After publication and a sweep, the segmented layout costs 8,200 extra bytes here for its larger header and directory.

## Throughput and storage with a growing map

Runs A / B use different balanced schedules on the same shared host. Rates below are medians across eight throughput trials in millions of operations per second. The ratio column takes the median of eight within-round M17/M16 ratios. Ratios of the displayed medians may differ.

| Shards | Final keys | Readers | M15 inserts | M16 inserts | Early inserts | M17 inserts | Paired M17/M16 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 16 | 196,608 | 7 | 6.99 / 12.19 | 5.25 / 6.94 | 4.87 / 6.80 | 5.44 / 8.44 | 106.1% / 119.9% |
| 16 | 196,608 | 0 | 17.59 / 20.63 | 10.62 / 13.36 | 8.81 / 11.02 | 12.13 / 14.49 | 118.0% / 113.9% |
| 1 | 196,608 | 7 | 7.04 / 10.74 | 5.56 / 8.07 | 5.17 / 7.27 | 5.92 / 8.52 | 103.0% / 112.3% |
| 1 | 196,608 | 0 | 16.84 / 20.31 | 11.92 / 15.72 | 9.63 / 10.77 | 12.81 / 15.51 | 118.6% / 97.9% |
| 1 | 262,144 | 7 | 6.49 / 8.13 | 4.72 / 5.95 | 4.41 / 5.86 | 4.44 / 6.95 | 96.9% / 108.2% |
| 1 | 262,144 | 0 | 13.12 / 14.50 | 10.00 / 10.85 | 7.78 / 8.14 | 9.49 / 9.83 | 94.3% / 92.8% |

In the 16-shard live case M17 beat M16 on insert rate in 5/8 and 7/8 rounds. Against Early it was 24% faster in both runs by paired median. Against M15 it retained 75.5% and 69.9% of the insert rate.

| Shards | Final keys | M15 reads | M16 reads | Early reads | M17 reads | Paired M17/M16 |
|---:|---:|---:|---:|---:|---:|---:|
| 16 | 196,608 | 525.81 / 560.92 | 575.66 / 568.55 | 492.73 / 526.93 | 491.39 / 500.20 | 86.8% / 86.5% |
| 1 | 196,608 | 582.20 / 602.78 | 571.79 / 606.63 | 539.25 / 535.77 | 516.04 / 542.99 | 90.1% / 89.1% |
| 1 | 262,144 | 505.95 / 583.42 | 528.52 / 555.53 | 462.75 / 484.30 | 470.75 / 484.41 | 88.3% / 84.3% |

M17 lost to M16 on read rate in all 16 paired 16-shard trials, despite the same 160 ns pooled read p99 in both runs. Both segmented builds add a directory lookup. Readers ran until the writer stopped, so the time spent at each table size also affects observed read rates. These measurements cannot isolate the cost of a single extra load.

| Requested bytes, 16 shards and 7 readers | M15 | M16 | Early | M17 |
|---|---:|---:|---:|---:|
| Prefill after collection | 444,672 | 1,231,224 | 789,840 | 625,440 |
| Median peak A | 9,455,944 | 25,446,804 | 25,131,680 | 12,608,128 |
| Median peak B | 8,931,608 | 25,446,792 | 25,131,680 | 12,608,128 |
| After final sweep | 8,407,296 | 25,184,640 | 25,131,680 | 8,411,520 |
| Of which private | 0 | 16,777,344 | 16,720,160 | 0 |
| After destruction | 0 | 0 | 0 | 0 |

The longer one-shard live case had median peaks of 29,376,792 bytes for M16 and 25,194,784 for both segmented builds in both runs. When the writer worked alone and collection was deferred, the longer trace peaked at 33,046,832 bytes for M16 and 33,063,008 for both segmented builds. The cost advantage depends on when a retired table can be freed.

## Insert latency and long pauses

Each 16-shard live latency pass measured 1,507,328 insertions per build, including 560 root publications. All figures below include the full insertion call. Percentiles pool operations within a run except where the metric explicitly refers to trials.

| Measure | M15 | M16 | Early | M17 |
|---|---:|---:|---:|---:|
| Publication median, ns | 31,287 / 33,350 | 331 / 321 | 421 / 370 | 661 / 671 |
| Publication p99, ns | 243,531 / 269,479 | 771 / 821 | 1,002 / 1,032 | 1,322 / 1,332 |
| All insertions median, ns | 81 / 90 | 171 / 180 | 160 / 170 | 90 / 100 |
| p99, ns | 311 / 360 | 401 / 410 | 421 / 451 | 721 / 751 |
| p99.9, µs | 0.601 / 0.631 | 7.000 / 0.630 | 0.771 / 0.791 | 1.022 / 0.992 |
| p99.99, µs | 96.994 / 110.534 | 24.597 / 22.683 | 24.076 / 24.507 | 23.926 / 21.653 |
| Median trial maximum, µs | 219.771 / 222.299 | 134.970 / 138.880 | 144.013 / 106.498 | 258.509 / 113.373 |
| Slowest insertion, ms | 4.692 / 5.438 | 2.758 / 0.466 | 0.247 / 0.710 | 5.213 / 0.430 |
| Insertions ≥10 µs | 832 / 857 | 1,076 / 437 | 638 / 625 | 613 / 459 |
| Insertions ≥50 µs | 287 / 329 | 39 / 41 | 23 / 58 | 48 / 18 |
| Insertions ≥100 µs | 145 / 196 | 13 / 18 | 6 / 11 | 22 / 6 |
| Insertions ≥1 ms | 16 / 38 | 1 / 0 | 0 / 0 | 9 / 0 |

M17’s p99 was higher than M16’s in all 48 paired seven-reader comparisons across the three traces. The p99.9 ranking varied. In the 16-shard case M17 had a lower trial p99.9 in 4/8 rounds in A and 0/8 in B. For p99.99 it won 5/8 and 7/8. These are descriptive observations on a shared host. The large run-to-run differences make a single pooled tail estimate a poor basis for a hard deadline.

| M17 phase, 16 shards and 7 readers | Count per run | Median ns | Maximum ns | ≥100 µs |
|---|---:|---:|---:|---:|
| Ordinary insertion | 1,260,152 | 80 / 90 | 5,213,390 / 430,016 | 8 / 4 |
| Reserve and initialize first segment | 512 | 671 / 721 | 20,630 / 16,174 | 0 / 0 |
| Attach another segment | 7,176 | 450 / 461 | 48,202 / 23,034 | 0 / 0 |
| Continue initialization | 115,464 | 220 / 221 | 4,211,536 / 85,817 | 3 / 0 |
| Copy and mirror | 123,464 | 490 / 541 | 5,204,767 / 143,954 | 11 / 2 |
| Finish copying and publish | 560 | 661 / 671 | 20,320 / 1,462 | 0 / 0 |

The longest M17 pause in each 16-shard live run occurred during an ordinary insertion. Earlier reservations during prefill explain why publications outnumber reservations. In the longer one-shard live test there were only 40 publications per run. M17’s maximum publication took 1.722 / 1.802 µs, compared with 13.057 / 33.743 ms for M15. Across all insertions the median trial maximum was 61.7 / 126.6 µs for M17 and 8.38 / 8.04 ms for M15. M17 had a lower maximum than M15 in all 32 paired single-shard live trials over the two stopping points.

## Reproduction

From the release root, use the pinned Linux x86-64 toolchain, Python 3.12, Clang 19, GCC, GNU binutils and pthreads. No third-party Python packages are required. Replay and smoke tests need at least two available logical CPUs. Full measurements need nine.

```sh
python3 -B bench17/run.py --check
python3 -B bench17/view.py --check
```

The first command rebuilds all objects, compares the three release objects to the archived evidence, checks the control hash, replays all checkpoints, executes 48 fresh smoke trials, validates both stored sweeps and recalculates their summaries. The second compares the offline page with a fresh rendering from the archives. To collect fresh timings separately, run the following commands.

```sh
python3 -B bench17/run.py --run 1 > /tmp/m17-a.json
python3 -B bench17/run.py --run 2 > /tmp/m17-b.json
```

**Pairing.** Both sweeps ran on the same shared AMD EPYC 9V74 host, with different fixed random seeds. The four alternatives are co-linked. Renaming exported symbols in the controls must preserve their machine-code sections byte for byte. Each configuration has a warm-up followed by eight measured rounds per timing mode. Two randomized balanced Latin squares put each alternative in each order position twice and balance the immediately preceding alternative within rounds. All observations are retained. Absolute rates differ substantially between the sweeps.

**Inputs.** Each trial begins after 8,192 distinct insertions and a complete sweep. The writer inserts 188,416 more keys or continues to 253,952 more in the extended trace. All builds use the same deterministic 64-bit permutation. Independent reader streams cycle through 65,536 operations, with about 5% known misses and hits drawn from the prefill. Each reader acquires a guard for 64 lookups, tests every result and checks unchanged fallback values on misses. The complete map is checked again after joining. These traces contain no overwrites, deletions or competing writers.

**Timing.** Threads are pinned to distinct logical CPUs for full runs. The writer posts progress every 1,024 insertions before the last block finishes. With readers, a coordinator sweeps in response, coalescing pending notifications. It never pauses the writer to drain guards. Without readers the coordinator waits until after joining to collect. Insert throughput uses writer duration. Read throughput counts all completed lookups over the interval from the first worker start to the last worker finish. Latencies use a separate pass with `CLOCK_MONOTONIC_RAW` around each call. The first and last lookup in each group pay for acquiring and releasing the guard. Results include clock, tracking, contention and host-scheduling effects. This is a closed-loop test without an external queue.

**Accounting.** Linker wrappers track every provider allocation and free by address under a mutex. The harness records the exact insertion index and byte count of every generation, directory and segment request. It checks this sequence against a C model based on pre-insertion occupancy. Python regenerates keys, shard schedules, phase frequencies and an allocation sequence checksum from post-insertion counts. The release objects have no internal phase instrumentation. Labels come from the schedule. Map metadata, published, retired and private allocations all count toward requested bytes. Allocator overhead, resident memory and harness storage are excluded. Tracking adds cost, particularly for the segmented builds. In the 16-shard workload M17 issued 1,025 allocations during the measured interval, compared with 71 for M16. The single-shard extended workload required 1,989 for each segmented build and five for M16.

**Coverage.** The two archives contain 768 measured trials, 80,740,352 inserts per pass type, 3,613,194,624 throughput reads and 817,327,424 individually timed reads. There were 10,112 timed publications and 310,080 timed insertions adding a later segment. All 384 online trials had an interval common to all workers. Of the 10,112 generations retired in those trials, 9,957 were freed by sweeps completed before the writer stopped and 155 after joining. M17 accounted for 2,485 and 43 respectively. Collection counts generations, while the allocator tracks each block separately. All trials ended with zero outstanding blocks.

**Archive format.** The `config` object identifies compiler inputs, field names, traces, oracle and memory checkpoints. Each checkpoint contains key count, requested bytes, live blocks and calculated private bytes, in that order. Each `raw` row contains a case, counters, reader receipts, collector events, a read histogram, six write histograms and timed events. Cases record pass, trial, shards, readers, build and stopping point. Trial −1 is warm-up. Each histogram holds a maximum and a Base64-encoded zlib stream of little-endian pairs of unsigned 64-bit bins and counts. Writes use exact nanoseconds. Reads use exact nanoseconds below 4,096 and then bins indexed by 4,096 plus the floor of log₂ of nanoseconds. Quantiles use nearest rank and report the upper edge of a coarse read bin. The suffix `q9990` denotes p99.9.
