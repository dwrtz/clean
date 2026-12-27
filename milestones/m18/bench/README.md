# CLean M12 | Throughput and whole-call latency

**Batching 64 requests beat direct M11 calls on uniform traffic in both experiments.** At eight workers the median paired throughput ratio was 2.29× in each run. The first run favored two workers at 64.75 million requests per second. The replication favored eight workers at 93.12 million. A single worker using M11 achieved 40.66 and 51.78 million respectively. Four workers with 64 requests beat that single-worker control in 18 of 20 rounds, then 17 of 20. Host speed varied substantially.

There was a latency cost. With two workers on uniform traffic, the p99 completion time was **12.04 / 19.19 µs** for an entire 64-request call. Sixteen requests took **2.92 / 8.74 µs** at p99 and achieved 39.33 / 50.57 million requests per second. The corresponding p99s for direct M11 calls were **0.35 / 0.84 µs**. The caller already had a complete request array, so these numbers exclude the time to collect a batch.

[See all throughput ratios and call latency distributions](COMPARISON.md) for all 60 configurations. Across this report each pair is **first run / replication**. The two runs used the same inputs, schedule seed, host, compiler and binary. They exercise two time periods on one machine. All recorded rounds are included.

## Throughput and tail latency for 64 requests

M11 invokes the original scalar get and put APIs. B1, B4, B16 and B64 submit 1, 4, 16 and 64 requests per cm_batch call, with grouping time included. Every map has 16 shards. Mreq/s gives median aggregate millions of requests per second over 20 rounds per run. Ratios compare B64 throughput with the indicated control within each round before taking the median. The values can differ from ratios of the throughput medians. B64 p99 gives elapsed microseconds for the complete call in a separate ten-round latency pass.

| Traffic | Workers | M11 Mreq/s | B64 Mreq/s | B64 vs same workers | B64 vs one M11 worker | B64 p99, µs |
|---|---:|---:|---:|---:|---:|---:|
| Uniform | 1 | 40.66 / 51.78 | 41.00 / 52.98 | 1.05 / 1.05 | 1.05 / 1.05 | 2.35 / 9.16 |
| Uniform | 2 | 29.00 / 38.48 | 64.75 / 74.26 | 2.20 / 1.99 | 1.28 / 1.47 | 12.04 / 19.19 |
| Uniform | 4 | 31.70 / 40.87 | 54.94 / 84.27 | 2.06 / 2.12 | 1.52 / 1.69 | 25.82 / 35.89 |
| Uniform | 8 | 21.27 / 40.06 | 53.01 / 93.12 | 2.29 / 2.29 | 1.32 / 1.80 | 39.56 / 60.83 |
| Hot key | 1 | 81.87 / 84.25 | 92.01 / 98.82 | 1.19 / 1.20 | 1.19 / 1.20 | 1.41 / 1.79 |
| Hot key | 2 | 20.49 / 21.22 | 43.21 / 64.65 | 2.44 / 2.71 | 0.76 / 0.81 | 25.41 / 23.82 |
| Hot key | 4 | 19.92 / 24.68 | 55.96 / 58.06 | 2.44 / 2.34 | 0.72 / 0.73 | 37.74 / 39.60 |
| Hot key | 8 | 13.87 / 19.23 | 56.35 / 62.24 | 4.17 / 3.25 | 0.73 / 0.75 | 54.02 / 62.11 |
| Growth | 1 | 15.05 / 16.36 | 15.90 / 18.25 | 1.10 / 1.08 | 1.10 / 1.08 | 70.77 / 170.32 |
| Growth | 2 | 8.38 / 13.18 | 15.10 / 19.55 | 1.56 / 1.50 | 0.98 / 1.10 | 208.74 / 338.10 |
| Growth | 4 | 8.53 / 14.23 | 13.96 / 22.71 | 1.66 / 1.61 | 1.05 / 1.34 | 361.45 / 397.47 |
| Growth | 8 | 8.53 / 16.06 | 13.46 / 23.89 | 1.58 / 1.64 | 1.03 / 1.45 | 461.15 / 685.80 |

**Uniform traffic.** Each block used 131,072 reads and 32,768 updates across a prefilled map of 49,152 keys. B4 saved few acquisitions and fell below the M11 median for every worker count in both runs. B64 saved three quarters of the acquisitions. At eight workers, B64 beat the single M11 worker in 16 and 17 rounds out of 20.

**Hot key.** The same read and update counts included 147,598 requests for one key. A larger batch let one caller handle many requests under one lock. B64 improved eight-worker throughput by 4.17× / 3.25× over eight M11 workers but beat one M11 worker in only 4 / 2 rounds out of 20. One B16 worker led this workload in both experiments with 99.90 / 108.31 million requests per second.

**Growth.** Each block inserted 49,152 unique keys into an empty map. B64 increased eight-worker throughput by 1.58× / 1.64× over eight M11 workers. It beat a single M11 worker in 11 / 17 rounds. Whole-call tails were long. Each of 64 inserts can trigger a migration or encounter another worker growing that shard.

## Interpreting latency

A scalar call returns one answer and a B64 call returns all 64 answers together. Each request waits for its whole call to finish. Percentiles include lock waiting, grouping, result writes, the API call and clock overhead. They exclude external queues, collection time and scheduling before the call begins. These closed-loop workloads cannot predict a service's open queueing tail.

Each run contains 25,600 complete B64 latency samples per worker configuration for each mixed workload and 7,680 for growth. Clock overhead was left in the observations. Small differences near the timer's resolution warrant caution.

## Lock acquisitions per fixed trace

One lock acquisition is required for each distinct shard touched in a batch. These counts are derived from the fixed key sequence and the grouping rule outside the timed region. The per-worker trace chunks all end on 64-request boundaries, so counts are independent of the number of workers.

| Workload | M11 / B1 | B4 | B16 | B64 | B64 reduction |
|---|---:|---:|---:|---:|---:|
| Uniform | 163,840 | 149,192 | 105,373 | 40,316 | 75.4% |
| Hot key | 163,840 | 56,072 | 24,815 | 15,236 | 90.7% |
| Growth | 49,152 | 44,766 | 31,726 | 12,102 | 75.4% |

## Measurement and validation

- **Workloads.** The key and update generators reproduce M11. The Python oracle recomputes entry counts, storage, final mappings, trace totals and checksums and compares them with bench11/results.json. All variants use the same preconstructed C request arrays, split into equal contiguous ranges among workers. Requests within each range retain their input sequence. The caller does no pregrouping. Each block starts from a new map. The two mixed workloads are prefilled. For growth all allocations and rehashes during insertion are timed.
- **Matched controls.** The executable links the M9 table and allocator objects used by M11. GNU objcopy renames four symbols in the original M11 wrapper so both versions can run in the same process. The build checks that its machine code in the .text section is unchanged. M12 uses the production batch object. Both wrappers compile with Clang 19.1.7, the standard x86-64 target and -O3, with LTO disabled. The direct M11 branch reads one request, invokes get or put, and writes the corresponding result. B1 uses the new API's fast path. Both count one lock per request.
- **Host.** The Linux AMD EPYC 9V74 host exposed nine logical CPUs. A separate process with persistent pthreads ran each worker count. Worker i was pinned to CPU i and the coordinator to CPU 8. One case ran at a time. CPU affinity does not reserve a CPU.
- **Timing.** Two warmup rounds preceded each pass. Every ten-round cycle used all cyclic rotations of a random ordering and their reversals, shuffled. All five variants occupied each position twice and ran in either relative order equally often within a cycle. The throughput pass used the earliest start and latest finish with CLOCK_MONOTONIC_RAW and had no per-call timer. Work includes synchronization inside the map. Thread setup, input generation, prefill, barriers, result validation and destruction were outside the interval. The latency pass timed every invocation and used nearest-rank percentiles over exact integer nanosecond counts. Instrumentation can alter contention, so its block rates are excluded from throughput summaries.
- **Output checks.** Every get had to return either its initial value or the update assigned to that key. Updates to a given key always wrote the same new value. Once a worker saw or wrote the new value, that worker could never see the old one. Single-worker reads also had to follow every update exactly. The checks covered every status and echoed put argument. The runner read the full map back and validated all values after each block. These tests guard the experiment. Separate concurrency proofs and history checks address behavior beyond this limited oracle.
- **Variation.** In the first run the two-worker uniform M11 median rose from 14.6 to 37.6 million requests per second comparing the first and last ten rounds. B64 moved from 38.0 to 72.2 million. The replication followed because absolute throughput was unstable. The five methods are paired closely at each worker count. Comparisons with one worker use the same round but occur at a different time in that round. Fixed inputs, one shared host and repeated warm-cache access limit extrapolation.
- **Worker overlap.** In one latency block during the first run and four throughput blocks in the second, a worker finished before another began. The four second-run blocks were B64 with eight workers on hot traffic twice, B64 with eight workers on uniform traffic once and B64 with four workers on growth once. These samples remain in the distributions.

## Evidence and replay

[results.json](results.json) and [replication.json](replication.json) each store 1,200 measured throughput blocks covering 150,732,800 requests, 600 measured latency blocks covering 35,092,480 API calls, and 240 warmup blocks. The field names in config.row_fields describe each row. The final field contains exact integer nanoseconds and frequency pairs for latency or an empty list for throughput. Histograms preserve the sampled percentiles and discard temporal sample order. Results include per-round p99 variation and worker start skew.

From the extracted archive root, run these commands with the reference tools installed.

```sh
python3 -B bench/run.py --check
python3 -B bench/repeat.py --check
python3 -B bench/repeat.py
python3 -B bench/run.py > /tmp/clean-m12-new-results.json
```

The first command checks source and object hashes, reconstructs the initial benchmark and runs one smoke block per locally supported configuration in each pass. The receipt flag means the archived M12 object was present and matched. The second command recomputes both archives, checks order balance and independently reconstructs the rates, paired ratios and latency percentiles. The third prints the throughput comparison. The fourth collects new measurements without disturbing the supplied results.
