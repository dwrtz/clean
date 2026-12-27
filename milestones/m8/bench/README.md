# Table timing

With 64 keys, spreading the keys evenly across all buckets took a median **2.12 ns per successful lookup**. Putting all 64 in one bucket took **23.00 ns**. Collision depth also changes how much memory the table allocates. One full bucket triggers growth even if other buckets are empty.

## Recorded results

Times are median nanoseconds per API call across 24 measured blocks. Parentheses show the 10th and 90th percentiles of block averages. These ranges describe run-to-run variation within this experiment.

| Keys | Occupied buckets | Keys per bucket | Final backing | Hit | Miss | Update | Build per insert |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 64 | 64 | 1 | 1 KiB | 2.12 (1.95–2.76) | 2.08 (1.96–2.42) | 2.92 (2.80–3.42) | 5.81 (5.61–6.71) |
| 64 | 8 | 8 | 8 KiB | 4.31 (4.06–4.88) | 4.42 (4.23–6.70) | 5.15 (4.93–6.38) | 33.14 (31.98–39.33) |
| 64 | 1 | 64 | 64 KiB | 23.00 (21.68–26.98) | 29.51 (27.86–38.91) | 26.59 (21.95–35.55) | 252.29 (238.72–335.01) |
| 1,024 | 64 | 16 | 16 KiB | 5.87 (5.50–7.65) | 7.76 (7.22–11.80) | 7.52 (6.98–8.69) | 9.92 (9.11–12.00) |

Final backing counts both word arrays and excludes allocator metadata. In the first three rows, the number of growth events per complete build is 1, 4 and 7 respectively. The last row requires 5.

## Workloads and limits

- Each block selects a seeded rotation and odd stride across the 64 buckets. Keys fill the selected buckets evenly in round-robin order. Each probe advances by 64 words.
- Hits and updates repeat a precomputed shuffled trace of 1,024 requests. Each resident key appears equally often. Every miss requests an absent key in an occupied bucket, so it scans the entire chain. A miss in an empty bucket could be much cheaper.
- Builds start from empty records. Each timed batch inserts all keys into independent tables. The per-insert average includes the initial allocation, probing, subsequent allocations, prefix copies, releases and writes. Validation and final destruction occur outside the timer.
- The harness links the exact Clang objects in `evidence/table` with GCC 14.2 and LTO disabled. It consumes return counts and lookup checksums and checks all final slots against the expected layout. The raw monotonic clock covers the calls, caller loops and accumulation. No overhead is subtracted.
- The shared AMD EPYC 9V74 host used logical CPU 8 and glibc 2.41. The worker checked CPU placement at each block boundary. Pilots targeted 12 ms per block. Three warmups preceded 24 measured rounds with randomized case order. Some first-half and second-half medians differed by about 12%. Repeated traces can train branch predictors. Allocator reuse, footprint, cache locality and contention affect these results. They do not estimate individual request tail latency.

## Reproduce

From the extracted archive root on x86-64 Linux with Python 3 and GCC, run

```sh
python3 -B bench/run.py --check
python3 -B bench/run.py > /tmp/table-new.json
```

The first command verifies the receipt and source hashes, links a fresh runner, exercises all 16 workloads, and replays calibration, scheduling and statistics when `bench/results.json` exists. It reports whether the new runner matches the recorded binary. The second command takes fresh measurements. In the JSON, each case specifies the operation number (hit 0, miss 1, update 2, build 3), key count, occupied buckets and tables per batch. The raw rows include the seed, call count, elapsed nanoseconds and observed CPUs. Replay checks internal consistency and cannot authenticate measurements.
