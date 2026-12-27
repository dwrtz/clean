# M11 | Concurrent map throughput

**Sixteen independent locks helped when many threads accessed different keys.** With eight workers and a uniform mix of reads and updates, the map completed 42.33 million operations per second. With exactly the same sixteen tables and one global mutex, it completed 12.80 million. The median of the paired throughput ratios was 3.21×. When about 90% of calls targeted a single key, both behaved much alike.

**The comparison with one worker changes the conclusion.** A single worker with the sixteen-lock map completed 48.96 million uniform operations per second, ahead of every multithreaded version on this machine. Sharding recovered much of the throughput lost to contention when the application already had many callers. These results give little reason to split a sequential stream into parallel jobs just to call the map.

## Three implementations

All three link the same verified M9 table and allocator objects. The first and third use the same M11 object with different shard counts. The second is a benchmark control compiled separately with CM_GLOBAL_LOCK and distinct symbol names.

| Column | Tables | Mutexes used for calls | What changes |
|---|---:|---:|---|
| One table | 1 | 1 | All keys share one M9 table. |
| Global 16 | 16 | 1 | Keys go to their usual shard, but each call acquires mutex zero. |
| Sharded 16 | 16 | 16 | Each call acquires the mutex for its own shard. |

Comparing Sharded 16 with Global 16 holds the table layout and key routing fixed. Comparing Sharded 16 with One table also changes probing, locality and resizing. Every get acquires an exclusive mutex, including the read-only path.

## Results

Throughput is aggregate millions of operations per second. Each cell shows the median followed by the 10th–90th percentile range across 18 timed blocks. The last column divides Sharded 16 throughput by Global 16 throughput in each matched round before computing statistics. These ranges describe variation across runs. They are neither confidence intervals nor per-call latency percentiles.

### Uniform reads and updates

Each measured block started from a freshly populated map of 49,152 keys. The fixed pseudorandom trace contained 131,072 successful reads and 32,768 updates to 23,971 distinct existing keys. Per-shard traffic ranged from 9,976 to 10,485 calls.

| Workers | One table | Global 16 | Sharded 16 | Paired ratio |
|---:|---:|---:|---:|---:|
| 1 | 48.47 (43.72–53.39) | 47.94 (35.69–50.89) | 48.96 (39.60–52.43) | 1.01× (0.82–1.43) |
| 2 | 19.37 (12.71–22.90) | 20.93 (10.69–25.31) | 36.89 (32.10–38.99) | 1.74× (1.41–3.47) |
| 4 | 17.31 (13.49–20.11) | 16.07 (12.78–22.12) | 38.53 (23.78–41.67) | 2.01× (1.68–2.66) |
| 8 | 13.65 (10.38–14.93) | 12.80 (10.07–14.54) | 42.33 (33.08–43.97) | 3.21× (2.60–3.58) |

### One hot key

The same map size and operation mix were used. A second deterministic draw redirected most requests to the first key. That key received 147,598 calls out of 163,840, and its shard handled 90.68% of calls. The updates covered 3,079 distinct keys.

| Workers | One table | Global 16 | Sharded 16 | Paired ratio |
|---:|---:|---:|---:|---:|
| 1 | 82.89 (66.33–85.65) | 82.24 (74.80–88.72) | 82.85 (63.33–85.02) | 0.97× (0.83–1.09) |
| 2 | 28.89 (22.58–35.87) | 29.81 (17.81–32.93) | 27.16 (21.50–33.92) | 0.88× (0.70–1.72) |
| 4 | 25.99 (19.53–36.75) | 27.30 (23.76–38.00) | 27.26 (24.05–31.07) | 1.02× (0.76–1.15) |
| 8 | 20.20 (16.30–21.41) | 20.41 (15.25–21.64) | 20.05 (15.63–21.80) | 0.98× (0.84–1.12) |

### Insertions from empty

Every block inserted 49,152 distinct keys. Each worker received different keys, with multiple workers growing the same underlying tables. This test includes allocation, migration and release of old arrays. The highest Sharded 16 median occurred with four workers. Its paired rate relative to one Sharded 16 worker was 1.05× with a wide 0.83–2.98× range.

| Workers | One table | Global 16 | Sharded 16 | Paired ratio |
|---:|---:|---:|---:|---:|
| 1 | 13.02 (3.70–16.53) | 16.50 (5.85–19.25) | 16.01 (6.06–18.97) | 0.97× (0.79–1.31) |
| 2 | 9.46 (4.99–11.50) | 9.60 (7.19–11.52) | 16.32 (13.50–18.21) | 1.63× (1.40–2.53) |
| 4 | 9.89 (8.07–11.95) | 8.98 (7.85–10.19) | 17.63 (15.06–18.87) | 1.89× (1.63–2.26) |
| 8 | 7.95 (5.18–9.27) | 7.76 (5.08–8.44) | 17.10 (10.13–19.03) | 2.26× (1.38–2.49) |

For all tests the keys were a fixed invertible scrambling of the integers 1 through 49,152. The Python replay independently regenerates the keys, checks uniqueness and models storage from the exact counts per shard. The first allocation provides 15 slots. Whenever another missing key would exceed half capacity, M9 grows to twice the old capacity plus one and migrates every existing entry in that table.

| Layout | Entries per table | Final slots across tables | Growths including first allocations | Entries migrated |
|---|---:|---:|---:|---:|
| One table | 49,152 | 131,071 | 14 | 65,515 |
| Either 16-table case | 3,016–3,139 | 131,056 | 160 | 65,264 |

These counts follow from successful unique inserts and the M9 growth policy. They were computed without putting instrumentation in the production allocation path. Each slot requires two eight-byte words across the key and value arrays. The counts exclude map metadata, allocator overhead and temporarily retained old arrays.

## Controls and limitations

- **Execution.** The host was a shared AMD EPYC 9V74 Linux machine with nine logical CPUs available. Workers were pinned individually to CPUs 0 through W−1. The coordinator ran on CPU 8. Each width had its own process with persistent pthreads. Only one benchmark process was active at a time. The binary used Clang 19.1.7 at -O3, GCC 14.2.0 for linking and no LTO.
- **Fixed work.** Every implementation received the same precomputed requests. A team split one trace into equal contiguous ranges. Increasing worker count reduced work per worker. OS scheduling and mutex order determined the actual interleaving. No thread creation, map setup, prefilling, final checks or final destruction was timed.
- **Timing.** A start barrier released all workers. Each measured its own loop with CLOCK_MONOTONIC_RAW. The reported interval starts at the earliest loop start and ends at the latest loop finish. It includes request reads, indirect calls, output writes, synchronization inside the map, scheduling delays after the first start and any growth during the block. A second barrier kept the map alive for all workers. Reported ns per call divides wall time by the total number of operations across all workers.
- **Order.** Two warmup rounds preceded 18 measured rounds. The benchmark shuffled the workload and worker-count pairs each round. Within each group, the six permutations of the three implementations each occurred once per six rounds. Every implementation occupied each position six times over the measured rounds. The 648 measured blocks comprise 81,395,712 calls.
- **Checks.** Each key starts with a deterministic value. Each update writes its bitwise complement relative to that initial value. Repeated updates therefore store the same new value. Every successful read must observe the initial or updated value, and a thread that has seen or written the update may never observe the initial value again. After every block, all keys and values are checked against the expected final mapping. The Python replay independently checks the trace totals and final checksum. These checks detect incorrect timings and outputs but do not by themselves establish linearizability.
- **Scheduling noise.** One measured block had a worker finish before another worker began. This occurred for eight workers on Sharded 16 during growth in round 7, counting from zero. The reported statistics include the block. Excluding that entire matched round for this comparison would change the paired median from 2.26× to 2.28×. Shared CPU time, a single input seed and repeated warm-cache traces limit extrapolation.

## Replay

Run these commands from the archive root with the reference toolchain.

```sh
python3 -B bench11/run.py --check
python3 -B bench11/run.py > /tmp/m11-fresh.json
```

The first command rebuilds both control and production wrappers, checks M9 object hashes, verifies the production wrapper matches evidence/map/cmap.o when available and runs a smoke block for each configuration supported by the current CPU mask. It also reconstructs the trace oracle, balanced schedule and reported statistics from [results.json](results.json). The result field `receipt` indicates that the map object was present and matched. The field `identical_runner` reports whether the linked binary hash matched. Record rows use `config.row_fields`. The second command collects an independent set of timings.
