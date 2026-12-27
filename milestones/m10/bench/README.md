# M10 fork-join scaling

**Four workers gave the fastest M10 median on the largest input.** At 4,194,304 words they finished in 1.53 ms, compared with 2.44 ms for handwritten sequential C and 1.51 ms for the independent four-worker pthread baseline. Within matched rounds, M10 at four workers was 1.98× faster than M10 at one worker and 1.58× faster than the handwritten serial loop. The paired ratio against handwritten pthreads was 0.98×, with substantial variation.

**Worker startup dominated small inputs.** At 4,096 words, switching M10 from one worker to two increased the median from 2.62 to 41.36 µs. At 262,144 words, four workers were close to the direct serial median. More workers did not consistently help. These three sizes provide evidence for a sequential fast path but cannot locate a universal crossover.

## Recorded distributions

Each cell with parentheses gives a median and the 10th–90th percentile interval of 22 block measurements. Times are microseconds per complete API call. Speedups divide each reference time by its paired M10 time first, then summarize the ratios. A ratio above 1 favors M10. The intervals measure variation between blocks. Individual calls within a block may have wider latency tails.

Effective GB/s is 16 times the word count divided by median nanoseconds per call, counting one 8-byte input and one 8-byte output per word. This measures useful data movement. It does not estimate bus traffic, cache misses, write allocation or actual DRAM bandwidth.

### 4,194,304 words

The direct sequential baseline took 2,438.28 (2,349.87–2,610.85) µs.

| Workers | Handwritten pthread, µs | M10, µs | M10 effective GB/s | M10 speedup vs serial | M10 speedup vs handwritten pthread |
|---:|---:|---:|---:|---:|---:|
| 1 | 2,455.28 (2,349.73–2,899.02) | 2,947.43 (2,893.41–3,270.92) | 22.77 | 0.82 (0.76–0.85) | 0.83 (0.79–0.93) |
| 2 | 2,011.11 (1,592.27–2,145.61) | 2,312.07 (1,770.75–2,367.02) | 29.03 | 1.06 (1.00–1.40) | 0.89 (0.77–1.07) |
| 4 | 1,512.39 (1,256.28–2,075.72) | 1,532.52 (1,357.96–1,824.98) | 43.79 | 1.58 (1.35–1.79) | 0.98 (0.91–1.23) |
| 8 | 1,573.37 (1,427.33–2,128.52) | 1,692.88 (1,495.15–2,393.12) | 39.64 | 1.42 (1.03–1.69) | 0.96 (0.67–1.17) |
| 9 | 1,655.60 (1,505.20–2,102.55) | 1,705.07 (1,522.92–2,069.78) | 39.36 | 1.44 (1.14–1.71) | 0.97 (0.80–1.20) |

### 262,144 words

The direct sequential baseline took 137.38 (134.40–155.89) µs.

| Workers | Handwritten pthread, µs | M10, µs | M10 effective GB/s | M10 speedup vs serial | M10 speedup vs handwritten pthread |
|---:|---:|---:|---:|---:|---:|
| 1 | 136.38 (130.94–143.81) | 180.18 (174.19–192.23) | 23.28 | 0.77 (0.72–0.87) | 0.75 (0.70–0.80) |
| 2 | 139.11 (111.84–165.92) | 148.56 (129.22–213.32) | 28.23 | 0.94 (0.65–1.12) | 0.91 (0.69–1.04) |
| 4 | 159.11 (111.61–257.21) | 136.49 (130.38–193.03) | 30.73 | 1.02 (0.72–1.19) | 1.20 (0.83–1.51) |
| 8 | 283.23 (228.14–365.72) | 300.55 (232.05–398.31) | 13.96 | 0.50 (0.35–0.60) | 0.96 (0.56–1.39) |
| 9 | 340.04 (277.23–459.82) | 328.46 (251.53–447.32) | 12.77 | 0.43 (0.31–0.57) | 0.98 (0.76–1.48) |

### 4,096 words

The direct sequential baseline took 2.00 (1.95–2.12) µs.

| Workers | Handwritten pthread, µs | M10, µs | M10 effective GB/s | M10 speedup vs serial | M10 speedup vs handwritten pthread |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.05 (1.96–2.31) | 2.62 (2.55–2.91) | 24.97 | 0.76 (0.69–0.81) | 0.77 (0.74–0.87) |
| 2 | 41.31 (28.76–61.88) | 41.36 (29.21–58.55) | 1.58 | 0.05 (0.03–0.07) | 1.08 (0.76–1.31) |
| 4 | 90.43 (52.81–145.58) | 85.18 (64.93–123.86) | 0.77 | 0.02 (0.02–0.03) | 1.00 (0.61–1.68) |
| 8 | 276.14 (182.93–638.92) | 265.87 (190.99–395.52) | 0.25 | 0.01 (0.01–0.01) | 0.95 (0.67–1.79) |
| 9 | 356.40 (248.91–690.78) | 354.29 (223.09–500.86) | 0.18 | 0.01 (0.00–0.01) | 1.06 (0.70–1.86) |

## Experimental controls

- The same executable linked the M10 worker and generated launcher, an independent serial loop with disjoint `restrict` pointers, and an independent pthread implementation calling that serial loop on contiguous chunks. The two worker kernels use identical Clang 19.1.7 flags with the standard x86-64 target and `-O3`. Both launchers use the same threaded Clang flags. GCC 14.2 links with LTO disabled. The M10 worker and launcher have the same object hashes as the verification bundle. A benchmark-only wrapper counts successful pthread creations in both parallel implementations. Each timed block must launch exactly the requested number of threads or the benchmark fails.
- Both parallel paths use one caller plus W−1 new threads per call. One worker means the calling thread alone. The timer includes descriptor allocation and release, thread creation, all clipping, partial count reduction, joins, a launch counter, the caller loop and accumulation of returned counts. No timing overhead was subtracted. There was no persistent worker pool. Refused launches are covered by separate correctness tests.
- The shared AMD EPYC 9V74 host exposed nine logical CPUs. Before each block, the caller's affinity mask selected the first W allowed CPUs, inherited by new threads. Workers may move within that mask or share a CPU. The OS schedules them. CPU count indicates permitted width and does not establish exclusive access or actual simultaneous execution. CPU IDs at both clock reads were checked.
- The runner first touched the arrays on CPU 0. The three prefixes use 64 KiB, 4 MiB and 64 MiB of combined storage. A fixed xorshift sequence includes explicit zero, equality, just-above and maximum cases. The ceiling is 2⁶³−1. The full output was poisoned before each block. Afterward every output word was checked, with checksums and the total return count validated. Timing excludes initialization, these checks, affinity changes and I/O. The same pages are reused. Small blocks can remain hot in cache.
- Pilots calibrated a fixed number of repetitions for each case targeting 3 ms per block. Timing uses the raw monotonic clock. Two warmup rounds preceded 22 measured rounds. In each size group, cyclic orders and their reversals were shuffled with a fixed seed. Every implementation and width occupied every ordinal position twice, and each pair was measured in both orders equally often. Input size order varied by round. The 726 measured blocks included 12,848 successful thread creations.
- M10's one-worker case lagged the direct serial implementation on every fixture. The comparison includes distinct worker source code, compiler instruction choices and launcher overhead. It does not isolate which factor caused the gap. The correctness proof itself runs offline. The results are specific to this Linux machine, CPU availability, compiler, memory placement and data distribution.

## Reproduction

From the extracted M10 directory with the reference toolchains installed, run

```sh
python3 -B bench/run.py --check
python3 -B bench/run.py > /tmp/m10-new-results.json
```

The first command rebuilds the code, checks object hashes against the available receipt, runs a smoke block for each case supported by the current CPU mask, reproduces the saved schedule and recomputes all reported statistics. The distribution should report `receipt`, `replayed` and `identical_runner` as true with matching tools. The second takes new measurements. Record rows in results.json use the field names in `config.row_fields`, with implementations indexed by `config.implementations`. Timings are unsigned local measurements whose internal consistency can be checked by replay.
