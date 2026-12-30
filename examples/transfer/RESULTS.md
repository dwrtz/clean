# Apple M4 transfer results

These are warm kernel calls on the same input in each pair. The clock excludes
the independent oracle, process startup and I/O. The starting C, generated
C, proof attempts, controls and raw paired samples are linked below.

All runs used macOS-26.5.2-arm64-arm-64bit, Apple clang version 21.0.0 (clang-2100.1.1.101),
Lean 4.24.0 and `-std=c17 -O3 -Wall -Wextra -Werror -fno-lto -Wno-unused-parameter -mcpu=native`.
The output count is a per-project compile-time constant. Each project
had a 240 second budget. [CPU readings](evidence/load.txt) cover preflight only.

## Confirmation

| Program | Selected C | Vote | Wins | Speedup | Screening gap | Proof time | Total |
|---|---|---|---:|---:|---:|---:|---:|
| [words](words/scalar.h) | [shared](evidence/words/shared/kernel.h) | PROMOTE | 36/36 | 7.594× | 0.00% | 20.44 s | 51.84 s |
| [luma](luma/scalar.h) | [shared](evidence/luma/shared/kernel.h) | PROMOTE | 36/36 | 7.982× | 0.00% | 18.54 s | 26.82 s |
| [lags](lags/scalar.h) | [synthesized](evidence/lags/synthesized/kernel.h) | PROMOTE | 36/36 | 8.806× | 0.00% | 13.91 s | 20.94 s |

The promotion rule uses the ratio of summed per-task batch medians. Every
proof attempt contributes to proof time, including rejections. The table
below divides each batch median by the number of calls in that batch.

| Program | Task | Bytes | Calls | Scalar ns/call | Selected ns/call | Speedup | Wins |
|---|---|---:|---:|---:|---:|---:|---:|
| words | snippet | 77 | 59,494 | 37.68 | 9.37 | 4.021× | 12/12 |
| words | page | 4,093 | 2,018 | 2,080.49 | 211.17 | 9.852× | 12/12 |
| words | document | 1,048,583 | 8 | 534,000.00 | 53,356.75 | 10.008× | 12/12 |
| luma | row | 720 | 10,700 | 253.99 | 30.92 | 8.216× | 12/12 |
| luma | preview | 230,400 | 37 | 79,471.30 | 10,216.20 | 7.779× | 12/12 |
| luma | hd | 2,073,600 | 5 | 720,241.70 | 90,254.10 | 7.980× | 12/12 |
| lags | packet | 173 | 35,395 | 62.89 | 6.78 | 9.278× | 12/12 |
| lags | chunk | 8,192 | 1,017 | 4,215.09 | 486.56 | 8.663× | 12/12 |
| lags | trace | 524,311 | 16 | 273,561.19 | 31,364.59 | 8.722× | 12/12 |

## Screening and proof costs

Screening used different inputs from confirmation. Each cost is the sum of
three batch medians over six rows per task. The control ratio divides the
cost of the independently written C control by the cost of that row.
The screening gap is the fastest verified cost divided by the fastest
test-passing cost, minus one. A zero gap describes only this pool.

### [words](evidence/words/run.json)

Started 2026-12-30T14:02:25Z. [Owner goal](words/Goal.lean) and [frozen binaries by digest](evidence/words/freeze.json).

| Source | Proof | Proof seconds | Screening ms | Control ratio |
|---|---|---:|---:|---:|
| [probe](evidence/words/probe/kernel.h) | [rejected at byte 9](evidence/words/probe/proof.log) | 2.6923 | — | — |
| [incumbent](evidence/words/incumbent/kernel.h) | [proved](evidence/words/incumbent/proof.log) | 3.3712 | 10.5263 | 0.571× |
| [synthesized](evidence/words/synthesized/kernel.h) | [proved](evidence/words/synthesized/proof.log) | 4.0277 | 1.3941 | 4.309× |
| [shared](evidence/words/shared/kernel.h) | [proved](evidence/words/shared/proof.log) | 3.9380 | 1.3928 | 4.313× |
| [independent](evidence/words/independent/kernel.h) | [proved](evidence/words/independent/proof.log) | 3.9809 | 1.4851 | 4.045× |
| [control0](evidence/words/control0/kernel.h) | [rejected](evidence/words/control0/proof.log) | 2.4276 | 6.0077 | 1.000× |

### [luma](evidence/luma/run.json)

Started 2026-12-30T14:03:22Z. [Owner goal](luma/Goal.lean) and [frozen binaries by digest](evidence/luma/freeze.json).

| Source | Proof | Proof seconds | Screening ms | Control ratio |
|---|---|---:|---:|---:|
| [probe](evidence/luma/probe/kernel.h) | [rejected at byte 236](evidence/luma/probe/proof.log) | 2.8364 | — | — |
| [incumbent](evidence/luma/incumbent/kernel.h) | [proved](evidence/luma/incumbent/proof.log) | 3.0630 | 8.9860 | 0.585× |
| [synthesized](evidence/luma/synthesized/kernel.h) | [proved](evidence/luma/synthesized/proof.log) | 3.4047 | 1.1484 | 4.579× |
| [shared](evidence/luma/shared/kernel.h) | [proved](evidence/luma/shared/proof.log) | 3.3315 | 1.1452 | 4.592× |
| [independent](evidence/luma/independent/kernel.h) | [proved](evidence/luma/independent/proof.log) | 3.6103 | 2.5032 | 2.101× |
| [control0](evidence/luma/control0/kernel.h) | [rejected](evidence/luma/control0/proof.log) | 2.2946 | 5.2588 | 1.000× |

### [lags](evidence/lags/run.json)

Started 2026-12-30T14:04:18Z. [Owner goal](lags/Goal.lean) and [frozen binaries by digest](evidence/lags/freeze.json).

| Source | Proof | Proof seconds | Screening ms | Control ratio |
|---|---|---:|---:|---:|
| [incumbent](evidence/lags/incumbent/kernel.h) | [proved](evidence/lags/incumbent/proof.log) | 3.3256 | 10.3799 | 0.982× |
| [synthesized](evidence/lags/synthesized/kernel.h) | [proved](evidence/lags/synthesized/proof.log) | 4.0087 | 1.2008 | 8.488× |
| [independent](evidence/lags/independent/kernel.h) | [proved](evidence/lags/independent/proof.log) | 4.1669 | 2.9931 | 3.405× |
| [control0](evidence/lags/control0/kernel.h) | [rejected](evidence/lags/control0/proof.log) | 2.4062 | 10.1922 | 1.000× |
