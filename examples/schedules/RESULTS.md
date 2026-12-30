# Loop scheduling on Apple Silicon

macOS-26.5.2-arm64-arm-64bit, target apple-m4, Apple clang version 21.0.0 (clang-2100.1.1.101).
Python 3.12.9. Lean (version 4.24.0, arm64-apple-darwin23.6.0, commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b, Release).

Each [scan comparison](PLAN.md) starts from the exact previously selected
one-vector header. The separate matrix comparison starts from ijk.
Ratios exclude process startup and I/O. The holdout
streams were generated after each pair of artifacts was frozen.

A busy preflight disqualifies the comparison from promotion. In that
case even a favorable timing rule is diagnostic only. Follow the
decision link for the two votes and the preflight digest.

| Evidence | Challenger | Decision | Reason | Wins | Ratio | Gap | Proofs | Total |
|---|---|---|---|---:|---:|---:|---:|---:|
| [words](evidence/words/run.json) | [zip4](evidence/words/zip4/kernel.h) | [KEEP](evidence/words/decision.json) | workload regression | 20/36 | 1.002× | 0.00% | 82.98 s | 95.11 s |
| [luma](evidence/luma/run.json) | [pipe](evidence/luma/pipe/kernel.h) | [KEEP](evidence/luma/decision.json) | busy host, diagnostic only | 18/36 | 0.991× | 0.00% | 59.46 s | 72.04 s |
| [lags](evidence/lags/run.json) | [transpose](evidence/lags/transpose/kernel.h) | [KEEP](evidence/lags/decision.json) | busy host, diagnostic only | 27/36 | 1.022× | 0.00% | 90.33 s | 103.60 s |
| [product](evidence/product/run.json) | [ikj](evidence/product/ikj/kernel.h) | [KEEP](evidence/product/decision.json) | busy host, diagnostic only | 36/36 | 2.247× | 0.00% | 31.56 s | 43.48 s |

The ratio divides the sum of incumbent task medians by the challenger
sum. A ratio below 1 means the challenger took longer. Proof time
includes every attempt. Gap is the fastest verified screening cost
divided by the fastest test-passing cost minus one, within this pool.

## Confirmation

Each row divides median batch duration by the number of calls. The
decision rule uses the batch medians before rounding.

| Project | Task | Bytes | Calls | Incumbent ns/call | Challenger ns/call | Ratio | Wins |
|---|---|---:|---:|---:|---:|---:|---:|
| words | snippet | 77 | 59,494 | 14.50 | 14.51 | 1.000× | 8/12 |
| words | page | 4,093 | 2,018 | 329.86 | 330.14 | 0.999× | 4/12 |
| words | document | 1,048,583 | 8 | 82,875.00 | 82,164.00 | 1.009× | 8/12 |
| luma | row | 720 | 10,700 | 53.20 | 53.36 | 0.997× | 6/12 |
| luma | preview | 230,400 | 37 | 17,372.74 | 16,701.01 | 1.040× | 6/12 |
| luma | hd | 2,073,600 | 5 | 144,233.30 | 152,499.90 | 0.946× | 6/12 |
| lags | packet | 173 | 35,395 | 10.05 | 9.29 | 1.081× | 10/12 |
| lags | chunk | 8,192 | 1,017 | 687.07 | 675.82 | 1.017× | 9/12 |
| lags | trace | 524,311 | 16 | 47,557.28 | 47,493.47 | 1.001× | 8/12 |

### Matrix product

Each call computes an entire output matrix including initialization.

| Order | Task | Rows × cols × inner | Calls | ijk ns/call | Challenger ns/call | Ratio | Wins |
|---|---|---:|---:|---:|---:|---:|---:|
| ikj | skinny | 129 × 7 × 255 | 37 | 130,533.23 | 103,825.45 | 1.257× | 12/12 |
| ikj | square | 128 × 128 × 128 | 5 | 1,261,058.30 | 319,208.30 | 3.951× | 12/12 |
| ikj | wide | 39 × 319 × 113 | 6 | 771,281.17 | 262,875.00 | 2.934× | 12/12 |

## Screening

Totals sum three task medians over six samples per task. SHA-256
prefixes identify executables. Equal files use one timing entry
and keep independent proof logs for every source.

### words

2026-12-30T14:54:58Z · [Preflight](evidence/words/load.txt) · [Goal](../transfer/words/Goal.lean) · [Frozen pair](evidence/words/freeze.json) · [Selected C](evidence/words/incumbent/kernel.h)

| Source | Executable | Proof | Seconds | Screening ms |
|---|---|---|---:|---:|
| [incumbent](evidence/words/incumbent/kernel.h) | 5ba77ab9e9d1 | [proved](evidence/words/incumbent/proof.log) | 13.0888 | 1.8625 |
| [unroll2](evidence/words/unroll2/kernel.h) | b92d8deba25c | [proved](evidence/words/unroll2/proof.log) | 14.8431 | 1.8621 |
| [zip2](evidence/words/zip2/kernel.h) | f3fb736a994f | [proved](evidence/words/zip2/proof.log) | 10.4246 | 1.8655 |
| [pipe](evidence/words/pipe/kernel.h) | 0322386a04dc | [proved](evidence/words/pipe/proof.log) | 10.0425 | 1.8722 |
| [zip4](evidence/words/zip4/kernel.h) | 488e524436dd | [proved](evidence/words/zip4/proof.log) | 18.9171 | 1.8395 |
| [zipPipe](evidence/words/zipPipe/kernel.h) | df78a068218a | [proved](evidence/words/zipPipe/proof.log) | 15.6652 | 1.8852 |

### luma

2026-12-30T15:04:20Z · [Preflight](evidence/luma/load.txt) · [Goal](../transfer/luma/Goal.lean) · [Frozen pair](evidence/luma/freeze.json) · [Selected C](evidence/luma/incumbent/kernel.h)

| Source | Executable | Proof | Seconds | Screening ms |
|---|---|---|---:|---:|
| [incumbent](evidence/luma/incumbent/kernel.h) | fc5ebe4ec39b | [proved](evidence/luma/incumbent/proof.log) | 12.5178 | 1.6631 |
| [unroll2](evidence/luma/unroll2/kernel.h) | 468e1f8deabe | [proved](evidence/luma/unroll2/proof.log) | 7.6821 | 1.6784 |
| [zip2](evidence/luma/zip2/kernel.h) | 468e1f8deabe | [proved](evidence/luma/zip2/proof.log) | 7.5972 | same as unroll2 |
| [pipe](evidence/luma/pipe/kernel.h) | 3589bb75426a | [proved](evidence/luma/pipe/proof.log) | 7.9727 | 1.6603 |
| [transpose](evidence/luma/transpose/kernel.h) | 035bc1119c5d | [proved](evidence/luma/transpose/proof.log) | 9.3145 | 1.7166 |
| [transposePipe](evidence/luma/transposePipe/kernel.h) | f40bdddca5d2 | [proved](evidence/luma/transposePipe/proof.log) | 14.3763 | 1.6840 |

### lags

2026-12-30T15:06:34Z · [Preflight](evidence/lags/load.txt) · [Goal](../transfer/lags/Goal.lean) · [Frozen pair](evidence/lags/freeze.json) · [Selected C](evidence/lags/incumbent/kernel.h)

| Source | Executable | Proof | Seconds | Screening ms |
|---|---|---|---:|---:|
| [incumbent](evidence/lags/incumbent/kernel.h) | 4516f537d2fc | [proved](evidence/lags/incumbent/proof.log) | 18.5083 | 2.1765 |
| [unroll2](evidence/lags/unroll2/kernel.h) | a00d2514e7c2 | [proved](evidence/lags/unroll2/proof.log) | 10.2651 | 2.2354 |
| [zip2](evidence/lags/zip2/kernel.h) | e19e7a88e162 | [proved](evidence/lags/zip2/proof.log) | 9.5212 | 2.1412 |
| [pipe](evidence/lags/pipe/kernel.h) | 3630ea29e820 | [proved](evidence/lags/pipe/proof.log) | 10.2714 | 2.2246 |
| [transpose](evidence/lags/transpose/kernel.h) | 0f60dec2a7f7 | [proved](evidence/lags/transpose/proof.log) | 13.0613 | 2.1310 |
| [transposePipe](evidence/lags/transposePipe/kernel.h) | a3639e6f4e95 | [proved](evidence/lags/transposePipe/proof.log) | 28.7027 | 2.1478 |

### product

2026-12-30T15:09:18Z · [Preflight](evidence/product/load.txt) · [Goal](product/Goal.lean) · [Frozen pair](evidence/product/freeze.json) · [Selected C](evidence/product/incumbent/kernel.h)

| Source | Executable | Proof | Seconds | Screening ms |
|---|---|---|---:|---:|
| [incumbent](evidence/product/incumbent/kernel.h) | 0c72fd1671ab | [proved](evidence/product/incumbent/proof.log) | 9.7248 | 10.6637 |
| [ikj](evidence/product/ikj/kernel.h) | 9ddc76aec21b | [proved](evidence/product/ikj/proof.log) | 4.4634 | 4.8483 |
| [jik](evidence/product/jik/kernel.h) | b55ea71b3a81 | [proved](evidence/product/jik/proof.log) | 3.5787 | 11.2073 |
| [jki](evidence/product/jki/kernel.h) | 1cf4b705d024 | [proved](evidence/product/jki/proof.log) | 3.7243 | 25.4364 |
| [kij](evidence/product/kij/kernel.h) | 64ad3ca1d127 | [proved](evidence/product/kij/proof.log) | 4.3702 | 5.1242 |
| [kji](evidence/product/kji/kernel.h) | e29b279c0d95 | [proved](evidence/product/kji/proof.log) | 5.6983 | 18.6201 |
