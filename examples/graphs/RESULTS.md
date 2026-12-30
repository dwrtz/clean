# Incremental verification and graph transfer on Apple Silicon

apple-m4 on macOS-26.5.2-arm64-arm-64bit. Apple clang version 21.0.0 (clang-2100.1.1.101).
Python 3.12.9, Lean (version 4.24.0, arm64-apple-darwin23.6.0, commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b, Release).

**5 of 10 transfer projects promoted a challenger.**
Distances and center are development cases. Every comparison uses
the owner's scalar C compiled with the same flags as the challenger.
The runner screened 72 sources, tried 24 proofs and recorded
432 fresh pairs. Each decision follows the [plan](PLAN.md).

Verification consumed 61.87 s of
185.71 s across these experiments.
Every project started a fresh proof session.
12 of 12 CPU preflights passed.

## Fresh decisions

Each ratio divides summed scalar batch medians by summed challenger
batch medians. The gap uses the fastest verified and fastest test-passing
screening costs. Verification time includes cache construction. The
selected header stays scalar on KEEP. The C links give the exact sources.

| Workload | Challenger | Decision | Reason | Ratio | Wins | Gap | Proof time | Total |
|---|---|---|---|---:|---:|---:|---:|---:|
| [distances](../numeric/distances/Goal.lean) | [dispatch](evidence/distances/dispatch/kernel.h) | [KEEP](evidence/distances/incumbent/kernel.h) | inconclusive | 1.631× | 25/36 | 0.00% | 5.13 s | 13.33 s |
| [center](center/Goal.lean) | [fused](evidence/center/fused/kernel.h) | [PROMOTE](evidence/center/fused/kernel.h) | all thresholds passed | 1.114× | 35/36 | 0.00% | 4.92 s | 11.94 s |
| [sharpen](sharpen/Goal.lean) | [fused](evidence/sharpen/fused/kernel.h) | [PROMOTE](evidence/sharpen/fused/kernel.h) | all thresholds passed | 1.341× | 36/36 | 0.00% | 5.07 s | 16.04 s |
| [resize](resize/Goal.lean) | [interleaved](evidence/resize/interleaved/kernel.h) | [KEEP](evidence/resize/incumbent/kernel.h) | workload regression | 0.692× | 0/36 | 0.00% | 4.95 s | 15.87 s |
| [dense](dense/Goal.lean) | [workers](evidence/dense/workers/kernel.h) | [PROMOTE](evidence/dense/workers/kernel.h) | all thresholds passed | 1.725× | 30/36 | 0.00% | 5.13 s | 16.29 s |
| [softmax](softmax/Goal.lean) | [dispatch](evidence/softmax/dispatch/kernel.h) | [KEEP](evidence/softmax/incumbent/kernel.h) | workload regression | 0.975× | 12/36 | 0.00% | 5.16 s | 16.02 s |
| [layernorm](layernorm/Goal.lean) | [dispatch](evidence/layernorm/dispatch/kernel.h) | [KEEP](evidence/layernorm/incumbent/kernel.h) | workload regression | 1.062× | 31/36 | 0.00% | 5.57 s | 16.43 s |
| [butterfly](butterfly/Goal.lean) | [dispatch](evidence/butterfly/dispatch/kernel.h) | [KEEP](evidence/butterfly/incumbent/kernel.h) | workload regression | 0.931× | 12/36 | 0.00% | 5.60 s | 16.66 s |
| [sparse](sparse/Goal.lean) | [workers](evidence/sparse/workers/kernel.h) | [KEEP](evidence/sparse/incumbent/kernel.h) | workload regression | 1.645× | 26/36 | 0.00% | 4.95 s | 15.94 s |
| [wave](wave/Goal.lean) | [fused](evidence/wave/fused/kernel.h) | [PROMOTE](evidence/wave/fused/kernel.h) | all thresholds passed | 1.360× | 36/36 | 0.00% | 5.49 s | 16.30 s |
| [composite](composite/Goal.lean) | [fused](evidence/composite/fused/kernel.h) | [PROMOTE](evidence/composite/fused/kernel.h) | all thresholds passed | 1.085× | 31/36 | 0.00% | 5.04 s | 15.74 s |
| [stereo](stereo/Goal.lean) | [fused](evidence/stereo/fused/kernel.h) | [PROMOTE](evidence/stereo/fused/kernel.h) | all thresholds passed | 1.453× | 36/36 | 0.00% | 4.88 s | 15.15 s |

## Per-shape confirmation

Times are paired batch medians divided by calls. The three dimensions
are rows, columns and reduction depth. For image and signal operations
without a dot product, depth is an unused input dimension. The timer
includes all scratch work, packing, thread launch and joins.

| Job | Shape | Calls | Scalar ns/call | Challenger ns/call | Speedup | Wins |
|---|---|---:|---:|---:|---:|---:|
| distances | 15 × 33 × 13 | 652 | 927.69 | 376.41 | 2.465× | 12/12 |
| distances | 64 × 128 × 96 | 6 | 23,066.00 | 22,763.83 | 1.013× | 7/12 |
| distances | 25 × 257 × 127 | 6 | 33,822.92 | 33,003.50 | 1.025× | 6/12 |
| center | 15 × 17 × 3 | 515 | 202.55 | 164.77 | 1.229× | 12/12 |
| center | 63 × 65 × 4 | 33 | 3,484.23 | 3,177.39 | 1.097× | 11/12 |
| center | 127 × 129 × 7 | 9 | 14,467.61 | 13,775.44 | 1.050× | 12/12 |
| sharpen | 9 × 31 × 1 | 470 | 338.08 | 246.99 | 1.369× | 12/12 |
| sharpen | 96 × 128 × 1 | 11 | 10,435.59 | 7,712.09 | 1.353× | 12/12 |
| sharpen | 256 × 257 × 1 | 2 | 58,291.50 | 45,083.25 | 1.293× | 12/12 |
| resize | 5 × 30 × 1 | 874 | 127.67 | 159.06 | 0.803× | 0/12 |
| resize | 48 × 192 × 1 | 15 | 5,291.67 | 8,777.80 | 0.603× | 0/12 |
| resize | 256 × 512 × 1 | 2 | 86,708.25 | 127,958.25 | 0.678× | 0/12 |
| dense | 3 × 17 × 33 | 2,571 | 230.83 | 230.53 | 1.001× | 6/12 |
| dense | 64 × 64 × 128 | 33 | 109,754.42 | 75,636.38 | 1.451× | 12/12 |
| dense | 128 × 129 × 256 | 8 | 1,264,072.94 | 652,229.12 | 1.938× | 12/12 |
| softmax | 17 × 23 × 1 | 336 | 841.39 | 818.83 | 1.028× | 10/12 |
| softmax | 64 × 128 × 1 | 17 | 16,916.68 | 17,384.79 | 0.973× | 2/12 |
| softmax | 192 × 511 × 1 | 2 | 200,843.75 | 213,270.75 | 0.942× | 0/12 |
| layernorm | 8 × 29 × 1 | 565 | 462.91 | 466.00 | 0.993× | 7/12 |
| layernorm | 67 × 127 × 1 | 16 | 15,471.38 | 14,707.00 | 1.052× | 12/12 |
| layernorm | 128 × 512 × 1 | 3 | 127,125.00 | 113,354.17 | 1.121× | 12/12 |
| butterfly | 7 × 16 × 1 | 1,171 | 167.56 | 154.78 | 1.083× | 12/12 |
| butterfly | 64 × 128 × 1 | 17 | 11,953.41 | 14,410.53 | 0.829× | 0/12 |
| butterfly | 128 × 512 × 1 | 3 | 101,361.17 | 109,708.17 | 0.924× | 0/12 |
| sparse | 1 × 21 × 43 | 6,242 | 104.94 | 108.18 | 0.970× | 2/12 |
| sparse | 64 × 64 × 128 | 33 | 67,170.45 | 53,339.64 | 1.259× | 12/12 |
| sparse | 128 × 255 × 384 | 5 | 1,904,387.50 | 1,020,075.00 | 1.867× | 12/12 |
| wave | 13 × 15 × 1 | 673 | 614.51 | 376.21 | 1.633× | 12/12 |
| wave | 96 × 127 × 1 | 11 | 17,517.05 | 14,617.41 | 1.198× | 12/12 |
| wave | 256 × 256 × 1 | 3 | 91,083.33 | 77,527.83 | 1.175× | 12/12 |
| composite | 8 × 17 × 1 | 964 | 129.11 | 110.39 | 1.170× | 12/12 |
| composite | 63 × 129 × 1 | 17 | 4,520.82 | 4,265.91 | 1.060× | 11/12 |
| composite | 257 × 255 × 1 | 3 | 37,715.33 | 36,972.17 | 1.020× | 8/12 |
| stereo | 5 × 24 × 1 | 1,093 | 90.12 | 56.04 | 1.608× | 12/12 |
| stereo | 64 × 96 × 1 | 22 | 2,970.66 | 1,980.11 | 1.500× | 12/12 |
| stereo | 192 × 256 × 1 | 3 | 23,270.83 | 18,666.67 | 1.247× | 12/12 |

## Verification costs

The three passes use the same C headers from the earlier six numerical
projects. Only proof checking is timed here. Generic module compilation
and the first use of every owner are charged to the new passes. The first
project pays for building the shared module. Totals include session startup.
The ranked pass uses the original screening order by cost and reaches
the same finalists. It draws no new timing samples.

| Prior workload | Original, s | Incremental, s | Ranked, s |
|---|---:|---:|---:|
| matrix | 45.084 | 6.260 | 3.930 |
| convolution | 46.207 | 4.390 | 1.913 |
| fir | 35.535 | 3.773 | 1.750 |
| tensor | 63.999 | 5.330 | 2.093 |
| distances | 46.563 | 4.156 | 1.839 |
| stencil | 55.274 | 5.085 | 2.065 |
| **Total** | **292.662** | **29.052** | **13.628** |
| Proofs checked | 36 | 36 | 12 |
| Speedup | 1.00× | 10.07× | 21.48× |

With the owner cached, 29 of 30 challengers took
under one second. Median time was 0.643 s and
the slowest took 1.021 s.

See the [original](costs/baseline.json), [all-candidate](costs/all-v1.json)
and [ranked](costs/ranked-v1.json) samples. Each pass was timed once on
this development host. No quiet-host filter was applied to proof costs.
The comparison includes a change in audit mode described in the
[verification guide](../../toolchain/Graphs.md).

## Screening and evidence

An unattempted proof has no receipt. Native tests and timings remain
available for that source. Distinct schedules can yield the same binary.
Each archive includes the input, compiler, artifact and proof identities.

### distances

2026-12-30T19:35:36Z · [Oracle](../numeric/distances/oracle.h) · [Preflight](evidence/distances/preflight.txt) · [Frozen pair](evidence/distances/freeze.json) · [Raw rows](evidence/distances/run.json)

| Schedule | Artifact | Tests | Proof | Seconds | Screening ms |
|---|---|---|---|---:|---:|
| [incumbent](evidence/distances/incumbent/kernel.h) | 6d0fa5c27187 | [passed](evidence/distances/incumbent/test.log) | [verified](evidence/distances/incumbent/proof.log) | 4.163 | 0.9511 |
| [panel](evidence/distances/panel/kernel.h) | 70c5e9bf2efb | [passed](evidence/distances/panel/test.log) | skipped | — | 0.6544 |
| [depth](evidence/distances/depth/kernel.h) | 611ace3d3865 | [passed](evidence/distances/depth/test.log) | skipped | — | 1.7815 |
| [wide](evidence/distances/wide/kernel.h) | 3bf7073fba8c | [passed](evidence/distances/wide/test.log) | skipped | — | 1.6725 |
| [dispatch](evidence/distances/dispatch/kernel.h) | 9f9bffc0c5f3 | [passed](evidence/distances/dispatch/test.log) | [verified](evidence/distances/dispatch/proof.log) | 0.915 | 0.5651 |
| [workers](evidence/distances/workers/kernel.h) | 8041c90d6e80 | [passed](evidence/distances/workers/test.log) | skipped | — | 1.7487 |

### center

2026-12-30T19:35:55Z · [Oracle](center/oracle.h) · [Preflight](evidence/center/preflight.txt) · [Frozen pair](evidence/center/freeze.json) · [Raw rows](evidence/center/run.json)

| Schedule | Artifact | Tests | Proof | Seconds | Screening ms |
|---|---|---|---|---:|---:|
| [incumbent](evidence/center/incumbent/kernel.h) | 8c57891d23a5 | [passed](evidence/center/incumbent/test.log) | [verified](evidence/center/incumbent/proof.log) | 4.367 | 0.3493 |
| [fused](evidence/center/fused/kernel.h) | e7ffc47487c3 | [passed](evidence/center/fused/test.log) | [verified](evidence/center/fused/proof.log) | 0.505 | 0.3128 |
| [interleaved](evidence/center/interleaved/kernel.h) | 456a2153738c | [passed](evidence/center/interleaved/test.log) | skipped | — | 0.6198 |
| [tiled](evidence/center/tiled/kernel.h) | b942ab6af5a4 | [passed](evidence/center/tiled/test.log) | skipped | — | 0.4316 |
| [dispatch](evidence/center/dispatch/kernel.h) | dd2c7abe3645 | [passed](evidence/center/dispatch/test.log) | skipped | — | 0.3175 |
| [workers](evidence/center/workers/kernel.h) | fe899f3540bb | [passed](evidence/center/workers/test.log) | skipped | — | 0.9223 |

### sharpen

2026-12-30T19:36:12Z · [Oracle](sharpen/oracle.h) · [Preflight](evidence/sharpen/preflight.txt) · [Frozen pair](evidence/sharpen/freeze.json) · [Raw rows](evidence/sharpen/run.json)

| Schedule | Artifact | Tests | Proof | Seconds | Screening ms |
|---|---|---|---|---:|---:|
| [incumbent](evidence/sharpen/incumbent/kernel.h) | 4d52afaba028 | [passed](evidence/sharpen/incumbent/test.log) | [verified](evidence/sharpen/incumbent/proof.log) | 4.513 | 0.3940 |
| [fused](evidence/sharpen/fused/kernel.h) | 97d70c0f8656 | [passed](evidence/sharpen/fused/test.log) | [verified](evidence/sharpen/fused/proof.log) | 0.505 | 0.2864 |
| [interleaved](evidence/sharpen/interleaved/kernel.h) | 2e5b564e5c43 | [passed](evidence/sharpen/interleaved/test.log) | skipped | — | 0.5038 |
| [tiled](evidence/sharpen/tiled/kernel.h) | 1e36d029e746 | [passed](evidence/sharpen/tiled/test.log) | skipped | — | 0.8037 |
| [dispatch](evidence/sharpen/dispatch/kernel.h) | 11b6274d76ab | [passed](evidence/sharpen/dispatch/test.log) | skipped | — | 0.3214 |
| [workers](evidence/sharpen/workers/kernel.h) | 4af9625f93a0 | [passed](evidence/sharpen/workers/test.log) | skipped | — | 0.5035 |

### resize

2026-12-30T19:36:32Z · [Oracle](resize/oracle.h) · [Preflight](evidence/resize/preflight.txt) · [Frozen pair](evidence/resize/freeze.json) · [Raw rows](evidence/resize/run.json)

| Schedule | Artifact | Tests | Proof | Seconds | Screening ms |
|---|---|---|---|---:|---:|
| [incumbent](evidence/resize/incumbent/kernel.h) | 2d0005649870 | [passed](evidence/resize/incumbent/test.log) | [verified](evidence/resize/incumbent/proof.log) | 4.406 | 0.3574 |
| [fused](evidence/resize/fused/kernel.h) | d5247ddbb4f7 | [passed](evidence/resize/fused/test.log) | skipped | — | 0.7296 |
| [interleaved](evidence/resize/interleaved/kernel.h) | 0ad49dd2f0ad | [passed](evidence/resize/interleaved/test.log) | [verified](evidence/resize/interleaved/proof.log) | 0.496 | 0.5289 |
| [tiled](evidence/resize/tiled/kernel.h) | e9513d60e14f | [passed](evidence/resize/tiled/test.log) | skipped | — | 0.7483 |
| [dispatch](evidence/resize/dispatch/kernel.h) | 423568260e40 | [passed](evidence/resize/dispatch/test.log) | skipped | — | 0.6623 |
| [workers](evidence/resize/workers/kernel.h) | cf0edd8ffeec | [passed](evidence/resize/workers/test.log) | skipped | — | 0.8077 |

### dense

2026-12-30T19:36:57Z · [Oracle](dense/oracle.h) · [Preflight](evidence/dense/preflight.txt) · [Frozen pair](evidence/dense/freeze.json) · [Raw rows](evidence/dense/run.json)

| Schedule | Artifact | Tests | Proof | Seconds | Screening ms |
|---|---|---|---|---:|---:|
| [incumbent](evidence/dense/incumbent/kernel.h) | 7b729cde5e43 | [passed](evidence/dense/incumbent/test.log) | [verified](evidence/dense/incumbent/proof.log) | 4.350 | 13.9066 |
| [fused](evidence/dense/fused/kernel.h) | f64cc0c88b34 | [passed](evidence/dense/fused/test.log) | skipped | — | 14.0826 |
| [interleaved](evidence/dense/interleaved/kernel.h) | 0ff1295c3741 | [passed](evidence/dense/interleaved/test.log) | skipped | — | 14.4996 |
| [tiled](evidence/dense/tiled/kernel.h) | dedbc633dbd3 | [passed](evidence/dense/tiled/test.log) | skipped | — | 14.2117 |
| [dispatch](evidence/dense/dispatch/kernel.h) | cffb5c73590c | [passed](evidence/dense/dispatch/test.log) | skipped | — | 14.1404 |
| [workers](evidence/dense/workers/kernel.h) | 0719f8c6cbe6 | [passed](evidence/dense/workers/test.log) | [verified](evidence/dense/workers/proof.log) | 0.729 | 8.2239 |

### softmax

2026-12-30T19:37:18Z · [Oracle](softmax/oracle.h) · [Preflight](evidence/softmax/preflight.txt) · [Frozen pair](evidence/softmax/freeze.json) · [Raw rows](evidence/softmax/run.json)

| Schedule | Artifact | Tests | Proof | Seconds | Screening ms |
|---|---|---|---|---:|---:|
| [incumbent](evidence/softmax/incumbent/kernel.h) | 13f7d59f6c37 | [passed](evidence/softmax/incumbent/test.log) | [verified](evidence/softmax/incumbent/proof.log) | 4.380 | 0.9794 |
| [fused](evidence/softmax/fused/kernel.h) | bc59a6c86035 | [passed](evidence/softmax/fused/test.log) | skipped | — | 1.1486 |
| [interleaved](evidence/softmax/interleaved/kernel.h) | 862f792335e2 | [passed](evidence/softmax/interleaved/test.log) | skipped | — | 1.5108 |
| [tiled](evidence/softmax/tiled/kernel.h) | 297d24093c22 | [passed](evidence/softmax/tiled/test.log) | skipped | — | 1.0561 |
| [dispatch](evidence/softmax/dispatch/kernel.h) | 6ad98065d896 | [passed](evidence/softmax/dispatch/test.log) | [verified](evidence/softmax/dispatch/proof.log) | 0.729 | 0.9886 |
| [workers](evidence/softmax/workers/kernel.h) | 3d61fbbd8427 | [passed](evidence/softmax/workers/test.log) | skipped | — | 1.1140 |

### layernorm

2026-12-30T19:37:39Z · [Oracle](layernorm/oracle.h) · [Preflight](evidence/layernorm/preflight.txt) · [Frozen pair](evidence/layernorm/freeze.json) · [Raw rows](evidence/layernorm/run.json)

| Schedule | Artifact | Tests | Proof | Seconds | Screening ms |
|---|---|---|---|---:|---:|
| [incumbent](evidence/layernorm/incumbent/kernel.h) | e11d565869cc | [passed](evidence/layernorm/incumbent/test.log) | [verified](evidence/layernorm/incumbent/proof.log) | 4.612 | 0.8822 |
| [fused](evidence/layernorm/fused/kernel.h) | 743b95b928a1 | [passed](evidence/layernorm/fused/test.log) | skipped | — | 0.8377 |
| [interleaved](evidence/layernorm/interleaved/kernel.h) | c91328b4bba9 | [passed](evidence/layernorm/interleaved/test.log) | skipped | — | 1.5256 |
| [tiled](evidence/layernorm/tiled/kernel.h) | 8dc6a688b7ae | [passed](evidence/layernorm/tiled/test.log) | skipped | — | 1.0889 |
| [dispatch](evidence/layernorm/dispatch/kernel.h) | 9c7a4291f8e0 | [passed](evidence/layernorm/dispatch/test.log) | [verified](evidence/layernorm/dispatch/proof.log) | 0.913 | 0.8270 |
| [workers](evidence/layernorm/workers/kernel.h) | a09f33ecf108 | [passed](evidence/layernorm/workers/test.log) | skipped | — | 0.9584 |

### butterfly

2026-12-30T19:38:02Z · [Oracle](butterfly/oracle.h) · [Preflight](evidence/butterfly/preflight.txt) · [Frozen pair](evidence/butterfly/freeze.json) · [Raw rows](evidence/butterfly/run.json)

| Schedule | Artifact | Tests | Proof | Seconds | Screening ms |
|---|---|---|---|---:|---:|
| [incumbent](evidence/butterfly/incumbent/kernel.h) | 78a8a0f87dbc | [passed](evidence/butterfly/incumbent/test.log) | [verified](evidence/butterfly/incumbent/proof.log) | 4.639 | 0.6980 |
| [fused](evidence/butterfly/fused/kernel.h) | 114b1ed95adc | [passed](evidence/butterfly/fused/test.log) | skipped | — | 0.7520 |
| [interleaved](evidence/butterfly/interleaved/kernel.h) | 9ef7426bbd02 | [passed](evidence/butterfly/interleaved/test.log) | skipped | — | 0.9500 |
| [tiled](evidence/butterfly/tiled/kernel.h) | f666291aa4d2 | [passed](evidence/butterfly/tiled/test.log) | skipped | — | 0.9203 |
| [dispatch](evidence/butterfly/dispatch/kernel.h) | e83f8bdd5da7 | [passed](evidence/butterfly/dispatch/test.log) | [verified](evidence/butterfly/dispatch/proof.log) | 0.910 | 0.7430 |
| [workers](evidence/butterfly/workers/kernel.h) | a2867a6d9b22 | [passed](evidence/butterfly/workers/test.log) | skipped | — | 0.8883 |

### sparse

2026-12-30T19:38:24Z · [Oracle](sparse/oracle.h) · [Preflight](evidence/sparse/preflight.txt) · [Frozen pair](evidence/sparse/freeze.json) · [Raw rows](evidence/sparse/run.json)

| Schedule | Artifact | Tests | Proof | Seconds | Screening ms |
|---|---|---|---|---:|---:|
| [incumbent](evidence/sparse/incumbent/kernel.h) | 7daee98218ad | [passed](evidence/sparse/incumbent/test.log) | [verified](evidence/sparse/incumbent/proof.log) | 4.282 | 8.1777 |
| [fused](evidence/sparse/fused/kernel.h) | dbdf35f711e6 | [passed](evidence/sparse/fused/test.log) | skipped | — | 8.1564 |
| [interleaved](evidence/sparse/interleaved/kernel.h) | 9ae8361b98d1 | [passed](evidence/sparse/interleaved/test.log) | skipped | — | 8.2347 |
| [tiled](evidence/sparse/tiled/kernel.h) | b10f67332e04 | [passed](evidence/sparse/tiled/test.log) | skipped | — | 8.1656 |
| [dispatch](evidence/sparse/dispatch/kernel.h) | 15f3d84b180d | [passed](evidence/sparse/dispatch/test.log) | skipped | — | 8.1057 |
| [workers](evidence/sparse/workers/kernel.h) | a37b71b1f48a | [passed](evidence/sparse/workers/test.log) | [verified](evidence/sparse/workers/proof.log) | 0.623 | 5.2572 |

### wave

2026-12-30T19:38:45Z · [Oracle](wave/oracle.h) · [Preflight](evidence/wave/preflight.txt) · [Frozen pair](evidence/wave/freeze.json) · [Raw rows](evidence/wave/run.json)

| Schedule | Artifact | Tests | Proof | Seconds | Screening ms |
|---|---|---|---|---:|---:|
| [incumbent](evidence/wave/incumbent/kernel.h) | 245b79a3a8be | [passed](evidence/wave/incumbent/test.log) | [verified](evidence/wave/incumbent/proof.log) | 4.828 | 0.8996 |
| [fused](evidence/wave/fused/kernel.h) | e4235e2c22c8 | [passed](evidence/wave/fused/test.log) | [verified](evidence/wave/fused/proof.log) | 0.614 | 0.6500 |
| [interleaved](evidence/wave/interleaved/kernel.h) | 4cec18d39a6c | [passed](evidence/wave/interleaved/test.log) | skipped | — | 0.6696 |
| [tiled](evidence/wave/tiled/kernel.h) | 44229ebeda95 | [passed](evidence/wave/tiled/test.log) | skipped | — | 1.4120 |
| [dispatch](evidence/wave/dispatch/kernel.h) | 143781b93d3e | [passed](evidence/wave/dispatch/test.log) | skipped | — | 0.7885 |
| [workers](evidence/wave/workers/kernel.h) | e43c06cb5346 | [passed](evidence/wave/workers/test.log) | skipped | — | 0.7724 |

### composite

2026-12-30T19:39:06Z · [Oracle](composite/oracle.h) · [Preflight](evidence/composite/preflight.txt) · [Frozen pair](evidence/composite/freeze.json) · [Raw rows](evidence/composite/run.json)

| Schedule | Artifact | Tests | Proof | Seconds | Screening ms |
|---|---|---|---|---:|---:|
| [incumbent](evidence/composite/incumbent/kernel.h) | 9f82d96c9720 | [passed](evidence/composite/incumbent/test.log) | [verified](evidence/composite/incumbent/proof.log) | 4.498 | 0.3138 |
| [fused](evidence/composite/fused/kernel.h) | 14a0cb640b5f | [passed](evidence/composite/fused/test.log) | [verified](evidence/composite/fused/proof.log) | 0.496 | 0.2960 |
| [interleaved](evidence/composite/interleaved/kernel.h) | 320c4305be39 | [passed](evidence/composite/interleaved/test.log) | skipped | — | 0.4801 |
| [tiled](evidence/composite/tiled/kernel.h) | ca003918246d | [passed](evidence/composite/tiled/test.log) | skipped | — | 0.6606 |
| [dispatch](evidence/composite/dispatch/kernel.h) | 48b72cff7f9f | [passed](evidence/composite/dispatch/test.log) | skipped | — | 0.2995 |
| [workers](evidence/composite/workers/kernel.h) | 57355c2a83c7 | [passed](evidence/composite/workers/test.log) | skipped | — | 0.6356 |

### stereo

2026-12-30T19:39:29Z · [Oracle](stereo/oracle.h) · [Preflight](evidence/stereo/preflight.txt) · [Frozen pair](evidence/stereo/freeze.json) · [Raw rows](evidence/stereo/run.json)

| Schedule | Artifact | Tests | Proof | Seconds | Screening ms |
|---|---|---|---|---:|---:|
| [incumbent](evidence/stereo/incumbent/kernel.h) | f72892512e63 | [passed](evidence/stereo/incumbent/test.log) | [verified](evidence/stereo/incumbent/proof.log) | 4.324 | 0.2355 |
| [fused](evidence/stereo/fused/kernel.h) | 14b1ee125502 | [passed](evidence/stereo/fused/test.log) | [verified](evidence/stereo/fused/proof.log) | 0.505 | 0.1590 |
| [interleaved](evidence/stereo/interleaved/kernel.h) | cd4f7bb61729 | [passed](evidence/stereo/interleaved/test.log) | skipped | — | 0.2945 |
| [tiled](evidence/stereo/tiled/kernel.h) | 18b8578808ce | [passed](evidence/stereo/tiled/test.log) | skipped | — | 0.4119 |
| [dispatch](evidence/stereo/dispatch/kernel.h) | d8a19f4651af | [passed](evidence/stereo/dispatch/test.log) | skipped | — | 0.1875 |
| [workers](evidence/stereo/workers/kernel.h) | 27b826a9abfe | [passed](evidence/stereo/workers/test.log) | skipped | — | 0.5334 |
