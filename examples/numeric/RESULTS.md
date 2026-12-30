# Numerical kernels on Apple Silicon

apple-m4, macOS-26.5.2-arm64-arm-64bit, Apple clang version 21.0.0 (clang-2100.1.1.101).
Python 3.12.9, Lean (version 4.24.0, arm64-apple-darwin23.6.0, commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b, Release).

The [plan](PLAN.md) fixes the search and the deployment rule.
The matrix is the development case. All other projects use the
[same frozen optimizer](../../toolchain/numeric/frozen.json).
Each ratio compares the project's own scalar C at -O3 with its
verified challenger. The older uint64 matrix, application startup,
and whole-process Blood scores are separate.

## Confirmation and deployment

The deployment decision includes the CPU preflight. A busy run
is diagnostic even when the timing rule passes. The selected
header is the incumbent for every KEEP.

| Project | Challenger | Selected C | Decision | Reason | Ratio | Wins | Gap | Proof time | Total |
|---|---|---|---|---|---:|---:|---:|---:|---:|
| [matrix](matrix/Goal.lean) | [combined](evidence/matrix/combined/kernel.h) | [combined](evidence/matrix/combined/kernel.h) | [PROMOTE](evidence/matrix/decision.json) | all thresholds passed | 3.880× | 36/36 | 0.00% | 43.79 s | 50.97 s |
| [convolution](convolution/Goal.lean) | [blocked](evidence/convolution/blocked/kernel.h) | [blocked](evidence/convolution/blocked/kernel.h) | [PROMOTE](evidence/convolution/decision.json) | all thresholds passed | 5.775× | 36/36 | 0.00% | 47.91 s | 58.30 s |
| [fir](fir/Goal.lean) | [blocked](evidence/fir/blocked/kernel.h) | [blocked](evidence/fir/blocked/kernel.h) | [PROMOTE](evidence/fir/decision.json) | all thresholds passed | 4.453× | 36/36 | 0.00% | 35.76 s | 45.70 s |
| [tensor](tensor/Goal.lean) | [blocked](evidence/tensor/blocked/kernel.h) | [blocked](evidence/tensor/blocked/kernel.h) | [PROMOTE](evidence/tensor/decision.json) | all thresholds passed | 7.332× | 36/36 | 0.00% | 65.89 s | 76.71 s |
| [distances](distances/Goal.lean) | [blocked](evidence/distances/blocked/kernel.h) | [incumbent](evidence/distances/incumbent/kernel.h) | [KEEP](evidence/distances/decision.json) | workload regression | 1.441× | 12/36 | 0.00% | 44.77 s | 54.89 s |
| [stencil](stencil/Goal.lean) | [blocked](evidence/stencil/blocked/kernel.h) | [blocked](evidence/stencil/blocked/kernel.h) | [PROMOTE](evidence/stencil/decision.json) | all thresholds passed | 4.355× | 36/36 | 0.00% | 57.59 s | 68.65 s |

## Fresh paired samples

Extents are in scalar loop order, with the output dimensions first.
Each duration is the median batch time divided by calls. The overall
ratio divides summed scalar batch medians by summed challenger batch
medians. Each batch includes all packing, output and tail work.

| Kernel | Extents | Calls | Scalar ns/call | Challenger ns/call | Ratio | Wins |
|---|---|---:|---:|---:|---:|---:|
| matrix | 129 × 7 × 255 | 19 | 70,458.32 | 42,287.26 | 1.666× | 12/12 |
| matrix | 128 × 128 × 128 | 3 | 641,312.50 | 58,298.67 | 11.000× | 12/12 |
| matrix | 39 × 319 × 113 | 3 | 371,444.50 | 49,951.17 | 7.436× | 12/12 |
| convolution | 17 × 33 × 3 × 3 | 831 | 1,088.67 | 268.15 | 4.060× | 12/12 |
| convolution | 144 × 256 × 5 × 5 | 5 | 228,275.00 | 31,533.30 | 7.239× | 12/12 |
| convolution | 63 × 127 × 9 × 7 | 9 | 159,919.00 | 24,780.06 | 6.454× | 12/12 |
| fir | 63 × 11 | 6,053 | 94.28 | 48.14 | 1.958× | 12/12 |
| fir | 256 × 64 | 257 | 2,956.88 | 578.23 | 5.114× | 12/12 |
| fir | 511 × 255 | 33 | 42,523.36 | 5,272.73 | 8.065× | 12/12 |
| tensor | 2 × 3 × 19 × 2 × 3 × 11 | 558 | 2,788.94 | 647.55 | 4.307× | 12/12 |
| tensor | 6 × 8 × 64 × 3 × 5 × 13 | 8 | 206,549.50 | 16,781.25 | 12.308× | 12/12 |
| tensor | 3 × 9 × 113 × 4 × 3 × 32 | 4 | 353,385.50 | 33,703.12 | 10.485× | 12/12 |
| distances | 15 × 33 × 13 | 652 | 928.94 | 359.25 | 2.586× | 12/12 |
| distances | 64 × 128 × 96 | 6 | 23,055.58 | 31,434.00 | 0.733× | 0/12 |
| distances | 25 × 257 × 127 | 6 | 33,965.33 | 39,118.00 | 0.868× | 0/12 |
| stencil | 4 × 11 × 17 × 3 × 3 × 3 | 208 | 4,569.11 | 1,462.34 | 3.125× | 12/12 |
| stencil | 8 × 32 × 64 × 3 × 3 × 3 | 10 | 95,754.20 | 20,250.00 | 4.729× | 12/12 |
| stencil | 10 × 23 × 49 × 3 × 5 × 5 | 5 | 230,625.00 | 39,241.70 | 5.877× | 12/12 |

## Screening and verification

The gap divides the fastest verified cost by the fastest test-passing
cost and subtracts one. Cost sums screening batch medians over the
three shapes. An identical executable is timed once. The C, proof,
native tests and receipt are retained separately for each source.

### matrix

2026-12-30T17:50:44Z · [Load](evidence/matrix/load.txt) · [Raw rows](evidence/matrix/run.json) · [Frozen pair](evidence/matrix/freeze.json) · [Oracle](matrix/oracle.h)

| C source | Schedule | Executable | Proof | Seconds | Screening ms |
|---|---|---|---|---:|---:|
| [incumbent](evidence/matrix/incumbent/kernel.h) | [scalar](evidence/matrix/incumbent/Proposal.lean) | fe8426b8e6f1 | [passed](evidence/matrix/incumbent/proof.log) | 3.445 | 4.4254 |
| [registers](evidence/matrix/registers/kernel.h) | [.registers 4](evidence/matrix/registers/Proposal.lean) | 0ba7922206c1 | [passed](evidence/matrix/registers/proof.log) | 4.914 | 2.1704 |
| [lanes](evidence/matrix/lanes/kernel.h) | [.registers 8, .vector](evidence/matrix/lanes/Proposal.lean) | 3a08c812772f | [passed](evidence/matrix/lanes/proof.log) | 5.498 | 1.8795 |
| [pipeline](evidence/matrix/pipeline/kernel.h) | [.registers 8, .vector, .pipeline](evidence/matrix/pipeline/Proposal.lean) | df35fea317d2 | [passed](evidence/matrix/pipeline/proof.log) | 8.265 | 1.8654 |
| [blocked](evidence/matrix/blocked/kernel.h) | [.tile 64 32, .panel, .registers 16, .vector](evidence/matrix/blocked/Proposal.lean) | df2045ce97df | [passed](evidence/matrix/blocked/proof.log) | 8.286 | 1.1450 |
| [combined](evidence/matrix/combined/kernel.h) | [.tile 64 32, .panel, .registers 16, .vector, .pipeline](evidence/matrix/combined/Proposal.lean) | ed31f21240f7 | [passed](evidence/matrix/combined/proof.log) | 13.386 | 1.1381 |

### convolution

2026-12-30T17:52:03Z · [Load](evidence/convolution/load.txt) · [Raw rows](evidence/convolution/run.json) · [Frozen pair](evidence/convolution/freeze.json) · [Oracle](convolution/oracle.h)

| C source | Schedule | Executable | Proof | Seconds | Screening ms |
|---|---|---|---|---:|---:|
| [incumbent](evidence/convolution/incumbent/kernel.h) | [scalar](evidence/convolution/incumbent/Proposal.lean) | bbb4154ef247 | [passed](evidence/convolution/incumbent/proof.log) | 3.783 | 3.5296 |
| [registers](evidence/convolution/registers/kernel.h) | [.registers 4](evidence/convolution/registers/Proposal.lean) | 77d2a9daf037 | [passed](evidence/convolution/registers/proof.log) | 5.524 | 1.4147 |
| [lanes](evidence/convolution/lanes/kernel.h) | [.registers 8, .vector](evidence/convolution/lanes/Proposal.lean) | e834248c5545 | [passed](evidence/convolution/lanes/proof.log) | 6.286 | 0.6610 |
| [pipeline](evidence/convolution/pipeline/kernel.h) | [.registers 8, .vector, .pipeline](evidence/convolution/pipeline/Proposal.lean) | fc5ca027bf7f | [passed](evidence/convolution/pipeline/proof.log) | 9.589 | 0.7820 |
| [blocked](evidence/convolution/blocked/kernel.h) | [.tile 64 32, .registers 16, .vector](evidence/convolution/blocked/Proposal.lean) | a53879e67051 | [passed](evidence/convolution/blocked/proof.log) | 8.273 | 0.6188 |
| [combined](evidence/convolution/combined/kernel.h) | [.tile 64 32, .registers 16, .vector, .pipeline](evidence/convolution/combined/Proposal.lean) | f8424d536e92 | [passed](evidence/convolution/combined/proof.log) | 14.451 | 0.6514 |

### fir

2026-12-30T17:53:07Z · [Load](evidence/fir/load.txt) · [Raw rows](evidence/fir/run.json) · [Frozen pair](evidence/fir/freeze.json) · [Oracle](fir/oracle.h)

| C source | Schedule | Executable | Proof | Seconds | Screening ms |
|---|---|---|---|---:|---:|
| [incumbent](evidence/fir/incumbent/kernel.h) | [scalar](evidence/fir/incumbent/Proposal.lean) | a0543e4806aa | [passed](evidence/fir/incumbent/proof.log) | 3.403 | 2.6853 |
| [registers](evidence/fir/registers/kernel.h) | [.registers 4](evidence/fir/registers/Proposal.lean) | 168bb5661449 | [passed](evidence/fir/registers/proof.log) | 4.795 | 1.7764 |
| [lanes](evidence/fir/lanes/kernel.h) | [.registers 8, .vector](evidence/fir/lanes/Proposal.lean) | 65e9ebd0f672 | [passed](evidence/fir/lanes/proof.log) | 4.950 | 0.7686 |
| [pipeline](evidence/fir/pipeline/kernel.h) | [.registers 8, .vector, .pipeline](evidence/fir/pipeline/Proposal.lean) | 47b7feaf3da3 | [passed](evidence/fir/pipeline/proof.log) | 7.187 | 0.8273 |
| [blocked](evidence/fir/blocked/kernel.h) | [.tile 64 32, .registers 16, .vector](evidence/fir/blocked/Proposal.lean) | 8860a14d39d0 | [passed](evidence/fir/blocked/proof.log) | 6.251 | 0.6138 |
| [combined](evidence/fir/combined/kernel.h) | [.tile 64 32, .registers 16, .vector, .pipeline](evidence/fir/combined/Proposal.lean) | 4f60c41d90ba | [passed](evidence/fir/combined/proof.log) | 9.170 | 0.6746 |

### tensor

2026-12-30T17:53:59Z · [Load](evidence/tensor/load.txt) · [Raw rows](evidence/tensor/run.json) · [Frozen pair](evidence/tensor/freeze.json) · [Oracle](tensor/oracle.h)

| C source | Schedule | Executable | Proof | Seconds | Screening ms |
|---|---|---|---|---:|---:|
| [incumbent](evidence/tensor/incumbent/kernel.h) | [scalar](evidence/tensor/incumbent/Proposal.lean) | da4eae5e5149 | [passed](evidence/tensor/incumbent/proof.log) | 4.167 | 4.5941 |
| [registers](evidence/tensor/registers/kernel.h) | [.registers 4](evidence/tensor/registers/Proposal.lean) | b4e6c1c5d024 | [passed](evidence/tensor/registers/proof.log) | 6.737 | 1.9639 |
| [lanes](evidence/tensor/lanes/kernel.h) | [.registers 8, .vector](evidence/tensor/lanes/Proposal.lean) | 66f3fdca0edc | [passed](evidence/tensor/lanes/proof.log) | 7.935 | 0.9188 |
| [pipeline](evidence/tensor/pipeline/kernel.h) | [.registers 8, .vector, .pipeline](evidence/tensor/pipeline/Proposal.lean) | aa1762b2f7f0 | [passed](evidence/tensor/pipeline/proof.log) | 13.804 | 0.9221 |
| [blocked](evidence/tensor/blocked/kernel.h) | [.tile 64 32, .panel, .registers 16, .vector](evidence/tensor/blocked/Proposal.lean) | 115f9581cbdd | [passed](evidence/tensor/blocked/proof.log) | 11.380 | 0.6343 |
| [reordered](evidence/tensor/reordered/kernel.h) | [.rows [1, 0], .reduce [4, 3], .tile 64 32, .panel, .registers 16, .vector, .pipeline](evidence/tensor/reordered/Proposal.lean) | 89dcc6d4375e | [passed](evidence/tensor/reordered/proof.log) | 21.868 | 0.6593 |

### distances

2026-12-30T17:55:21Z · [Load](evidence/distances/load.txt) · [Raw rows](evidence/distances/run.json) · [Frozen pair](evidence/distances/freeze.json) · [Oracle](distances/oracle.h)

| C source | Schedule | Executable | Proof | Seconds | Screening ms |
|---|---|---|---|---:|---:|
| [incumbent](evidence/distances/incumbent/kernel.h) | [scalar](evidence/distances/incumbent/Proposal.lean) | 6d0fa5c27187 | [passed](evidence/distances/incumbent/proof.log) | 3.638 | 0.9357 |
| [registers](evidence/distances/registers/kernel.h) | [.registers 2](evidence/distances/registers/Proposal.lean) | 99c603b441b3 | [passed](evidence/distances/registers/proof.log) | 5.097 | 0.8730 |
| [lanes](evidence/distances/lanes/kernel.h) | [.registers 4](evidence/distances/lanes/Proposal.lean) | ce4f2b971611 | [passed](evidence/distances/lanes/proof.log) | 5.314 | 0.7591 |
| [pipeline](evidence/distances/pipeline/kernel.h) | [.registers 4, .pipeline](evidence/distances/pipeline/Proposal.lean) | bc5d4bee22a3 | [passed](evidence/distances/pipeline/proof.log) | 7.641 | 1.2648 |
| [blocked](evidence/distances/blocked/kernel.h) | [.tile 64 32, .panel, .registers 16, .vector](evidence/distances/blocked/Proposal.lean) | bc53a8f24c51 | [passed](evidence/distances/blocked/proof.log) | 8.881 | 0.6488 |
| [combined](evidence/distances/combined/kernel.h) | [.tile 64 32, .panel, .registers 16, .vector, .pipeline](evidence/distances/combined/Proposal.lean) | 0d833c8cabbd | [passed](evidence/distances/combined/proof.log) | 14.200 | 0.6596 |

### stencil

2026-12-30T17:56:21Z · [Load](evidence/stencil/load.txt) · [Raw rows](evidence/stencil/run.json) · [Frozen pair](evidence/stencil/freeze.json) · [Oracle](stencil/oracle.h)

| C source | Schedule | Executable | Proof | Seconds | Screening ms |
|---|---|---|---|---:|---:|
| [incumbent](evidence/stencil/incumbent/kernel.h) | [scalar](evidence/stencil/incumbent/Proposal.lean) | 101a7eb4d83a | [passed](evidence/stencil/incumbent/proof.log) | 4.684 | 3.1216 |
| [registers](evidence/stencil/registers/kernel.h) | [.registers 4](evidence/stencil/registers/Proposal.lean) | 184414d24a2b | [passed](evidence/stencil/registers/proof.log) | 7.331 | 1.3957 |
| [lanes](evidence/stencil/lanes/kernel.h) | [.registers 8, .vector](evidence/stencil/lanes/Proposal.lean) | 7d7f638d85ba | [passed](evidence/stencil/lanes/proof.log) | 7.541 | 0.8230 |
| [pipeline](evidence/stencil/pipeline/kernel.h) | [.registers 8, .vector, .pipeline](evidence/stencil/pipeline/Proposal.lean) | bcf301a8390f | [passed](evidence/stencil/pipeline/proof.log) | 11.164 | 0.8349 |
| [blocked](evidence/stencil/blocked/kernel.h) | [.tile 64 32, .registers 16, .vector](evidence/stencil/blocked/Proposal.lean) | b6f93ef3cfcc | [passed](evidence/stencil/blocked/proof.log) | 9.544 | 0.7068 |
| [reordered](evidence/stencil/reordered/kernel.h) | [.rows [1, 0], .tile 64 32, .registers 16, .vector, .pipeline](evidence/stencil/reordered/Proposal.lean) | e1d482fd33bd | [passed](evidence/stencil/reordered/proof.log) | 17.326 | 0.8611 |
