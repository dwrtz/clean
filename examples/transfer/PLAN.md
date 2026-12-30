# Transfer evaluations

The machine was frozen at `2ee8bffdb209afe19d8ae4517c846a4095490f5a`.
The agent, verifier, C renderer, proof rules and scoring code must remain
unchanged. See the [protocol](../../toolchain/Scans.md#transfer-protocol).
These two ports were written afterward and have no application-specific
optimization hooks. In each case the starting C already does one pass.
Supply the corresponding `control.h` as the test-only candidate. Use a
240 second budget per project, native Apple Silicon, fresh processes,
and at least 85% CPU idle on both preflight samples after the first.
Run once per project and retain the result regardless of the vote.

* **words** counts LFs and nonempty runs of non-whitespace bytes, including
  an unterminated last word. Use the C locale. The scalar counts starts,
  the oracle counts ends and the control uses unsigned arithmetic.
* **luma** computes min, max, sum and out-of-range count for 8-bit luma
  buffers. For neutral chroma, these give YMIN, YMAX, YAVG and BRNG of
  FFmpeg's signalstats filter after dividing the last two totals by the
  nonzero pixel count. An empty buffer returns (255,0,0,0). The oracle
  uses a histogram and the control uses a single unsigned comparison.

Check both ports against installed commands with
`python3 -B examples/transfer/check_external.py` before collecting results.
The external checks use their own inputs and do not reveal timing data.
The timings are for ported C functions, excluding the external executables
and file I/O. Screening reports the control comparison. Confirmation
compares only the chosen verified implementation to the original scalar.
The primary criterion is the frozen promotion rule, with 2× reported
separately. Keep all original project files and controls intact.
