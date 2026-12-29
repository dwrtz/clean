# Adaptive five-byte counts on Apple Silicon

## Rules fixed before confirmation

The engineer's [five-byte domain](../FiveSpec.lean), byte reference,
line semantics and storage assumptions are unchanged. The starting Apple
build is `7f595fd`. It calls the general candidate visitor for five bytes.
The previous [unfiltered scan](../five_neon.h) is a separately verified
kernel control. No five-byte trial has shipped on this branch.

* Use the [project policy](optimize.json) and the same optimizer on
  Apple Silicon. Screen four C selectors and the direct control on
  sparse, dense, endpoint-collision and tail workloads, a sparse-to-dense
  transition and moderately frequent hits. Use five rounds, rank the
  verified proposals by the sum of medians and freeze one challenger.
* Confirm against the unfiltered loop with 16 new pairs per workload.
  Require a ratio of summed medians of at least 1.02, at least 70% wins
  and no workload median regression. Report the gap between the fastest
  verified and fastest test-passing implementation on the screen.
* Compare the same challenger in the actual CLI against production, even
  if the kernel vote vetoes shipping. Use fresh files from the prior
  [process generator](../five/confirm.py), with 12 alternating pairs
  each of sparse, frequent and endpoint-collision logs. Run fresh
  processes with `--strict-fast -j1 -c ERROR`, drained pipes and exact
  rg parity. Apply the same three thresholds. Both votes must pass.
  A failed proof, incomplete evidence or either KEEP retains production.
  Do not search or retune on either confirmation.
* Keep original Blood tasks outside both votes. No Linux AVX timings
  contribute to the native arm64 measurements.
