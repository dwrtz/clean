# Evaluation plan for the loop scheduler

Use the scan search from commit `5d810bd`. The matrix extension below
shares the runner and leaves the scan schedules unchanged. Freeze both
before running the four comparisons. Use the three existing
[transfer projects](../transfer) as known workloads. Only generated data
is fresh. The scan experiments measure
changes to a previously selected NEON loop. They exclude scalar controls,
CLI startup, I/O, the development fixture and the Blood score.

* Require exact equality to the promoted one-vector headers for
  [words](../transfer/evidence/words/shared/kernel.h),
  [luma](../transfer/evidence/luma/shared/kernel.h) and
  [lags](../transfer/evidence/lags/synthesized/kernel.h).
  Leave the owners, independent oracles, input families, native harness
  and decision rule unchanged.
* Run once per project, in that order, on the Apple M4. Use a 240 s budget
  per project. Stop other builds and check aggregate CPU load before
  starting each run. Require at least 85% idle in each of the last two
  samples from `top -l 3 -s 1 -n 0`. This is a preflight check only.
* Use the default six schedules without project-specific choices. The
  graph determines whether the two wider alternatives must preserve
  history. Compile each candidate separately under identical flags.
  Require native and sanitizer tests before timing. Group equal
  executable hashes by first occurrence. Keep separate proof obligations
  for every tested source.
* Screen on six fresh inputs per task with rotating order. Prove all
  test-passing candidates. Freeze the verified challenger with the
  lowest sum of task medians even if the incumbent screens faster.
  The verifier gap uses this same sum for the fastest verified and
  fastest test-passing binary including the incumbent.
* Generate confirmation inputs only after the freeze. Compare the
  two artifacts on twelve new pairs per task with alternating order
  within each pair of rounds. Require an aggregate ratio of at least
  1.02×, at least 70% paired wins, and no slower task median. Keep the
  incumbent for failed, incomplete or inconclusive comparisons. Record
  all outcomes including regressions. No retries based on performance.

A promotion chooses a header for that example on this target. It leaves
the archived inputs and the production applications unchanged.

## Separate matrix comparison

After the scans, apply the same rules, preflight and budget to the
[matrix product](product/Goal.lean). Use all six loop orders against the
canonical `ijk` reference. Keep the three shapes fixed for both phases.
Use independent uniform input bytes for screening. Generate new inputs
with higher probabilities of zeros and saturation for confirmation.
Time `1 + floor(8388608 / (rows × cols × inner))` calls per batch.
The measured work includes zeroing each product and excludes generation,
allocation and validation. The matrix result stands alone.

## Busy-host fallback

The word-count run cleared the preflight. After it finished, repeated
luma preflights failed with no other build in progress. Before collecting
any samples for the other three projects, add a diagnostic fallback.
After waiting for a quiet window, retain the three CPU samples for each
run. If either interval misses 85%, measure once for diagnostics only.
The same schedules, input generators, pairing and budget still apply.
Even if the timing rule in `run.json` passes, the deployment decision
in `decision.json` must be KEEP. Never replace these runs with retries.
