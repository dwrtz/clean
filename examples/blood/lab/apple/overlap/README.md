# Limiting simultaneous file opens on the M4

## Protocol fixed before screening

Start at `3c81102` on the Apple branch. Keep production as the baseline.
The [directory probes](probe.c) and [worker-count controls](widths.py)
use public data only. They have no vote. On the M4 the largest jump
in directory open time came with four file openers plus the producer.
The fastest four-workload control streamed batches with four workers.

Compare two new C implementations with a [checked claim rule](Claim.lean).
Both keep up to four workers including the producer, within the original
six-worker limit. Each reserves a job per other idle worker when possible.
[One](../stream/batch.patch) publishes up to four files at once and
[the other](../stream/direct.patch) offers each file immediately.
Both use [this change](claim.patch). The scanner, single-worker, count
and sorted paths stay fixed. No link-count priority.

Use the [existing process timer](../../../tune/loop.c), strict output
checks, original plan 3, Apple Clang -O3 and fresh processes with
drained pipes. After two warmups, run six alternating pairs per public
task for both versions against production. Choose the larger geometric
mean of the four median paired elapsed ratios. Break exact ties in
favor of batches. Reverify the selected private project with CLean,
require an identical executable, then run the [native tests](../stream/native.py)
and [worker controls](capacity.py).

[Freeze the pair](race.py) before drawing four new seeds from
[2⁶¹, 2⁶²), disjoint from the two earlier votes. Generate 1,536 files
per tree. Run 24 alternating pairs each on wide, nested, flat and
skewed trees. Use the [unchanged checked policy](../../../policy.c)
of at least 1.02× elapsed speedup, 1.00× CPU, 53/96 wins and 0.85×
worst paired median. Veto any regression in a paired or independent
wall median, missing evidence, proof or test failure. No retry on
these holdouts. A positive vote qualifies this pair for an M4 build
after native review. Blood suites and instrumented profiles remain
separate from the decision.
