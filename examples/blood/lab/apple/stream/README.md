# Streaming file jobs on Apple Silicon

## Protocol before the new screen

Start from Apple production `b4baefc`. Preserve the six-worker limit and
the single-worker, sorted and count paths. Run one depth-first producer
and publish only file jobs, retaining a bounded set of parent descriptors.
Compare [batches of four](batch.patch) with [immediate publication](direct.patch).
Both use [the same C queue arithmetic](slots.c). The prior [shared
directory queue](../workers/README.md) is an additional control. It
already lost its own vote and is ineligible for this one.

Use the [same timer](../../../tune/loop.c) and [workload definitions](../workers/trees.py).
Start a new process in strict mode each time. Drain the pipe and check
every output against sorted rg lines including duplicates. After two
warmups, screen each variant against production over six alternating
pairs per public workload. Select the new implementation with the
largest geometric mean of four median paired elapsed ratios.

Pass the full CLean project and the native stress tests. Require
identical screen and proof builds. Freeze that pair once, then draw
fresh seeds from [2⁶², 2⁶³), disjoint from the previous experiment.
Generate four 1,536-file trees. Keep the [same promotion rule](../../../policy.c)
and individual regression veto. Require at least 1.02× elapsed, 1.00×
CPU, 53/96 wins and 0.85× worst paired median. Also require every
individual paired and independent wall median to hold or improve.
A failed test, incomplete evidence or failed proof keeps production.
A positive vote requires native review before installation. Public
Blood comparisons and phase measurements have no vote.
