# Protecting short literal counts on Apple Silicon

## Rules fixed before candidate timing

The incumbent is the compact five-byte CLI from `be28ad2`. The
[reference](../ShortSpec.lean), permitted spans, scalar suffix, older
NEON helpers, compiler plan and five-byte selector are unchanged.
The new [C proposal](pairwise.h) uses one 64-bit NEON reduction per
predicate in the one-to-four-byte loop. The [control](packed.h)
calls the two-half scanner. No assembly control is eligible.

* [Kernel](optimize.json) uses six screen rounds and 24 fresh pairs
  each for the four literal widths and a short four-byte tail case.
  Require the exact public proof and differential tests before
  freezing a challenger. Use the existing project optimizer's rule
  of at least 1.02× by sums of medians, 70% paired wins and no
  workload median slowdown.
* Rebuild that one finalist in a private CLI with plan 3-o3. Freeze
  both binaries, verified ledgers, proof receipts, generator and
  protocol before generating any CLI holdout. Start a fresh process
  with `--strict-fast -j1 -c`, drain its output and check it against
  rg. Use 32 alternating pairs per task with independent files
  and shuffled task order. Require the same thresholds on generated
  package rows for `l`, `li`, `lib` and `libc`.
* Protect the previous sparse, frequent and endpoint-collision
  `ERROR` scans. Each protected workload must avoid a median
  slowdown. Also require the eleventh smallest paired speed ratio
  out of 32 to be at least 1/1.03 for each. Under independent
  pairs this is a conservative one-sided 95% lower confidence
  bound on the population median. It vetoes noisy evidence even
  when the observed medians favor the challenger.
* Each veto or incomplete stage means KEEP. There is one vote per
  stage. No reranking or retry with confirmation inputs. The public
  Packages file, placement diagnostics and two Blood suites have
  no vote.
