# Bounded work sharing for numbered searches

## Decision rule fixed before screening

Start at Apple production `19ed55d`. Keep `-j1`, sorted searches and
counts on the original walker. For unsorted parallel numbered output,
compare the [bounded queue](queue.patch) with a directory-only version
of the same code. Use the original plan 3, six-worker limit, scanner,
file reader and output staging. No link-count priority in either trial.

Use [the existing process timer](../../../tune/loop.c), with two warmups
and balanced order in every comparison. Each invocation starts a new
strict cgrep and writes to a drained pipe. Compare complete sorted rows
including multiplicity with rg outside the timer. Screen on the public
compiler tree with `pub fn` and `VM_MAX_BYTES`, then on fixed flat and
skewed trees with `pub fn`. Select the higher geometric mean of the
four median paired elapsed ratios over six pairs each.

Verify the selected build and run adversarial scheduling and output
checks. Freeze the rebuilt executable and the incumbent before drawing
fresh seeds for four [new trees](trees.py). Run 24 pairs each for wide,
nested, flat and skewed trees. Require the [checked promotion policy](../../../policy.c)
of at least 1.02× geometric mean elapsed speedup, at least 1.00× CPU,
at least 53/96 wins and worst paired median at least 0.85×. Also veto
any individual wall median regression (paired or independent), incomplete evidence, proof or
test failure. A passing directory vote still requires review of the
unverified native scheduler and existing paths before shipping.
Do not use the confirmation trees for search or retry. Report the
two uncached Blood suites separately from this decision.
