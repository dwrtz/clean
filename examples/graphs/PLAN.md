# Apple Silicon graph transfer study

Commit the implementation, engine fingerprints and this plan before
adding the ten task directories. Development uses only the existing
squared-distance problem, a two-output centered-product graph and
synthetic verifier stress tests. Keep the older six-kernel proof-cost
comparison independent of this election.

## Transfer cases

Run the two development tasks first, followed by these ten applications
in order. Every transfer project supplies an independent Lean graph,
a simple instruction list, a scalar header for review, a separate C
oracle and its own shape suite. Freeze these before timing. The agent
gets graph information and the worker limit. It cannot read project
identifiers, timing rows, suite sizes or confirmation seeds to pick
schedules. Use the same search on all ten tasks.

1. `sharpen` applies a five-point image filter with clamped edges.
2. `resize` doubles horizontal resolution by linear interpolation.
3. `dense` evaluates a fully connected layer with bias and ReLU.
4. `softmax` subtracts a row maximum before exponentiation.
5. `layernorm` normalizes each row with an explicit variance offset.
6. `butterfly` computes one complex radix-two FFT stage from supplied twiddles.
7. `sparse` applies a CSR matrix to a batch of vectors.
8. `wave` advances a two-time-level wave stencil.
9. `composite` blends two scalar image planes with a coverage plane.
10. `stereo` transforms left and right audio blocks into mid and side signals.

## Decision rule

Run each experiment once on this M4 with two workers allowed, a
180-second budget and the default ranked policy. Take three samples via
`top -l 3 -s 1 -n 0` immediately before the run. Require at least 85%
idle on both intervals after the initial sample. Up to three preflight
attempts are allowed before measuring. Retain busy attempts. A busy
measurement is diagnostic and forces KEEP. No retries after a timing
decision. A source failure before measurement may be repaired by the
owner and must be disclosed.

Test native and ASan/UBSan builds against the oracle before screening.
Use identical bytes for every timed implementation on six balanced
screen samples per shape. Each source is timed on its own. The
incumbent is that project's scalar C compiled at the same -O3, strict
floating-point flags and native target as the candidates. Include every
stage, intermediate buffer, dispatch, packing, thread creation and join
inside the timed region. Exclude data generation, validation and proof.
Use the sum of three median batch durations as the cost.

Verify the incumbent first. Check challengers in ascending screen cost
until the first success. Rejecting the incumbent, exhausting the budget
or running out of verified challengers forces KEEP. Preserve skipped
candidates without proof receipts. The gap is fastest verified cost
divided by fastest test-passing cost minus one. Retain every failure.
Freeze the selected pair before generating any confirmation inputs.
Use 12 fresh paired trials per shape with balanced order. Require
at least 70% wins, 1.02× overall speedup, no median regression and a
quiet preflight. No second challenger after a loss. Report every shape,
including losses. A promotion selects one example header for this
target. The owner, older studies and application defaults stay unchanged.
