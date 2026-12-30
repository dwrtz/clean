# Transfer test for numerical kernels

Freeze the checker, C emitter, candidate generation, compiler options,
native harness, sample generator and scoring before adding transfer cases.
The matrix product is the development case. Its accumulator is uint32_t
under a maximum of 65,536 terms. Do not mix these results with the older
uint64_t product experiment. The new baselines are the independently
specified scalar C functions compiled at -O3 for the same machine.

After the freeze add five independent owners. Use a valid 2D convolution,
a binary32 FIR filter, a higher-rank tensor contraction, all pairs of
squared distances, and a binary32 3D stencil. Each must use the same
unmodified optimizer through its canonical scalar input, independent goal,
storage layout, test oracle and suite. Use the default search on every
project. The search receives the scalar graph alone. It cannot use the
project name, measured inputs or confirmation seeds to choose plans.

Run the development case and then each transfer case in the stated order.
Give each run a budget of 360 seconds including proof work. Record three
CPU samples from `top -l 3 -s 1 -n 0` before starting. Require both
intervals after the initial sample to be at least 85% idle. Allow up to
three preflight checks per project. If busy, take measurements once for
diagnostics and keep the incumbent. Preserve failed attempts. Do not
repeat a comparison based on its result.

The harness checks edge cases, random shapes, padding, and the largest
allowed reduction length in native and sanitizer builds. Time all
test-passing distinct binaries on six screening samples per shape.
Verify every tested source with a separate receipt. Freeze one verified
challenger by sum of shape medians before drawing twelve fresh paired
samples per shape. Timing includes output initialization, packing,
boundary handling, and computation. It excludes allocation, generation,
proofs and validation. Both arms receive identical input bytes.
Require no median regression, at least 1.02× aggregate speedup and
at least 70% wins in addition to the preflight. The result chooses a
header for this example without rewriting any owner files.

Report the verification gap on screening data using the same sum of
shape medians for the fastest verified and fastest test-passing binaries.
Include decisions, proof costs, paired rows and all tested sources.
The host is Apple Silicon. No AVX support or linked code proof is assumed.
