# C + Lean · scalar loops and AVX2

This prototype verifies two C implementations of a sum of absolute differences (SAD) over byte spans. The same public theorem applies to a direct C loop, an explicit AVX2 implementation, and an improved AVX2 implementation that handles eight more bytes at a time before falling back to scalar code. Read the source in `src/` and the full generated Lean proof in `evidence/Checked.lean`.

**Decision.** Keep the eight-byte cleanup in the next experiment. It removed the 31-byte regression and preserved the large speedup at 4 KiB. The proof and measurement workflow works for these kernel shapes. A wider trial should test the cost of adding an unrelated algorithm and a different memory-access pattern.

## Results

Each speedup compares the scalar-source and SIMD implementations compiled with identical Clang flags. Each column used an independent randomized run on a shared, virtualized AMD EPYC 9V74. A value above 1 favors the explicit SIMD code. The two variants were each paired with the scalar-source baseline in their own runs. The table does not directly compare absolute times across runs.

| Case | Original, run 1 | Original, run 2 | Revised, run 1 | Revised, run 2 |
|---|---:|---:|---:|---:|
| 31 bytes | 0.979× | 0.966× | 1.569× | 1.621× |
| 32 bytes | 2.294× | 2.194× | 1.941× | 1.938× |
| 33 bytes | 1.715× | 1.723× | 1.749× | 1.763× |
| 4 KiB | 15.144× | 15.164× | 16.350× | 16.174× |
| 64 KiB | 8.261× | 7.913× | 8.461× | 7.589× |
| 1 MiB, repeated | 6.739× | 6.618× | 6.389× | 7.233× |
| 1 MiB, streaming | 2.279× | 2.271× | 2.136× | 2.347× |
| **Weighted speedup** | **2.764×** | **2.637×** | **2.277×** | **2.913×** |
| Weighted 95% bootstrap interval | 2.617–2.912× | 2.162–3.037× | 1.812–2.747× | 2.730–3.153× |
| Worst critical slowdown, upper limit | 1.047× | 1.065× | 0.695× | 0.670× |
| Clears local numerical thresholds | Yes | No | Yes | Yes |

**The 31-byte result changed the implementation.** A 32-byte main loop leaves all 31 bytes to the scalar tail. The original candidate missed the 1.05× slowdown limit in its second trial. The new loop handles groups of eight with 128-bit SAD on zero-padded registers, using eight-byte reads and the low output lane. A 31-byte input now takes three such steps and seven scalar iterations. At 32 bytes the full-vector path still wins over the baseline, though the relative speedup fell from about 2.2× to 1.94×.

Clang auto-vectorized the baseline. Disassembly shows that it widened byte groups, while the explicit kernel used VPSADBW. The revised kernel's text is 618 bytes, up from 554 for the original SIMD version and 298 for the scalar-source version. All three objects were byte-identical after erasing annotation comments while preserving line and column positions. There is no linked proof runtime.

**Interpretation.** These are local screening results. The worker was shared, with unobserved neighbor activity. In revised run 1, the weighted speedup changed by about 52% between halves, and 10 of 720 timed batches were shorter than the 10 ms target. In revised run 2, the half-to-half change was about −6%, and all batches met the target. Both runs are retained. Sampling intervals describe within-run variation and cannot correct systematic drift. No production workload, independent host or release action is implied. We did not measure a general cost of verification or establish that this is the fastest possible implementation.

## What Lean checked

For every pair of byte sequences and every integer length from 0 through 4,294,967,295, both extracted bodies return exactly

$$
\sum_{j=0}^{n-1} |a_j-b_j|.
$$

The result fits in 64 bits. The maximum is 1,095,216,660,225. Inputs must be readable and initialized over the first n bytes for the duration of the call. They may have arbitrary byte alignment and can overlap. Empty inputs may be null because the modeled and accepted control flows never form an input address or load a byte when n is zero.

- **M1.** The scalar invariant equates the running sum with a mathematical prefix. The proof covers the signed subtraction and negation, the lossless unsigned conversion, the index increment, the sum bound and termination. The byte-expression theorem uses the M0 model.
- **M2.** The 32-byte operation forms four consecutive eight-byte sums, each at most 2,040. The proof establishes that their index sets cover the chunk by joining adjacent sums. It preserves the invariant on the sum of all lanes and uses nonnegativity to bound each lane. A separate proof checks the actual extracted reduction order for every possible lane tuple. Both the optional eight-byte loop and the final scalar tail preserve the same prefix invariant.
- **Safety.** The checked interpreter returns none on insufficient fuel, an invalid read window, unsafe modeled signed arithmetic or a wrapping index or accumulation. The theorem requires some exact result. A proof only about executions that happen to return would be weaker. Each loop has an n+1 iteration budget, a proof device that generates no runtime counter. The C bodies admit no input writes or allocations.
- **Equivalence.** The generated file contains Sad.scalar_checked, Sad.avx2_checked and Sad.same_result. Their reported axiom closures contain only propext, Classical.choice and Quot.sound. A further checked witness demonstrates why a 32-bit guard using i+32 can wrap at the final 31 bytes.

## Trust and limitations

This is a specialized C-to-Lean translator. Clang's typed AST must match one of the admitted control structures. The frontend checks loads, reference identities, copy widths, exact intrinsic names and signatures, reduction shape, variable types, returns and the absence of additional statements. It extracts the scalar arithmetic, loop guard, starting index, strides, vector limits and reduction order. Lean proves the resulting instances of reusable loop theorems. The single annotation selects a fixed contract. The verifier does not infer arbitrary invariants or support general C.

The spans are modeled as abstract immutable sequences with bounds checks. The caller supplies valid storage. Arbitrary deallocation, races, object provenance, pointer-to-integer casts and allocation failures are outside this model. Fixed-width copies and intrinsics are modeled by their specified lane behavior on a little-endian x86-64 target. The interface between C and this mathematical semantics, the frontend and headers, compiler, linker, hardware and Lean kernel remain trusted. No instruction-level verification, independent proof checker, private holdout service or secure build sandbox is provided. Reports are unsigned. Run trusted code or use an isolated workspace.

## Reproduce

The reference environment used Linux x86-64 with OS-enabled AVX2, Debian Clang 19.1.7 and its builtin headers, Lean 4.24.0, Python 3.12, GCC 14.2.0, glibc and GNU binutils. GCC compiles the harnesses and links the already-built Clang objects. The Python scripts use the standard library and Lean imports Std. Toolchains are excluded. Commands run from the extracted directory. If needed, set CLANG and LEAN to absolute executable paths.

~~~sh
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
python3 -B check.py verify
python3 -B regression.py
bash tests/sanitize.sh
~~~

To check the generated theorem alone, only Lean is needed.

~~~sh
lean -t0 -DwarningAsError=true evidence/Checked.lean
lean -t0 -DwarningAsError=true evidence/original/Checked.lean
~~~

To re-extract the C, replay the proof, rebuild the objects, rerun the native oracle, compare evidence digests and recalculate all four statistical summaries, run both commands.

~~~sh
python3 -B check.py replay
python3 -B check.py replay --src original --evidence evidence/original
~~~

Replay intentionally fails on differences in the input manifest, including toolchain details and executable bytes. For a different toolchain build, create fresh evidence instead. Use new, nonexistent output directories.

~~~sh
python3 -B check.py verify --out my-check
python3 -B check.py benchmark --out my-trial
python3 -B check.py benchmark --src original --out my-original-trial
~~~

To recalculate one supplied summary without compiling C, use Python 3.12 and the recorded CSV.

~~~sh
python3 -B bench/run.py --replay evidence/timing_repeat
~~~

## How to inspect or extend it

| File or directory | Purpose |
|---|---|
| src/ | Scalar and revised AVX2 C sources |
| original/ | Identical scalar baseline and original AVX2 implementation |
| clv.py, frontend.py | Typed expression lowering, source checks and loop recognition |
| lean/Byte.lean, lean/Loops.lean | Model and reusable proofs, concatenated by the driver |
| lean/Checks.lean.in | Checked theorem template over generated program terms |
| check.py | Builds a fresh theorem, checks axioms, compiles and tests, compares object identity and binds timings to the same objects |
| tests/native.c | Independent oracle, overlap, alignment, guard pages, extreme values and sums above 32 bits |
| tests/sanitize.sh | Separate AddressSanitizer and UndefinedBehaviorSanitizer builds, with leak scanning disabled |
| regression.py | Positive and negative controls, including stale evidence and proof shortcuts |
| bench/ | Timing harness, randomized controller, statistics and replay |
| evidence/ | Revised program, measurements, hashes, test records and standalone generated Lean module |
| evidence/original/ | Original program proofs and first two timing runs, rebound to the identical object digests after the model gained the optional cleanup rule |

To try an equivalent edit, copy src to a new directory, exchange the first two lane indices in the reduction, and run check.py verify with --src pointing at that directory. Then duplicate one lane instead. The reduction theorem must fail. A malformed intrinsic or an unsupported guard fails extraction earlier. A failed proof alone does not establish a reachable bug.

## Benchmark protocol

The kernels use Clang C17 with -O3, -mavx2, no LTO and the same freestanding flags used for extraction. Both objects are linked into the same harness. Each trial pins a worker, calibrates per-arm repetitions, warms up for five blocks and records 30 paired blocks with balanced order. Each block covers five strata and seven fixed sizes. A checksum and independent oracle protect against dead-code elimination and incorrect outputs. The runner checks OS-enabled AVX2 before executing either object. No runtime dispatch cost is included.

A workload call draws from tiny (25%), short (30%), block (30%), large (14%) and streaming (1%). Streaming rotates through 128 MiB of input. The score divides mean weighted scalar time by mean weighted SIMD time. Large and streaming jobs account for most elapsed time. Fixed sizes are separate probes. The analysis resamples 10,000 whole paired blocks. The numerical screen requires a weighted speedup lower limit above 1.02, upper limit on the worst critical slowdown at most 1.05, and code size of at most 4,096 bytes per kernel. Critical cases are the tiny and streaming strata plus 31, 32, 33 and 4,096 bytes. We kept every run, including the missed guard.

The driver binds each timing record to the Clang objects by SHA-256. Each timing directory retains raw samples, disassembly, randomized seeds, CPU information, compiler flags, checksums and derived statistics. Source-level proof reuse under the expanded model was checked by regenerating both original terms, replaying the proof and comparing the rebuilt binaries with the original timing manifests.
