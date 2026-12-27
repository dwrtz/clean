# C + Lean M4 · A vector optimizer with independent proof replay

Read **RESULTS.md** for the experiment and the decision for each finalist. Each search proposes annotated C, generates and checks proofs, tests the optimized objects, updates its proposals using measured results, then freezes one implementation for independent confirmation. The search is a local Python program. It needs no network service, model weights or API key.

## Try it

Use Linux x86-64 LP64 with Python 3.12, Clang 19 including its resource headers, GCC with ASan and UBSan runtimes, GNU binutils, and Lean 4.24.0 with Std. The archived results were built with Debian Clang 19.1.7 (3+b1), GCC 14.2.0-19 and glibc 2.41. Run from the extracted `clv4` directory. The two C paths export the same ABI. Select only one C implementation in a build.

```sh
clang-19 -O3 -std=c17 -Isrc baseline/vec.c src/allocator.c demo.c -o demo
./demo
```

The output is 99, 99, 99, 42, 7 on separate lines. To try the only finalist that passed the local policy use `selected/vec.c` in place of `baseline/vec.c`. The self-contained `selected/` folder also includes the header, allocator and demo. The file `evidence/03/freeze.json` holds its index. Never run the deliberately broken example under `negative/`.

If using elan, install the pinned toolchain first. Set `CLANG` and `LEAN` to absolute executable paths when the defaults `clang-19` and `lean` are unavailable. The checker invokes tools in temporary directories. Exporting the toolchain name keeps elan on the pinned version.

```sh
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
lean -t0 -DwarningAsError=true evidence/01/Finalist.lean
python3 -B m4.py search trial-04 --seed 409621
python3 -B m4.py replay trial-04
```

Each new search needs an unused output directory and a positive 32-bit seed. Replay reads the original samples. A new search uses a fresh holdout even when the search seed is repeated. The process pins one logical CPU for timing. Run searches serially.

### Reproduce the archived experiment

```sh
python3 -B overview.py
python3 -B regression.py
for run in 01 02 03
do
    python3 -B m4.py replay "evidence/$run"
done
```

The overview recomputes scores and decisions from recorded samples and checks receipts. Full replay also regenerates the search path, re-extracts the typed C, checks failed and repaired proof attempts, reruns both native suites and sanitizer builds, and compares rebuilt executable hashes. A fresh subprocess rechecks the finalist without importing the search cache. Historical elapsed time and peak memory are recorded observations protected by the local receipts. They are not estimates for a different machine.

Exact replay checks tool versions and executable bytes, including the linker output. A toolchain difference can invalidate the match even if the standalone Lean theorem checks. Run a new search for local results in that case. To replay an earlier calibration run, change to `calibration_runs` and run its own `python3 -B m4.py replay evidence/01` or substitute the other indices.

## How the search works

- **Fixed inputs.** `authority.json` lists digests of the trusted code, contract template, operational semantics, baseline, ABI, allocator, tests, policy and measurement harness. The controller checks the lock before starting and for each submission. `job.json` also binds tool versions, executable hashes, Python version and search seed. The baseline comes from the M3 loop implementation.
- **Proposals.** `generator.py` selects a copy strategy, a no-inline hint on reserve and a branch prediction hint on push. Each trial explores five initial candidates and extends the fastest size-eligible proposal with three single-step changes, using nearest remaining choices when its immediate neighbors are exhausted. The 40 possible configurations include the incumbent. Cutoff 0 means guarded bulk copy, 2⁶⁴−1 means the direct loop, and other cutoffs select bulk copying when the initialized length reaches that many words.
- **Isolation.** The submission directory accepts only one regular, unlinked file named `vec.c`. Typed recognition rejects extra declarations, changed calls and unsupported control flow. No candidate-supplied Python, Lean, policy, compiler flags, or build scripts run. Each build has a private temporary directory. The authority and review code are trusted local programs. This is not an OS security sandbox for hostile arbitrary code. Receipts are unsigned.
- **Proof generation.** `frontend.py` checks the full typed AST for this family and exports a small set of numeric and Boolean operands. `validator.py` creates the challenge from the trusted template and the extracted programs. The cached Core module is freshly checked once per search and hashed on every use. Additional proof attempts use the same statements. Candidate 1 deliberately starts with a weak index invariant. When Lean reports the missing capacity bound, the repair rule adds the length and capacity inequalities. The transcript records both proof identities and confirms that the native object is unchanged.
- **Rejection.** A separate negative control omits the release during reserve. Lean must reject the program before native execution. Unexpected proof, test or infrastructure failures stop the job without authorizing a change. A verified candidate over the text-size limit is recorded but ineligible. Each search is capped at eight alternatives, twelve search proof attempts, one repair and 300 seconds. The last quarter of the wall budget is reserved for final review. The standalone review is outside the attempt count and inside the wall budget.
- **Admission.** The selected pair is rebuilt from C in a fresh review process. The standalone proof checks reply equality, history equality, resource conservation through teardown, failure handling and the peak requested storage bound. The review independently recomputes screening scores and checks the freeze, proof and binary identities before drawing a holdout seed. The result records a local pass or a decision to retain. It does not deploy or overwrite the baseline.

## Evidence layout

| Relative path inside each run | Contents |
|---|---|
| `job.json`, `budget.json`, `run_stats.json` | Input identities, work counts, time checkpoints and peak child RSS |
| `base/`, `v1/` through `v8/` | Exact C, typed operands, axiom audit, proof attempts, native results and hashes |
| `negative/` | Missing-release source and failed proof diagnostic |
| `v*/samples.json` | Screening calibration trace and matched raw timings for eligible candidates |
| `freeze.json`, `Finalist.lean` | Selected index, immutable bindings and self-contained proof |
| `holdout.json`, `result.json` | Independent paired measurements, diagnostics, intervals and decision |
| `receipts.json` | Content digests for every other file in the run |

## Contract and caller obligations

Use `vec_init` only on an unowned header. Maintain exclusive ownership of its live buffer, avoid shallow copies and end any borrows before relocation or destruction. Give `vec_pop` a separate writable output. Call `vec_destroy` on every exit. A vector can be reused after destruction. Shrinking retains capacity and growing fills every newly exposed word. A full push starts at four words, then doubles unless doing so would overflow. Allocation failure preserves the vector and its owned resources. The model assumes a fresh aligned disjoint block or a null result, a correct release operation, and valid nonoverlapping `memcpy` semantics.

These assumptions and the restricted C mapping matter. The proof covers all finite valid histories for a single modeled owner. Clang, the Python recognizer, the translation into Lean, the interpretation of the two hints, native compilation, libc and the caller remain trusted. The axiom audit allows only standard Lean foundations. Disassembly and timing are empirical evidence. Neither verifies native compiler correctness. See RESULTS.md for host and benchmark limitations.

## Additional diagnostics

```sh
python3 -B codegen.py
python3 -B replay_all.py --jobs 3
```

The first command verifies both object hashes for search 03 and prints symbol sizes and disassembly. The second rebuilds all three final searches and the three earlier calibration runs, using parallel processes only for replay. The original timing runs were serial. The archived outputs are in `validation/`. The pilot directory contains the original analyzer and confirmation samples. The regression suite rechecks its statistics and rejection.
