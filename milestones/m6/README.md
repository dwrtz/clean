# CLean M6

Write a normal C function with a contract identifier. State its behavior in Lean. The verifier generates the program semantics from the C body, then asks Lean to check a proof against *that* program. Clang compiles the same translation unit to an ordinary ELF object. See RESULTS.md for measurements and limits.

## First run

Start in this directory. The reference system was x86-64 Linux with Python 3.12.16, Debian Clang 19.1.7 (3+b1), Lean 4.24.0, GCC 14.2.0 and GNU binutils 2.44. The Python code uses the standard library. Lean uses Std without mathlib. Exact replay also compares compiler versions and object bytes. The sanitizer tests need GCC's ASan and UBSan libraries. The toolchain is external to this archive.

Use the real binaries on PATH or set CLANG and LEAN to absolute paths. With elan, resolve the toolchain binary from this directory before running Python. The CLI runs the compiler and Lean in temporary directories.

```sh
export CLANG="$(command -v clang-19)"
# With elan, use export LEAN="$(elan which lean)" instead.
export LEAN="$(command -v lean)"
python3 -B clv.py verify projects/bag
python3 -B clv.py replay projects/bag --out evidence/bag
python3 -B check.py
```

If the compiler build differs, use `python3 -B check.py --fresh` to check all projects without comparing archived objects and diagnostics. A failed exact replay can indicate differing versions. Inspect the mismatch before trusting the local build.

To check just one standalone proof, run the following command with Lean 4.24.0. This checks the embedded model and theorem. It skips extracting the C again.

```sh
"$LEAN" -t0 -DwarningAsError=true -Dlinter.unusedSimpArgs=false evidence/bag/Checked.lean
```

For the complete exercise, run `python3 -B check.py --full`. It reruns the frontend and IR tests, each evidence replay, the seven-cutoff sweep, negative controls, the sanitizer stress test and four-way comparisons. No benchmark has to match another machine's timing. To rerun the timing experiments separately, use these commands.

```sh
python3 -B bench/measure.py > cursor-local.json
python3 -B bench/measure.py --search > search-local.json
python3 -B bench/holdout.py > cutoff8-local.json
python3 -B bench/holdout.py --confirm > confirmation-local.json
```

## A five-minute experiment

Change the dispatch threshold in a temporary copy and keep the same contract and proof. The verification output directory must be new.

```sh
d="$(mktemp -d)"
cp -R projects/hybrid "$d/search"
sed -i 's/n <= 8/n <= 48/' "$d/search/unit.c"
python3 -B clv.py verify "$d/search" --out "$d/checked"
cmp "$d/search/Proof.lean" projects/hybrid/Proof.lean
objdump -d "$d/checked/unit.o"
```

Now try `sed -i 's/keys\[mid\] < x/keys[mid] <= x/' "$d/search/unit.c"` and repeat verification with a fresh output path. On duplicate keys the binary branch can skip the first match. The proof fails. A proof failure means the submitted evidence did not establish the claim. A changed program can also be correct and simply require a different proof.

## Implement a new project

1. Create a directory containing `unit.c` and an initially empty `Spec.lean`. Follow the two header lines and comment syntax in `fixtures/min/unit.c`. Every exported definition has a distinct contract ID. The frontend accepts a single translation unit with one or more functions.
2. Inspect the generated declarations with `python3 -B clv.py emit DIR > Draft.lean`. The draft is incomplete until the preconditions and postconditions exist. The CLI inserts both client files inside the namespace `Project`. Within `namespace F_functionName`, parameter fields are `p_name`, record fields are `f_name`, and locals are `v_name`. The generated State holds the argument state in field `a`. The buffer model has fields `size` and `data`.
3. Define `pre : Args → Prop` and `post : Args → Args → R → Prop` for each function, where R is Nat or Bool. The post arguments are the initial state, final state, and return value. Specify untouched memory and failure effects explicitly. Add `theorem witness : ∃ a : Args, valid a ∧ pre a`. This rules out an empty input domain. Review the actual contract for omissions and overly strong assumptions.
4. Run `python3 -B clv.py lock DIR` to bind the contract file, record layout, function names, parameter names and types, return types and labels. Keep this lock under independent review. The command refuses to replace an existing lock. A contract revision needs a deliberate new lock.
5. Run `python3 -B clv.py verify DIR`. With no Proof.lean the CLI attempts simplification and, on an unsolved goal, a branch split with arithmetic automation. For nontrivial functions supply `Proof.lean` defining `theorem proved : Claim` per function. Use `fixtures/fill` for an invariant and decreasing measure, `projects/bag` for multiset reasoning, and `projects/hybrid` for composing two loops. Rerun emit to see the exact proof context.
6. Use `python3 -B clv.py verify DIR --out NEW_DIR` for the successful bundle. The program bytes, IR, proof source, tools, lock and checked object are tied together by the receipt. Use `replay` on a clean checkout to reconstruct all five files and require byte identity. Keep the verifier pin independently from the project.

## What the verifier accepts

- LP64 C17, single-threaded, ASCII, at most 64 KiB per file. The first two includes are stddef.h and stdbool.h. All other preprocessing and general comments are outside the profile.
- Decimal integer literals, size_t scalar inputs and locals, bool or size_t returns, typed array accesses through size_t pointers, and one optional anonymous typedef struct with size_t scalars and buffer pointers. A record argument is a pointer to that type. No pointer arithmetic, pointer replacement or aliasing. The caller supplies live, aligned, initialized, nonoverlapping objects and buffers of the modeled lengths. Mutable buffers must be writable. A logical empty buffer requires no access.
- Initialized declarations, simple assignments, if/else, early returns, while, unsigned arithmetic, comparisons and short-circuit Boolean operators. Shadowing, casts outside the admitted implicit conversions, unmodeled calls, allocation, deallocation, globals, signed arithmetic, intrinsics and concurrency are excluded. The checker deliberately rejects unsigned wrap.
- `core/frontend.py` reads the typed Clang JSON AST. `core/ir.py` independently validates and executes the resulting JSON. `core/emit.py` emits typed Lean expressions and commands using `core/Semantics.lean`. The same C body compiles with Clang at -O3 without LTO. The native path links no Lean runtime or inserted proof checks.
- Each generated Claim quantifies over all valid inputs satisfying pre. It requires some finite loop budget yielding a return and the specified postcondition. The outer failure result covers failed arithmetic or memory checks and insufficient loop budget. The inner optional result distinguishes normal continuation from an early return. Sequential commands reuse their budget. The loop theorem uses a natural-valued decreasing measure. The location inventory maps checks to source bytes. Lean proves whole-function claims rather than treating location counts as theorem counts.

## Trust and evidence

Do not run untrusted Lean or C projects outside an appropriate sandbox. Client Lean files are executable inputs. The token filter and axiom audit are hygiene checks. Review the specification and the generated theorem statements independently. The approved names are propext, Classical.choice and Quot.sound. The wrapper checks both the claim and its inhabited-domain witness. A rejected attempt may show temporary errors or sorryAx in a diagnostic. Only the final accepted closure is evidence.

The extraction, lowering, object compiler, their runtime environments and the relation between this restricted model and actual C remain trusted. The independent IR checker validates syntax, types and assignment, with differential tests for additional confidence. Hashes detect changes relative to a trusted copy. The manifest carries no external signature, and replacing the entire verifier plus its expected pin would defeat local comparison. The bundled snapshot comparison records the experiment. It cannot independently timestamp the freeze. The actual authority SHA-256 is `46efbc6e6fda0ed20a90460326f2bd5454c64fc7ea2ef2479d8efc1bc8ad4f36`.

Each evidence subdirectory contains ir.json, obligations.json, Checked.lean, unit.o and receipt.json. Separate JSON files under evidence contain test results and raw timings. The objects for alternative versions export the same symbols. Link one implementation per function. The measured programs and their proposed thresholds are examples, with no workload-independent optimization guarantee.
