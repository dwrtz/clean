# C + Lean · byte-distance prototype

This is the first end-to-end experiment in the C + Lean design. Two ordinary C implementations compile to different sequences of x86-64 instructions. Both meet the same checked source-model theorem. The implementation uses Python for a short, inspectable driver, Clang for parsing and compilation, and Lean for the proof.

## What passed

- Lean 4.24.0 checked both generated theorems. Each includes equality to the mathematical absolute difference and safety of all evaluated signed intermediate values.
- Clang 19.1.7 compiled both at -O3. The harness tested each object on all 65,536 combinations of two bytes. The independent native oracle uses the identity |a-b| = a+b-2 min(a,b).
- All 20 regression checks passed in the original run. See evidence/regression.txt. The middle column names the expected stage, so a row marked PASS proof means the intended invalid program failed its proof.

## Reproduce

The tested platform was Linux x86-64 with a working system linker, C runtime, Python 3.12, Debian Clang 19.1.7 and Lean 4.24.0. No Python packages or Mathlib dependencies are required. The archive excludes toolchains. Put lean and clang-19 on PATH or set LEAN and CLANG to absolute executable paths. If you use elan, set ELAN_TOOLCHAIN from the included version file since child processes run in temporary directories.

~~~sh
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
python3 clv.py verify examples/difference.c
python3 clv.py verify examples/ordered.c
python3 -B regression.py
~~~

To retain a fresh run, select a new output directory.

~~~sh
python3 clv.py verify examples/difference.c --evidence my-run
python3 clv.py replay examples/difference.c --evidence my-run
lean -t0 -DwarningAsError=true my-run/Checked.lean
~~~

Replay re-extracts and rechecks the implementation. It compares the source, generated Lean module, driver, oracle, flags, recorded tool versions and compiled object digest. A different build of the same compiler may produce a distinct digest or version string. In that case use verify with a fresh evidence directory. The reports detect mismatches relative to the trusted local checkout and are unsigned.

To inspect the two original proofs independently with Lean alone, run these commands.

~~~sh
lean -t0 -DwarningAsError=true evidence/difference/Checked.lean
lean -t0 -DwarningAsError=true evidence/ordered/Checked.lean
~~~

Running Lean alone checks the supplied expression model. Use the driver to check that it matches the C source as well.

## Try a change

Copy examples/difference.c to a new file. Reverse the comparison from d < 0 to d > 0. A fresh verify now stops with unsolved goals. The pair (a,b) = (0,1) returns -1 instead of 1. To see an equivalent change, replace >= with > in examples/ordered.c. The two branches agree on equal inputs. This version still verifies. Both edits invalidate prior source evidence.

## Design

1. The exact leading contract marker selects a single fixed contract, Byte.distance. The C signature is int byte_distance(unsigned char, unsigned char).
2. Clang emits a typed JSON AST under the same target and optimization flags used for the native object. The translator checks the entire permitted body, resolves references by declaration identity, recognizes value-preserving byte promotions and emits a term from a fixed set of constructors. The C file cannot supply Lean code.
3. The driver combines lean/Model.lean and lean/Check.lean.in with that term. Inputs range over Fin 256. Mathematical integers model values. A separate predicate checks signed 32-bit bounds on evaluated operations and checks only the selected conditional branch. Lean's omega tactic proves the arithmetic. A failed tactic leaves an open goal, which by itself does not establish a bug.
4. The driver runs Lean with trust level zero and warnings treated as errors. It checks the printed axiom list against propext, Classical.choice and Quot.sound. It compiles and tests the native object only after the theorem passes. The oracle is in a separate translation unit and LTO is off.

## Limits

This prototype accepts a single pure expression function with at most one initialized int local. It handles signed addition, subtraction, unary minus, comparisons, ternary selection, int literals and a small set of value-preserving conversions. The profile excludes directives, additional comments, headers, general casts, calls, pointers, heap operations and loops. Unexpected syntax fails closed. It cannot yet prove a complete array loop or leak freedom.

The Lean theorem is about the extracted term under the included semantics. Clang, the hand-written translator, type and ABI assumptions, the semantics, the fixed contract, the checker and native code generation are trusted. The driver does not validate compiled instructions, audit arbitrary agent-written Lean, sign artifacts or isolate hostile programs. Use trusted fixtures or a separate disposable sandbox. This is a local experiment.

## Next experiment

Lift the byte lemma into a loop over two read-only spans, prove the running prefix sum and bound it by 255 times the prefix length. Prove that the guard licenses both reads and the unsigned index increment. Test empty inputs, overlapping inputs, accumulator narrowing and an off-by-one mutation. Then give a vectorized body the same public relation.
