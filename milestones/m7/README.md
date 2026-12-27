# CLean M7

M7 checks ownership and functional behavior for one dynamic buffer per object. The C files are the executable implementations. Each has Lean contracts and proofs beside it. The CLI constructs the typed program from the C source, and Lean checks the claim for that exact model. See RESULTS.md for scope, timings and negative examples.

## Run a native example

From the archive's top directory on x86-64 Linux, link the demonstration against the checked optimized stack and the production allocator.

```sh
gcc -std=c17 -O3 demo.c evidence/stack/unit.o evidence/stack/allocator.o -o demo
./demo
```

It pushes ten values, pops them in reverse order and calls destroy. The stack grows through capacities 4, 8 and 16. No Lean runtime, verifier or tracking library is linked. The stack and counter units each export a function called destroy. Link one unit at a time.

## Rebuild and verify

The reference system used Python 3.12.16, Debian Clang 19.1.7 (3+b1), Lean 4.24.0, GCC 14.2, GNU binutils 2.44, glibc 2.41 and x86-64 Linux. Install these tools separately. There are no third-party Python or Lean package dependencies. Use absolute paths to real compiler binaries. With elan, run `export LEAN="$(elan which lean)"` from this folder to select the pinned toolchain for jobs in temporary directories.

```sh
export CLANG="$(command -v clang-19)"
export LEAN="$(command -v lean)"
python3 -B clv.py verify projects/stack
python3 -B clv.py replay projects/stack --out evidence/stack
python3 -B check.py --full
```

For local compiler builds that differ from the recorded versions, use `python3 -B check.py --fresh`. This reruns the unit tests, verification and formal counterexamples, skipping comparisons to historical bytes. The default `check.py` does exact replay. The full mode also regenerates native stress, rejection and differential evidence and checks benchmark binaries, schedules and statistics. Timing itself is not repeated. Use `python3 -B bench/measure.py > local-timing.json` for new numbers. See bench/README.md.

To check compatibility with a separately extracted M6 archive, add `--m6 /path/to/C-Lean-M6` to check.py. It requires the same ten generated IR files, Lean sources and optimized objects as M6. The M7 archive itself includes two schema 1 examples, min and fill.

To inspect just the Lean development, pick a Checked.lean file. It embeds all semantics, generated code, contract, proof and wrapper theorems. The standalone run does not re-extract C. Run the CLI for that check.

```sh
"$LEAN" -t0 -DmaxHeartbeats=2400000 -DwarningAsError=true -Dlinter.unusedSimpArgs=false evidence/stack/Checked.lean
python3 -B tests/refute.py
```

## How to add an owner

1. Start with fixtures/probe. Its three extern declarations after the two includes select schema 2. They are a fixed ABI with counts in **words**. One anonymous typedef record contains one size_t pointer and size_t metadata. Exactly one record pointer is passed to each function. Additional scalar arguments and borrowed arrays are allowed. Each definition has a distinct contract comment. Exactly one single-record function has a label ending in `.destroy`. It cannot allocate.
2. Write C using decimal literals, size_t, bool results, initialized locals, if/else, while, checked arithmetic and indexed accesses. Keep the old owner live through allocation and copying. A successful cl_alloc yields a zero-filled block, and a failed call yields null. Test the fresh pointer against literal 0. A call can contain at most one allocation site, outside loops. Only a live fresh block can be installed, and that consumes the temporary. Assign 0 to a released owner field before returning when there is no replacement.
3. Set up Spec.lean with `def invariant (o : Obj) : Prop` and `theorem initial : invariant Obj.empty`. Each namespace `F_function` contains `def post (a t : Args) (permit : Bool) (r : R) : Prop`. R is Bool or Nat. State the complete effect on values, metadata, outputs and failure. The CLI generates Good from the invariant and the common validity requirements, plus valid argument constraints. Supplied scalar arguments range over all 64-bit words. Each borrowed buffer parameter must be initialized and nonempty.
4. Run `python3 -B clv.py emit DIR > Draft.lean` to see the types and model. The contract needs to be present for that draft to elaborate. Review the contract, then use `python3 -B clv.py lock DIR` to pin the entire spec, ABI layout, labels and signatures. A new lock cannot silently overwrite an old one. Preserve the lock independently of implementation edits.
5. Supply Proof.lean with `theorem proved : Claim` in each function namespace. The proof must handle all permitted states and either allocation outcome. Inspect projects/counters for straight-line growth and projects/loop for an inductive proof over an explicit copy loop. M7 requires a project proof for schema 2. It generates the history proof from the function proofs. Automatic tactic retry remains available for simple schema 1 units.
6. Run `python3 -B clv.py verify DIR --out NEW_DIR`. A successful heap bundle contains ir.json, obligations.json, Checked.lean, unit.o, allocator.o and receipt.json. The locations in obligations.json are a navigation aid. Check the receipt and replay on a separate clean checkout.

## What is checked

The independent IR validator checks bindings, definite assignment, admitted pointer operations, scalar types and control flow. Its Python interpreter tracks live generation IDs explicitly. In Lean the private heap has cumulative issue/release counters, an owner buffer, a temporary buffer slot and a dangling flag. A live owner's generation is the release count plus one. An empty buffer represents null. A pointer borrowed into a local carries the generation at binding. Loads check the current generation and extent. A released slot cannot be read or freed again. It can be cleared or replaced.

The generated Claim requires a terminating evaluation, Good final record and the client's postcondition for each valid input. Destroy additionally requires Drained. Project.lifetime quantifies over arbitrary finite lists of requests, including the allocation choice for each call. The record is threaded from Obj.empty. The external arguments in a request satisfy the generated allowed predicate. Each step includes an actual successful evaluation of its generated body and its postcondition, even when its C return value is false. The final explicit destroy must leave a valid empty heap and equal counts. Execution budget is an existential witness for termination. There is no fixed testing bound in this theorem.

## Reproduce the safety failures

The directory evidence/refutations contains intentionally faulty C. Do not link it into an application. The test generator re-extracts these programs, checks that their contracts still match, omits their original Proof.lean scripts, constructs concrete valid inputs and invokes Lean to prove the negation of each altered Claim. It also checks the independent interpreter's behavior. The stale alias, missing release and forced-failure cases are particularly instructive. The separate CLI mutation suite tests rejection and evidence integrity.

## Boundaries

The result assumes initialized, exclusive ownership, valid aligned and disjoint buffers, zero-initialized initial records and calls to destroy when finished. Borrowed outputs must be writable. The three allocator primitives are trusted contracts. The default implementation uses calloc, free and a guarded memcpy. Tracking is a separate test replacement. No external aliases into owned memory, raw address arithmetic, shared ownership, arbitrary C calls, nested heap graphs, realloc or concurrent access are covered.

Lean checks the generated model. The accepted C-to-model mapping, machine ABI, compiler, verifier tooling, runtime implementations and client Lean files must be trusted and reviewed. Use a sandbox for untrusted projects. The axiom allowlist and input filter are hygiene controls. The receipts are unsigned. A trusted external copy of the verifier pin and contract lock is necessary for tamper detection. The included hashes cannot independently establish the time of freezing.

The exact verifier authority SHA-256 for this run is `bab43bd2a792c58c13e7b10a63234873b8723714861f116644d215cfa4601269`. Check the distribution with `sha256sum -c SHA256SUMS`. The included checksum file is for integrity checking and has no independent signature.
