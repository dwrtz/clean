# Verifying the CLean compiler

CLean uses the public [project verifier](Projects.md) on its own implementation. The release check combines two kinds of evidence. Lean proves properties of the checked C units and operational models. The native bootstrap checks the files and compares two builds. A complete memory-safety or correctness proof for the host executable remains open.

## Reproduce it

Run these commands from the repository root on x86-64 Linux with the [build dependencies](README.md#compiler-selection). Choose a new directory for a project run.

```sh
make
./build/clean verify toolchain/self.clean build/self-review
make self-test
make self-host-test
```

The standalone run produces three checked C units and seven Lean modules. Inspect `build/self-review/verified` for completion and the individual logs for the declarations and axiom reports. A failed run leaves diagnostics and no completion receipt.

The [bootstrap](bootstrap.c) adds the arena and parser profile checks, a final proof over the staged files, linking and a second generation. Replay the release check against the installed evidence with the following command.

```sh
LEAN_PATH=build/current/verify:build/current lean -j2 -s65536 -DwarningAsError=true build/current/Release.lean
```

A replay reads the saved inputs. Rebuild to check a checkout after editing it. The evidence is intended for trusted local builds. A directory received from someone else can contain executable Lean code.

## Which claims are checked?

| Implementation | Proof and scope |
| --- | --- |
| [Twelve scalar functions](checked.c) | The [independent interface](SelfProof.lean) requires all twelve [contracts](Contracts.lean) at fixed types. [C17 scalar semantics](CScalar.md) cover the supported unsigned ranks, comparison results, usual conversions, return values and definedness of every subexpression. |
| [Cursor](cursor.h), [parser](parser.h) and [arena](arena.h) | [Parser proofs](NativeParse.md) establish progress, expression grammar and storage bounds under the profiles. On the actual scalar source, the scanner and file parser replay must yield the independently checked tokens, byte markers, parameters and syntax trees. |
| [Scalar emitter](frontend.c) | [Visitor proofs](Visitor.md) derive C, Lean, prefix trace and proposed term for each arena expression and assemble the whole file. Shortening any stream invalidates acceptance. |
| [Audit name copy](bytes.h) | The [loop contract](Bytes.lean) and `Self.reserve` compose capacity checking with a copy including the NUL. They prove no slot-count wrap, all selected bytes copied, and preservation outside the destination prefix. The caller supplies disjoint live buffers. |
| [Audit policy](policy.h) | The [procedure proof](Policy.lean) covers termination, indexed loads and stores, the error flag and unchanged cells. With three initially clear flags, the procedure accepts exactly known, distinct IDs. `Self.isolation` lifts its effect to a borrowed region. |
| [Report reader](audit.h) | The [transcript proof](AuditProof.lean) connects modeled delimiter handling, token encoding and the procedure to a grammar for complete ordered Lean reports. It checks final newlines, name order and the absence of trailing output. |
| [File operations](streams.h) | The [stream proof](StreamProof.lean) uses a trace of bounded reads and writes. Accepted traces transfer identical bytes, finish at EOF and have successful closes. Nonfinal chunks are 8192 bytes. The proof assumes accurate byte counts, written prefixes and error indicators. |
| [Installation](install.h) | The [publication proof](InstallProof.lean) covers every prefix of the rename and handoff sequence, including failed selection and failed rollback. Existing generations remain resolvable. |

[The release statement](Seal.lean) is separate from the [project recipe](self.clean). The bootstrap reads the actual staging files again. The scalar snapshot, both traces, generated C and Lean, buffer and procedure inputs, generated headers, frontend, parser, cursor, arena, report reader, stream routines and installation sequence must agree with the proof modules. The bootstrap audits the release and its supporting theorems. The three allowed Lean axioms are `propext`, `Classical.choice` and `Quot.sound`.

## From source to instructions

```sh
./build/clean bootstrap --machine
make self-test
make self-host-test
```

This opt-in path uses GCC. In each generation it checks the linked bytes of all twelve scalar functions, the outlined copy loop and the outlined [policy procedure](PolicyMachine.lean). The policy includes its helper. On GCC 14.2 these 14 symbols total 673 bytes. See [machine checks](Machine.md) for the execution models and target assumptions. The ordinary FTLC bootstrap compares listings and linked binaries. Use `make bootstrap` to return to that profile.

The [negative tests](tests/self-project.sh) weaken a scalar contract to reflexivity, alter the staged policy header and introduce a possible out-of-bounds index. In the machine profile they change the upper bound in a decoded comparison too. The [emitter tests](tests/self.sh) also substitute faulty frontends and alter individual certificate fields. The [stream](tests/streams.c), [audit](tests/audit.c) and [installation](tests/install.c) harnesses exercise the corresponding native code with malformed reports and injected failures.

## Trace the verifier's own resource lifetimes

```sh
sh toolchain/tests/resources.sh
```

The optional [recorder](tests/resources.c) builds a GCC-instrumented copy of the native driver with GNU link wrapping, then runs `verify toolchain/self.clean`. It tracks the process's explicit heap and stream acquisitions, including allocating `realpath` calls, temporary files and the heap buffer transferred by closing a memory stream. Each live resource has a unique slot. The recorder fails if all 26 slots are live, a release uses the wrong operation or the successful command returns with live entries.

The public verifier then checks the [lifetime proof](tests/Lifetime.lean) on the recorded events. At every prefix, occupied slots have unique owners. Every slot live at a cut has a corresponding release in the suffix. The final set is empty. The script also checks that a leak, an unowned release and a duplicate acquisition fail verification.

This result covers one successful command and the instrumented operations. It assumes faithful event recording and excludes libc internals, raw descriptors, child processes, paths taken on errors and memory accesses through stale pointers. A general leak-freedom proof would require source-level obligations covering all of those ownership transfers.

## Publication and trust

Each build takes a private source snapshot and uses fresh checker modules. The two generations must agree byte for byte in both directory traversals. The second generation becomes a new directory under `build/`. A rename selects it through `build/current`. The public `build/clean` link follows `current/clean`. A running process resolves its own sibling `verify/` via `/proc/self/exe`. Prior generations are retained so an in-flight process can finish. Remove old generations only when no process is using them.

The model assumes a single trusted installer, a fresh generation path, immutable previous generations and POSIX rename semantics. It covers the stable executable alias once installed. A first-time handoff failure can leave a complete selected directory with no executable alias. The guarantee excludes crash durability, unrelated reads through multiple convenience links, legacy seeds and explicit checker overrides.

The eight host translation units still include unverified C. Exact source templates detect drift and give the reviewed code a specified operational interpretation. Their correspondence with arbitrary native C executions remains an assumption. In particular, the project runner, binder, parser implementations for non-scalar units, orchestration, ELF reader and general allocation, I/O and failure paths need further source-level refinement. The Lean installation, elaboration of trusted proofs, build tools, runtime, ABI, operating system and hardware assumptions remain part of the trust boundary.

The [SPSC ordering proof](ReleaseAcquire.md) and [numerical error bounds](Rounding.md) extend the public verifier to additional applications. Their hypotheses apply to the stated execution graphs and finite binary32 operations. General C concurrency, the entire floating-point environment and arbitrary instruction sequences remain outside these models.
