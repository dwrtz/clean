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

The standalone run produces three checked C units and eleven Lean modules. Inspect `build/self-review/verified` for completion and the individual logs for the declarations and axiom reports. A failed run leaves diagnostics and no completion receipt.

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

## What is checked in the eight host files?

The [host project](HostProof.lean) checks direct-call restrictions across all 186 function bodies in the eight files and another 11 in [flow.h](flow.h) and [process.h](process.h). It additionally checks 88 ordering and completion rules in 33 functions, including the flow extractor. The [general proof](verify/Flow.lean) quantifies over finite executions of the projected control trees. The [profile guide](Flow.md) explains which C calls receive credit and where the model loses information.

| Staged C file | Evidence beyond comparing file contents |
| --- | --- |
| [frontend.c](frontend.c) | Beginning a function registers an obligation before resetting its arena and emitting its signature. A successful translation calls the program parser. The visitor proof above covers the expression streams. |
| [loops.c](loops.c) | The contract and signature precede the body. Obligation registration precedes Lean emission, which precedes C emission. The [guard proofs](Front.md) cover array limits, decimal conversion and recursive visits. |
| [proc.c](proc.c) | State declaration precedes block parsing, which precedes registration. The [guard proofs](Front.md) cover field indices, operator bounds and depth and statement limits. |
| [bind.c](bind.c) | The context check precedes export. [Width and literal proofs](Front.md) cover type promotion, decimal overflow, node allocation and descent through the expression tree. |
| [project.c](project.c) | [Dispatch and receipt proofs](ProjectProof.lean) check directive arities, phase transitions and exact counts. Every accepted modeled recipe ends outside a module with a positive count. Each started module has a successful audit. The native runner closes its temporary receipt before publishing it. |
| [driver.c](driver.c) | The three translation paths call the proof driver. Contract checking precedes compilation. Both compilations precede the comparison, which precedes the rename. The [driver proof](Driver.md) covers allocation sizes, path slots, linker arguments and interrupted waits. |
| [machine.c](machine.c) | The machine check runs the prover and audits its report before releasing evidence. The [ELF checker](Machine.md#elf-replay) proves nested slice bounds and independently checks symbols and bytes in machine mode. |
| [bootstrap.c](bootstrap.c) | Two stage calls precede comparison and two comparisons precede publication. Each stage calls the release checker before linking. The [bootstrap bounds](Driver.md) cover formatted paths and argument capacity. |

The public expression binder extracts 66 guard and arithmetic expressions across six C files. Context digests cover the reviewed text around them. The project module also checks the spelling of the runner loop and the driver module checks the complete wait helper. The [host tests](tests/HostCases.lean) prove the ordered bootstrap call sequence, mutate each of the eight files and test forbidden calls independently of those digests. A separate [project test](tests/flow.sh) checks [eight additional expressions](tests/FlowBounds.clean) in the flow reader and the token stack invariant.

[The release statement](Seal.lean) is separate from the [project recipe](self.clean). The bootstrap reads the actual staging files again. The scalar snapshot, both traces, generated C and Lean, buffer and procedure inputs, generated headers, frontend, parser, cursor, arena, report reader, stream routines and installation sequence must agree with the proof modules. The bootstrap also binds the eight host files and all staged local headers. It reruns the independent Lean control reader on the staged files and audits the release and its supporting theorems. The three allowed Lean axioms are `propext`, `Classical.choice` and `Quot.sound`.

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

Use `SANITIZE=1 sh toolchain/tests/resources.sh` to run the same verifier with AddressSanitizer, LeakSanitizer and UndefinedBehaviorSanitizer on a supported GCC installation. The diagnostic flags affect the temporary verifier only.

The optional [recorder](tests/resources.c) builds a GCC-instrumented copy of the native driver with GNU link wrapping, then runs `verify toolchain/self.clean`. It tracks the process's explicit heap and stream acquisitions, including allocating `realpath` calls, temporary files and the heap buffer transferred by closing a memory stream. Each live resource has a unique slot. The recorder fails if all 26 slots are live, a release uses the wrong operation or the successful command returns with live entries.

For the successful parent process, the harness also compares open descriptor counts in `/proc/self/fd` before and after verification. The binder uses `dup2` in a forked child to set up standard input and output for `sha256sum`. Those descriptors intentionally survive exec. A failed exec goes to `_exit`. Reclaiming child descriptors on process exit relies on the OS.

The public verifier then checks the [lifetime proof](tests/Lifetime.lean) on the recorded events. At every prefix, occupied slots have unique owners. Every slot live at a cut has a corresponding release in the suffix. The final set is empty. The script also checks that a leak, an unowned release and a duplicate acquisition fail verification.

This result covers one successful command and the instrumented operations. It assumes faithful event recording and excludes libc internals, raw descriptor identities, child processes, paths taken on errors and memory accesses through stale pointers. A general leak-freedom proof would require source-level obligations covering all of those ownership transfers.

## Publication and trust

Each build takes a private source snapshot and uses fresh checker modules. The two generations must agree byte for byte in both directory traversals. The second generation becomes a new directory under `build/`. A rename selects it through `build/current`. The public `build/clean` link follows `current/clean`. A running process resolves its own sibling `verify/` via `/proc/self/exe`. Prior generations are retained so an in-flight process can finish. Remove old generations only when no process is using them.

The model assumes a single trusted installer, a fresh generation path, immutable previous generations and POSIX rename semantics. It covers the stable executable alias once installed. A first-time handoff failure can leave a complete selected directory with no executable alias. The guarantee excludes crash durability, unrelated reads through multiple convenience links, legacy seeds and explicit checker overrides.

Complete host-file participation leaves several proof obligations open. The two control readers agree on a lexical projection. The kernel checks the resulting trees. A refinement from preprocessed, typed C to the projections would need to justify name resolution, macros, callbacks, arguments, return values and the behavior of every helper. Context digests detect drift around extracted guards. They do not establish that each guard protects every memory operation. Arbitrary pointer lifetimes, leaks on all failure paths, undefined behavior and whole-executable instruction correspondence remain open. The Lean installation, elaboration of trusted proofs, build tools, runtime, ABI, operating system and hardware assumptions remain part of the trust boundary.

The [SPSC ordering proof](ReleaseAcquire.md) and [numerical error bounds](Rounding.md) extend the public verifier to additional applications. Their hypotheses apply to the stated execution graphs and finite binary32 operations. General C concurrency, the entire floating-point environment and arbitrary instruction sequences remain outside these models.
