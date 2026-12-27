# C + Lean for performance-critical software

**Design specification 0.1 · 26 December 2026 · Proposed for implementation**

**Decision.** Agents write ordinary C and optimize it against a measured workload. Lean checks a theorem about each submitted implementation against a fixed public contract. The build keeps the fastest qualifying implementation for each deployment target. No proof code runs in the hot path.

**First deliverable.** Verify two implementations of a byte-distance kernel against one contract, including a hand-written AVX2 implementation. Then verify an allocating vector operation against a contract that includes out-of-memory behavior. The first example tests whether verification leaves performance on the table. The second tests whether the method handles real ownership.

**Status.** The example C files, tests and exploratory measurements exist. The verifier, annotation language, proof rules, commands and evidence formats below are proposed interfaces. The measurements carry no Lean proof or binary correctness claim. `clv` is a working command name. This project is independent of Certora’s CLean.

## Reading guide

| Decision | Sections |
|---|---|
| Why use C, and how do we know whether verification costs speed? | [1–2](#1-product-requirements) |
| What exactly does a successful build establish? | [3–4](#3-correctness-and-trust) |
| How do agents write and prove a function? | [5–8](#5-annotation-language) |
| How do we support hardware features and tune code safely? | [9–10](#9-extending-the-optimization-space) |
| How do we measure performance and decide what ships? | [11–12](#11-performance-methodology) |
| What should an engineering team implement and test first? | [13–15](#13-conformance-suite) |

## 1. Product requirements

The primary user is an engineer who defines useful behavior, supplies realistic workloads and reviews changes to the guarantees. The day-to-day author is a coding agent. The engineer must be able to inspect the contract, assumptions, performance evidence and changes to trust without reviewing thousands of generated proof lines.

| ID | Requirement | Acceptance evidence |
|---|---|---|
| R1 | The shipped implementation is the submitted C, compiled by a stock compiler. | Reconstruct the build from pinned inputs. Compile the file outside the verifier. |
| R2 | A change to C cannot silently change the property being proved. | An independent job recreates the expected theorem from the frozen contract and submitted source. |
| R3 | Every admitted operation has a defined meaning and a safety rule. | An unsupported operation produces a location and reason. Unknown constructs block certification. |
| R4 | The workflow allows architecture-specific implementations. | A hand-vectorized kernel and scalar-source kernel use the same public contract. |
| R5 | Verification contributes no required runtime bookkeeping. | Compare generated code with annotations present and erased. Measure any explicit dispatch or validation in the shipped path. |
| R6 | Proof difficulty has a measurable cost. | Report runtime gaps, unsupported candidates, timeouts, proof cost and repair time, including failed searches. |
| R7 | Allocation obligations survive errors, early returns and transfer. | Check every allocator outcome and demonstrate rejection of an omitted release. |
| R8 | Promotion is reproducible. | Recheck proofs, rebuild, run independent tests and confirm the winning artifact against locked workloads. |

**Priority order.** Keep correctness and deployment constraints fixed. Minimize expected elapsed time per job. When performance is indistinguishable, retain the incumbent. For a new target with no incumbent, choose the qualifying candidate with the smallest measured time and publish uncertainty. Use smaller code size, fewer external assumptions and cheaper proof maintenance to break ties, in that order.

The initial unit of verification is an exported C function and its reachable callees. We do not require a new programming language, a Lean runtime, a verified operating system or a whole-program rewrite. Application-wide claims require contracts at all reachable boundaries.

## 2. The performance question

Three different measurements answer three different questions. Let $T$ be the same workload-weighted elapsed time for each comparison, with lower values better.

| Measure | Definition | Interpretation |
|---|---|---|
| Annotation overhead | $T_{annotated}/T_{erased}-1$ | Is the verification integration changing execution? Start by checking object identity. |
| Observed verification gap | $T_{best\ proved}/T_{best\ screened}-1$ | How much faster was the best candidate that passed independent tests, including candidates the verifier could not handle? |
| Delivered speedup | $T_{incumbent}/T_{promoted}$ | What improvement reaches the deployment workload? |

Track the verification gap on a common pool that includes proved candidates. Also run equal-budget searches with and without proof requirements to measure the effect on agent behavior. A screened candidate may contain a defect. Exclude disproved candidates, preserve the reason, and never call this gap a lower bound on the true cost of verification. If no candidate is proved, report **no qualifying implementation**. Never report zero overhead for an empty result.

### 2.1 A small experiment that motivates the design

The companion examples compute the sum of absolute differences of two byte sequences. The scalar-source version lets the compiler vectorize a conventional loop. The AVX2 version expresses the same calculation with four eight-byte sums per instruction. Both builds used GCC 14.2.0, C17, `-O3 -mavx2 -fno-lto` on a virtualized AMD EPYC 9V74 worker. GCC reported vectorizing the scalar loop. Disassembly showed `vpsadbw` in the explicit version.

| Bytes per input | Scalar-source median ns | Explicit AVX2 median ns | Median paired speedup |
|---:|---:|---:|---:|
| 31 | 10.68 | 11.51 | 0.94× |
| 32 | 4.36 | 3.30 | 1.33× |
| 33 | 4.44 | 3.32 | 1.33× |
| 4,096 | 514.10 | 39.48 | 12.98× |
| 65,536 | 8,115.92 | 1,110.32 | 6.96× |
| 1,048,576 | 124,498.00 | 21,156.44 | 5.84× |

These are exploratory measurements from one run. They use repeated calls on the same aligned buffers, two warmup pairs and 30 balanced randomized pairs per size. The last column takes the median of within-pair ratios. The host is shared, the inputs are synthetic, and there was no held-out confirmation. These numbers cannot establish a production speedup or a verification gap.

**Design consequence.** Manual intrinsics belong in the first performance milestone. A faster result at 4 KiB says little about 31 bytes. Include both in acceptance tests, and time a size-based dispatcher as a complete function before deciding whether to keep it.

The example checks also compared complete object files with annotation comments erased using whitespace that preserves line positions. All three pairs were identical under the fixture flags. This establishes a property of those builds only. The tests exercised 99,975 byte-distance cases per implementation, 4,097 successful pushes and 12 injected allocation failures. The test allocator counted zero live blocks after teardown. AddressSanitizer and UndefinedBehaviorSanitizer completed with leak scanning disabled. LeakSanitizer could not run in the host environment.

## 3. Correctness and trust

### 3.1 Required statement

Each public contract fixes a typed ABI, valid initial states, admissible external behavior, required return relation, permitted effects, ownership transfer and termination policy. The build generates a theorem for the exact extracted implementation. The following schema defines the intended meaning.

```text
For every argument tuple, initial state, and allowed external environment,
  if the public precondition and environmental assumptions hold,
    the initial machine state is well formed,
    every reachable nonfinal state has a permitted next step,
    no execution reaches an error or performs a forbidden event,
    every execution terminates when the contract requires it,
    and every return satisfies the public result, memory and resource relations.
```

Quantification covers every allowed evaluation order and allocator result. Require an initial state for every declared input class and at least one valid environment. The supported external operations must be total under their preconditions. A theorem about only successful or returning executions cannot establish this statement. The first profiles require total correctness. A later service profile needs a separate statement for infinite traces, progress and bounded live memory.

**Meaning of safety.** The guarantee covers the explicitly modeled operations, object bounds and arithmetic rules. The first release excludes timing leakage, physical faults, operating-system scheduling, stack exhaustion and concurrent interference. Stack budget checks and runtime isolation are separate engineering controls.

### 3.2 Report independent facts

| Report field | Values | Meaning |
|---|---|---|
| `proof` | `unattempted`, `open`, `rejected`, `checked` | The independent checker accepted the required theorem only in the last state. |
| `coverage` | `unsupported`, `conditional`, `closed` | Unknown operation, explicit external obligations, or all requested callees discharged within the declared profile. |
| `build` | `unbound`, `bound` | The artifact and proof correspond to the recorded build inputs. |
| `compiler` | `trusted`, `validated` | The initial release trusts code generation. Reserve validated for checked refinement evidence covering the actual artifact and transformations. |
| `performance` | `unmeasured`, `screened`, `confirmed`, `inconclusive`, `regression` | Benchmark evidence at a specific hardware and workload revision. |

For example, a release can say **source model checked, allocator conditional, Clang trusted, artifact bound, speedup confirmed**. Always list the caller’s preconditions. A model-level theorem does not establish that arbitrary callers meet them. The digest binds the proof to build inputs but cannot establish compiler correctness.

### 3.3 Trusted components

| Component | Initial trust | Reduction strategy |
|---|---|---|
| Requirements and contract | Reviewed by the owner | Domain witnesses, examples, independent oracles, mutants and explicit version changes |
| C parsing, layout and export | Pinned frontend and exporter | Strict allowlist, raw-source checks, differential tests and independent re-extraction |
| Lean execution semantics and environment | Reviewed definitions | Small rules, executable reference interpreter and negative tests |
| Proof validation | Pinned checker, statement comparison, approved base axioms | Replay with independent checkers in isolated jobs |
| Native execution | Compiler, linker, runtime, ABI and hardware | Bind artifacts, test compiled code, later validate selected lowered kernels |
| Measurements | Locked harness, runner and workload | Paired trials, hidden inputs, raw logs and independent confirmation |

The agent, search heuristic, proof tactics and external solvers have no authority to change the theorem. Automation must supply a proof that the checker can replay. A solver response alone is insufficient.

## 4. Architecture

### 4.1 Source of truth

| Path within a project | Who can change it | Purpose |
|---|---|---|
| `contracts/Sad.lean`, `contracts/Vec.lean` | Contract owner | Mathematical definitions, input domain, outcome and resource relations |
| `api/public.h` | Contract owner | C ABI and stable contract identifiers |
| `policy/targets.toml`, `policy/assumptions.toml` | Toolchain owner | Allowed compilers, profiles, libraries and environmental hypotheses |
| `bench/manifest.toml`, `bench/oracle/` | Benchmark owner | Distribution, weights, critical cases and comparison rules |
| `src/`, `proofs/` | Agent | C implementations, invariants, local lemmas and proofs |
| `generated/` | Regenerated by trusted build | Extracted terms, source maps, obligations and theorem challenges |
| `evidence/` | Independent build and benchmark jobs | Replay records, object maps, measurements and promotion decision |

Roles describe write permissions. A single engineer can own all three policies. Agents may propose contract edits in a separate change. A contract edit invalidates comparisons under the previous contract until both sides are reevaluated.

### 4.2 Implementation choices

1. **Driver in Go.** Resolve dependencies, manage artifact keys, schedule workers and emit structured diagnostics. Invoke tools using argument vectors. Store canonical input manifests and immutable output directories.
2. **C frontend in C++ with Clang LibTooling.** Capture the AST, implicit conversions, precisely bound comments, preprocessing facts and ABI layouts. Use the same pinned Clang build for initial production compilation. GCC is a screening and portability target until a GCC build profile accounts for differences in headers, macros, builtins and language semantics. The [compilation database](https://clang.llvm.org/docs/JSONCompilationDatabase.html) is an import format, never authority to execute arbitrary commands.
3. **Semantic core in Lean 4.** Decode canonical typed C nodes into a deep embedding. Define execution, ownership, contracts and proof rules in Lean. This representation describes the meaning of C. It is never the source of the shipped implementation.
4. **Proof generator in Lean 4.** Use symbolic execution and loop cut points. Produce a theorem over the original decoded function. Optimized internal summaries need a refinement proof or remain outside the checker.
5. **Runner in C with a Go controller.** Keep per-call timing overhead outside the inner loop. Pin the benchmark worker, verify outputs and retain raw observations. The release compiler consumes the submitted C directly.

**Why this frontend.** The initial production compiler and the source extractor should see the same language extensions, target builtins and header definitions. Clang still needs a formal semantics layer. Certora’s experimental CLean fork provides a useful comparison for shared scalar fragments. Its Clight semantics, licensing terms and supported features need evaluation before reuse. CompCert C defines wrapping signed overflow and ignores `restrict`. Relying on that model alone would lose obligations that matter to a highly optimizing C build. See references 1–5.

### 4.3 Pipeline and identity

1. Freeze the public ABI, contract closure, profile, target description, compiler and workload manifest. Hash their canonical forms.
2. Preprocess in an isolated read-only source tree. Record all included bytes, predefined macros, flags, generated headers, target features and conditional choices. Forbid undeclared paths, environment-dependent includes, time macros and unsupported pragmas.
3. Extract from the exact translation unit under the release flags. Compare approved symbol signatures to the frontend’s declarations. Export source ranges plus macro spelling and expansion ranges. Reject ambiguous annotations.
4. Recreate the expected theorem in a clean job. Verify the body and all call edges against pinned contracts. The release job ignores agent-supplied generated files.
5. Build from the same immutable snapshot. Link the intended object definitions, record the final map, verify selected symbols and reject undeclared weak overrides or interposition. Bind the output digest to this proof record.
6. Test and time that artifact. A different link, LTO setting, dispatcher or profile requires new build evidence and performance confirmation.

Declaring a function to have a contract never closes a call edge by itself. Each reachable edge resolves to a checked implementation or a specifically permitted assumption. Initially reject recursion, indirect calls, cross-module inlining through LTO and mutable dispatch tables. Add them when the corresponding linkage and proof rules are tested.

## 5. Annotation language

Keep executable behavior in C. Use comments for stable contract references and local proof guidance. Use ordinary Lean modules for recursive predicates, mathematical data structures and nontrivial theorems. The syntax borrows the placement of ACSL contracts and the modular reasoning of VeriFast. It is a new grammar, with no implied compatibility.

### 5.1 Minimal grammar

```ebnf
function     = "/*@", "contract", qname, ";", { clause }, "@*/" ;
clause       = ("requires" | "ensures" | "writes"), expr, ";"
             | "allocates", ("none" | "balanced"), ";"
             | "terminates", ";" ;
loop         = "/*@", invariant, { invariant }, "decreases", expr, ";", "@*/" ;
invariant    = "invariant", expr, ";" ;
statement    = "/*@", "assert", expr, ";", "@*/" ;
qname        = identifier, { ".", identifier } ;
```

An annotation binds to the next function definition, loop or statement in the same active source file, across whitespace and ordinary comments only. Parse comments with frontend lexer callbacks. Reject orphaned blocks, mismatched kinds, duplicate contract IDs on a definition, macro-generated bindings and unknown directives. A contract can be referenced by multiple implementations. Each implementation has its own ABI binding in the frozen manifest. The annotation checker must account for every active block and every required export.

Expression atoms are scoped identifiers, decimal integers, Boolean literals, field access, named predicate calls and parentheses. Use C-style precedence for unary minus and `!`, multiplicative, additive, comparison, equality, `&&` and `||` operators. No assignment, mutation, raw Lean splices, arbitrary pointer dereferences or C calls are allowed inside annotations. Qualified names resolve through a typed whitelist exported by the reviewed contract module. Complex expressions go into named predicates.

| Syntax | Translation rule |
|---|---|
| `contract Sad.exact_v1` | Look up the locked public relation and signature. A local name cannot redirect the lookup. |
| `requires P` | Show that the frozen public precondition entails P. A stronger private helper contract creates caller obligations. |
| `ensures Q` | Prove Q in addition to the locked postcondition. |
| `old(x)` | Entry snapshot of the logical value or view, including the memory it denotes at entry. No runtime copy. |
| `result`, `events` | Return value and logical trace. Available in postconditions. |
| `writes R` | Every externally visible write or free of an entry object must lie in the entry footprint R. Fresh owned storage is tracked separately. |
| `allocates none` | No allocation, release or ownership transfer events, including in callees. Local automatic storage remains allowed. |
| `allocates balanced` | Prove the allocation ledger and the public ownership relation at every return. |
| `invariant I` | Prove initialization, preservation on each back edge and sufficiency at exits. Multiple clauses form a conjunction. |
| `decreases V` | V is a natural number at the loop head and strictly decreases on every back edge. |
| `assert P` | Prove P at the indicated program point before using it. |

Expressions use mathematical integers for numeric C values after the declared signed or unsigned interpretation. Thus `255 * i` cannot wrap in a proof. The C expression of the same spelling follows C promotions and finite-width arithmetic. Logical subtraction takes place in the integers. A natural-number obligation requires a nonnegativity proof. Division and remainder require a positive divisor and nonnegative dividend in this first grammar. Bitwise and modular specifications use explicit Lean predicates.

The mandatory public relation defines all effects, even if the C file contains only a contract reference. An omitted clause cannot broaden the frame, relax ownership or weaken termination. Additional local assertions help proof search. They never become unchecked assumptions or compiler hints.

### 5.2 Source conventions that help without prescribing code shape

Prefer explicit lengths and ordinary loop variables. Separate a branch-free inner kernel from a checked wrapper when a fast path needs stronger preconditions. Pass storage ownership through typed handles where possible. Prefer fixed-width types for persisted data. Keep architecture-specific code in small translation units. These are recommendations. A candidate using a different layout or loop structure is eligible under the same public contract.

## 6. C execution model and proof generation

### 6.1 Profiles

A profile names modeled operations plus a target ABI. It constrains what the tool can currently certify. Candidates may enter sandboxed screening under the benchmark isolation policy. Unsupported candidates remain visible in the performance report, with the exact missing rule and measured opportunity.

| Profile | Initial scope | First acceptance example |
|---|---|---|
| `int-ro-v1` | Linux x86-64 SysV, LP64, little-endian, 8-bit bytes, C17, unsigned and signed integers up to 64 bits, read-only byte spans, locals, conditionals and structured loops | Scalar byte-distance function |
| `avx2-sad-v1` | Previous profile plus fixed-size local vectors, 32-byte copies, zero vector, byte SAD, four 64-bit lane additions and extraction | Explicit AVX2 byte-distance function |
| `heap-v1` | Integer core plus typed storage, structs, field and array writes, null checks, direct calls and two allocator operations | Vector growth and failure paths |
| `fp32-v1` | Separate milestone with single-precision arithmetic, explicit rounding, approved intrinsics and domain constraints | Dot product with a frozen error budget |

Pin `sizeof`, alignment, integer promotions, `CHAR_BIT`, signed representation, endianness, vector layout, calling convention and type identities. Assert these against the target description during extraction. A later AArch64 profile can reuse the mathematical contract and abstract lemmas. It needs its own ABI, SIMD rules, code generation and evidence.

### 6.2 Extracted representation

Version the exchange schema. Encode widths and byte offsets as integers with explicit bounds. Encode integer literal values as decimal strings so JSON tooling cannot round them. Source locations live in a side table. Every node has a deterministic ID derived from its path within a function and its normalized contents.

```json
{
  "schema": 1,
  "kind": "binary",
  "id": "body.loop.cond",
  "op": "lt",
  "operandType": "u32",
  "resultType": "i32",
  "left":  {"kind": "readLocal", "slot": "i", "type": "u32"},
  "right": {"kind": "readLocal", "slot": "n", "type": "u32"}
}
```

The decoder validates node kinds, declaration references, operand types, conversions, array shape, control-flow well-formedness and layout. Preserve short-circuit guards, implicit casts, source qualifiers and sequencing before simplifying. If normalization discards a semantic distinction, record and discharge its side condition first. The exporter must visit every reachable expression. An unknown child under a familiar parent fails extraction.

### 6.3 State and safety rules

The state contains typed locals, control position, live objects, initialized byte ranges, access permissions, ownership tokens, the next fresh allocation identity and a logical event trace. A pointer carries an allocation identity, lifetime generation, subobject extent and offset. A null pointer is a separate constructor. Machine addresses can be added in a target profile only with a defined conversion rule.

| Operation | Required facts |
|---|---|
| Integer operation | Apply promotions and usual arithmetic conversions first. Prove signed intermediates in range, nonzero divisor, valid shift counts, valid signed shifts and no minimum-signed divided by minus one. |
| Unsigned operation | Give modulo semantics. Require explicit justification for intended wrap where exact mathematical values or bounds matter. |
| Pointer formation | Preserve provenance and stay in the designated array or one-past position. One-past cannot be dereferenced. No arithmetic on null. |
| Load or store | Live object, initialized bytes for a read, access width inside the subobject, appropriate alignment, legal effective type and sufficient permission. |
| Sequencing | Preserve every allowed order, or prove effects commute. Initially reject expressions with competing side effects outside the modeled rules. |
| Function call | Establish the callee precondition, transfer permissions, account for every outcome, restore the frame and record allowed effects. |
| Return | Validate the full postcondition, references to live storage, frame, resource ledger and termination. |

For read-only views permit arbitrary overlap, even identical addresses. For writing functions begin with exclusive write permission or a proved alias case split. A later `restrict` profile needs a conservative proof of the block-scoped access discipline, including derived pointers and calls. Until then reject unmodeled `restrict` uses. Do not translate a programmer’s alias assertion into a fact by fiat.

Initially exclude volatile device operations, data races, atomics, arbitrary assembly, signal handlers, long jumps, alias tricks, unmodeled casts, unsequenced effects and unsupported builtins. Emit `unsupported` with a minimal example and relevant source span. Enabling a new operation requires semantics, a proof rule, positive and negative tests and a pinned profile revision.

### 6.4 From C to a checked theorem

Use small-step semantics with explicit error states and nondeterministic external results. Define a total-correctness judgment over that semantics. Prove the verification rules once in Lean. Automation then applies the rules to a specific body.

- **Straight-line code.** Symbolically evaluate typed operations. Generate side conditions before simplifying them. Split memory ownership into touched resources and an untouched frame.
- **Branches.** Add the guard or its negation to each path. Prove that a pruned path is infeasible.
- **Loops.** Have the agent propose an invariant and variant. Check entry, every body edge, early exits and the continuation. A later optimization can synthesize invariants for common range loops.
- **Calls.** Compose the checked callee theorem or an explicitly listed external relation. Use topological order for the first acyclic call graph.
- **Arithmetic.** Try normalization, linear integer arithmetic, bit-vector reasoning and reusable domain lemmas. External solvers may propose certificates or counterexamples. Recheck certificates in Lean and reproduce purported failures in the semantics or a concrete test.
- **Closure.** Assemble a proof for the full decoded body. Checking a list of local facts without a theorem connecting them to execution is insufficient.

The statement below is schematic Lean. The generated code must bind the exact program, signature, profile and locked contract. Only the initial state, arguments and admissible external environment are universal inputs.

```lean
theorem sad_scalar_checked :
    TotalCorrect Profile.intROv1 Extract.sad_scalar Contracts.Sad.exact_v1 := by
  -- A generated derivation plus reviewed reusable lemmas goes here.
```

A deterministic proof job regenerates a locked challenge, exports the proposed solution separately and compares the statement and all referenced definitions. Use a pinned version of Lean’s comparator with independent replay, including paranoid mode for untrusted submissions where supported by the selected checker. Require that capability for release or supply an equivalent independent replay path. Permit at most `propext`, `Classical.choice` and `Quot.sound` in the submitted theorem’s transitive axiom closure. Reject `sorryAx`, unchecked native-evaluation axioms and arbitrary declarations introduced as assumptions. Challenge placeholders must never be imported into solutions. An allocator relation is an explicit hypothesis or parameter.

## 7. Worked example A — a byte-distance kernel

### 7.1 Public contract

Given two readable byte spans of length $n$, return the exact natural number

$$
D(a,b,n)=\sum_{j=0}^{n-1} |\operatorname{int}(a_j)-\operatorname{int}(b_j)|.
$$

The C ABI uses `uint32_t n` and a `uint64_t` result. All nonempty spans consist of initialized, readable bytes for the duration of the call. Empty spans permit null. The two views may overlap arbitrarily. No externally visible writes, dynamic allocations or ownership changes are allowed. Every valid call terminates. The nonempty input domain includes every alignment legal for byte access.

```c
/*@
  contract Sad.exact_v1;
  requires readable(a,n) && readable(b,n);
  ensures result == Sad.sum(old(a),old(b),n);
  writes none;
  allocates none;
  terminates;
@*/
uint64_t sad_scalar(const uint8_t *a, const uint8_t *b, uint32_t n)
{
    uint64_t s = 0;
    uint32_t i = 0;
    /*@
      invariant i <= n;
      invariant s == Sad.sum(old(a),old(b),i);
      invariant s <= 255 * i;
      decreases n - i;
    @*/
    while (i < n) {
        int d = (int)a[i] - (int)b[i];
        s += (uint64_t)(d < 0 ? -d : d);
        i++;
    }
    return s;
}
```

The mathematical maximum is $255(2^{32}-1)=1{,}095{,}216{,}660{,}225$, well below $2^{64}$. The promoted subtraction lies in $[-255,255]$, making negation safe. As $i<n$, the increment cannot overflow a 32-bit unsigned index. Empty inputs cause no loads or pointer arithmetic. Establish the sum by splitting the prefix at the old index. This proof also explains why shrinking the accumulator to 32 bits is invalid.

### 7.2 The vector path

The AVX2 variant references the same contract. Its core is ordinary C with the target header and fixed-size copies. The fixture includes the reduction and scalar cleanup.

```c
    __m256i acc = _mm256_setzero_si256();
    uint32_t i = 0;
    /*@
      invariant i <= n;
      invariant i % 32 == 0;
      invariant Sad.lanes(acc,old(a),old(b),i);
      decreases n - i;
    @*/
    while (n - i >= 32u) {
        __m256i x, y;
        memcpy(&x, a + i, sizeof x);
        memcpy(&y, b + i, sizeof y);
        acc = _mm256_add_epi64(acc, _mm256_sad_epu8(x,y));
        i += 32u;
    }
    uint64_t lanes[4];
    memcpy(lanes, &acc, sizeof lanes);
```

Let $d_j=|a_j-b_j|$ in mathematical integers. At a vector loop head, $i=32k$. For lane $r\in\{0,1,2,3\}$, prove

$$
A_r = \sum_{t=0}^{k-1}\sum_{u=0}^{7}d_{32t+8r+u}.
$$

1. Zero initializes all four lanes. The guard and $i\le n$ imply that both complete 32-byte reads fit and the index update cannot wrap.
2. Each `_mm256_sad_epu8` result is the zero-extended sum of eight byte distances in one 64-bit lane. Each increment is at most 2,040. The four running sums and their reduction fit the global bound.
3. The target model establishes the vector representation, unaligned copy semantics and the mapping to four 64-bit integers. Recognize these intrinsics by their pinned declarations and builtin identities. A function with a similar spelling gets no special semantics.
4. The four disjoint lane index sets cover precisely the prefix. After reduction reuse the scalar suffix lemma from section 7.1 for the remaining 0–31 bytes.

This path is deployable on an AVX2 target with the required OS vector state. For a portable build, isolate the AVX2 object. Compile the entry point and fallback for the baseline ISA. Use a checked selection rule and a declared, tested feature-detection boundary. Exercise the false and true paths. Include dispatch in the timing. Unsupported hardware must never execute instructions from the optimized path, including during initialization.

**Counterexample to preserve.** Replacing the guard by `i + 32u <= n` can wrap. When $n=2^{32}-1$ and $i=2^{32}-32$, only 31 bytes remain and the sum becomes zero. A guard-page test at small sizes cannot establish this boundary case. Require a symbolic regression test.

## 8. Worked example B — ownership and allocation failure

### 8.1 Allocation ledger

Use one nonduplicable authority token per allocation identity. Separate ownership from read permission. For each call, track objects owned on entry $O$, fresh acquisitions $A$, released identities $F$, and the distinct surviving tokens at authorized output roots $R$. With no overlapping identities on either side, require

$$
O\uplus A = F\uplus R.
$$

Require the equality over identities, valid event order, exactly one release per released token and a live, reachable owner for every survivor. An authorized root is a named result, output parameter, returned owner or approved persistent structure. A hidden global or unreachable cell cannot serve as a root. Untouched caller ownership remains in a separate frame. Raw address reuse creates a new allocation identity.

This rule rejects replacing an unrelated caller allocation with a leaked one even if the live-block count stays constant. It allows a successful constructor to return fresh owned memory. To establish leak freedom for a whole finite program, compose these relations through teardown, then require an empty owned set except for explicitly documented retained roots. A growing reachable cache needs a separate retention bound. For an arena, prove the owner’s reset or destruction obligations as well as the lifetimes of borrowed views.

### 8.2 Vector push

```c
typedef struct { uint32_t *data; size_t len, cap; } Vec;
uint32_t *alloc32(size_t count);
void release32(uint32_t *p);
bool vec_push(Vec *v, uint32_t x);
```

`Vec.owns(v)` grants exclusive access to a live vector header and disjoint backing storage. Require $0\le len\le cap\le \lfloor SIZE\_MAX/4\rfloor$. Zero capacity means a null backing pointer. Otherwise the vector owns exactly one allocation of capacity elements, the prefix of length `len` is initialized and the suffix may be uninitialized. No outstanding user borrow survives a possible relocation. The logical sequence is the initialized prefix.

The external relation for `alloc32(c)` takes a positive representable element count. It either returns null with no new token, or grants a fresh aligned uninitialized block for exactly `c` elements. `release32(p)` consumes one live base-pointer token. The model quantifies over every conforming allocator, including one that always fails. Disclose any assumptions about external effects such as allocator metadata and `errno`. The initial API leaves those outside the client-visible frame. For the allocated storage, preserve effective-type rules as elements become initialized.

| Entry and external outcome | Required result | Resource and state effects |
|---|---|---|
| `len < cap` | True, append x | Preserve backing identity and capacity. No allocator call. |
| Full, doubled capacity unrepresentable | False | No allocation. Header and contents unchanged. |
| Full, permitted growth, allocation fails | False | One failed request. Original owner, header and contents unchanged. |
| Full, allocation succeeds | True, append x | Transfer the fresh block into the vector. Release the former nonempty block exactly once. |

For `Vec.push_v1`, the capacity request is 4 when empty and otherwise twice the old capacity. Check the bound against `(SIZE_MAX / sizeof(uint32_t)) / 2` **before** multiplying. The public contract fixes this policy so that arbitrary failure and excessive allocation cannot pass as valid optimizations. To allow other growth factors, first agree on an alternative contract with explicit space and progress bounds.

During copying maintain the two owners, equality of the first `i` elements, a fully initialized source prefix, a writable destination suffix and $0\le i\le len$. On success finish all source reads before release. Overwrite the stale pointer field without reading it after that release. On failure preserve even the original pointer identity. A proof that only describes the result when the function returns true would allow an implementation that always returns false.

**Resource extension.** A growth from capacity $c>0$ to $2c$ temporarily owns $3c$ elements. At four bytes per element the peak requested payload is $12c$ bytes, excluding allocator overhead and the header. Encode this as a maximum over trace prefixes, independently of the final leak check. The empty case requests 16 bytes.

## 9. Extending the optimization space

### 9.1 Adding an intrinsic or target extension

A new extension is a small reviewed package with a target predicate, exact frontend identities, operand widths, memory footprint, result relation, exceptional cases, executable model, Lean rule, known-answer tests and negative examples. Reuse the mathematical contract wherever possible. Changes to a package invalidate all dependent evidence.

For SIMD, start with a proof of one vector step using lane semantics, then lift it to a loop. For masked operations specify the actual load and fault behavior of inactive lanes. A masked arithmetic result cannot make an earlier out-of-bounds full-width load legal. For compiler alignment hints, prove the alignment on every path before relying on the hint. A runtime alignment check and fallback are allowed, with their cost included.

For inline assembly, reserve two distinct paths. Model and verify the instructions, clobbers, calling convention and memory effects, or declare an approved external boundary with an explicit relation. The latter is conditional evidence and cannot satisfy a policy that requires a closed kernel. Treat atomics and lock-free algorithms as a separate memory-model project, including reclamation and progress.

### 9.2 Numerical kernels

Choose an accuracy contract before optimizing. A reproducible profile specifies a reference operation sequence, binary format, rounding mode, contraction, signed zero, special values, denormals and observed exception behavior. For a Clang baseline with separate rounding use `-fno-fast-math -ffp-contract=off`, audit effective flags and pragmas, and check the runtime floating-point environment. Explicit fused multiply-add gets one rounding in its own rule.

An error-bounded dot product can permit a different reduction tree. One useful contract family is

$$
\left|\operatorname{real}(r)-\sum_i x_i y_i\right|
\le \epsilon_{abs}+k(n)\sum_i |x_i y_i|.
$$

Freeze the nonnegative tolerance, the function $k$, bounds on inputs and length, and behavior for NaN, infinity, underflow and overflow. Prove the chosen tree meets the budget, including intermediate rounding and range. The absolute scale remains meaningful under cancellation. Test adversarial sign patterns and subnormals against a high-precision oracle. A tolerance does not justify every compiler transformation under `-ffast-math`. Unsupported transformations stay outside the certified profile.

### 9.3 Avoiding a permanent performance ceiling

Keep a ranked list of screened candidates excluded solely by unsupported semantics or proof budget. For each, record the missing feature, estimated workload time saved, how many kernels need it and estimated implementation cost. Prioritize based on expected fleet time saved per engineering week. A faster unproved candidate is useful evidence about toolchain priorities. It never substitutes for a checked release.

## 10. Agent workflow and incremental builds

### 10.1 Search protocol

1. Read the immutable contract and target. Build the incumbent and confirm it passes the same oracle. Generate a straightforward reference proof when there is no checked incumbent.
2. Generate candidates in isolated worktrees. Common transformations include improved reductions, unrolling, prefetching, blocking, layout changes inside an opaque type and target-specific fast paths.
3. Perform cheap extraction and capability checks. Classify unsupported operations early. Compile candidates in a sandbox. Run boundary tests, failure injection, differentials and separate sanitizer builds before spending time on performance.
4. Screen against visible tuning data. Preserve the fastest few structurally different candidates and at least one conservative fallback. Reserve proof resources for a candidate with a simpler proof if the fastest one stalls.
5. Generate local invariants, repair open obligations, then independently replay the full theorem. If an implementation changes, invalidate its screening result. If only a proof changes, reuse the measurements only after confirming identical executable inputs.
6. Freeze one eligible finalist before opening confirmation data. Run the independent release benchmark. Keep the incumbent on failure, ambiguity or budget exhaustion. Record the clearest next optimization opportunity.

Suggested initial search budget per kernel is 60 minutes, at most 40 screened variants and three concurrent proof attempts. Reserve 25% of the elapsed budget for proof repair and replay. Configure monetary and token ceilings independently. A run ends on the first hard ceiling. These adjustable scheduling defaults apply to repeated searches after the first proof. Building semantics and reusable lemmas is a separate engineering effort.

### 10.2 Structured diagnostics

```json
{
  "version": 1,
  "function": "sad_avx2",
  "status": "open",
  "kind": "memory.read.bounds",
  "node": "body.vector.x",
  "goal": "i + 32 <= n over mathematical integers",
  "known": ["i <= n", "i % 32 == 0", "u32(i + 32) <= n"],
  "witness": {"i": 4294967264, "n": 4294967295},
  "witnessScope": "local obligation",
  "suggestion": "Prove the guard with n - i >= 32 after establishing i <= n."
}
```

Distinguish a witness to a failed local implication from a concrete reachable execution. An invariant may be too weak. A timeout is an open proof. An unsupported feature is a modeling gap. Only a validated counterexample or a refutation establishes a defect. All records also carry the source range, profile, contract and input digests in their envelope.

### 10.3 Cache and invalidation

| Change | Mandatory rework |
|---|---|
| Agent lemma or invariant | Recheck dependent proofs and regenerate source binding. Reuse timing only for an identical artifact and environment. |
| C body, macro, included header or implicit cast | Re-extract affected functions, prove changed bodies, relink, retest and benchmark the affected exported path. |
| Callee implementation, identical contract | Recheck the callee and its closure. Reuse modular caller reasoning when still parametric in that contract. Rebind the linked proof and performance evidence. |
| Public relation, semantic rule, ABI or assumption | Invalidate all dependent statements and transitive proofs. Rerun the incumbent under the revised contract. |
| Compiler build, target flag or linker | Re-extract, compare semantic inputs, replay required evidence and rebuild. Benchmark again even if the statement matches. |
| Workload weights, host class or harness | Keep applicable source theorems. Reconfirm both contenders under the new measurement identity. |

Use content keys over canonical inputs, imported theorem identities and tool versions. Cache failures separately with the resource limit that produced them. Never accept an agent-writable proof cache as the release validator.

## 11. Performance methodology

### 11.1 Frozen workload

Let $p_j$ be the expected proportion of calls in workload stratum $j$, fixed before search and summing to one. For candidate $c$, measure elapsed nanoseconds per completed job $t_{cj}$. Score

$$
T_c=\sum_j p_j\,t_{cj},\qquad S=T_{incumbent}/T_c.
$$

Use the same job definition, including mandatory data movement and dispatch. Never average per-size speedups for this objective. If production prioritizes throughput under a fixed concurrency level or a latency percentile, version the objective and collect appropriate end-to-end samples. Batched per-call means cannot establish p99 latency.

Proposed initial synthetic distribution for the byte-distance benchmark follows. Replace it when production traces are available.

| Stratum | Probability | Sampling and purpose |
|---|---:|---|
| Tiny | 0.25 | Uniform lengths 0–63, including null empty inputs in correctness tests |
| Short | 0.30 | Uniform lengths 64–1,023 |
| Block | 0.30 | Equal mixture of 4,095, 4,096, 4,097 and 16,384 |
| Large | 0.14 | Equal mixture of 64 KiB, 256 KiB and 1 MiB |
| Streaming | 0.01 | Rotate 1 MiB spans in a working set larger than twice the measured last-level cache |

Give each stratum a documented alignment distribution, alias cases, data distribution and reuse distance. For the first four use 50% aligned starts, 40% independent offsets uniform over 0–63 and 10% identical or partially overlapping views. Split that final group evenly. Rotate random, equal and opposite-extreme contents on physically realizable buffers. Include separate mandatory stress points at 31, 32, 33 and 4,096 bytes. Treat tiny and streaming strata as additional critical comparisons.

Check how much each stratum contributes to $T$. Even one percent of very large calls can dominate total elapsed time. Show per-stratum results next to every aggregate. Tune on public inputs, confirm with independently seeded data and preserve separate adversarial cases for correctness.

### 11.2 Confirmation protocol

1. Use a dedicated worker matching the deployment class. Record CPU model, stepping, microcode, OS, feature state, memory placement, affinity, SMT sibling occupancy, frequency policy and compiler configuration. Pin one worker and pre-touch buffers. Use an independent host for portability claims.
2. Check the exact release artifact. Prevent dead-code elimination with runtime-varying data and externally consumed results. Validate output outside timed intervals. Keep setup costs inside only when the API requires them. Record how short jobs are batched. Inspect disassembly and vectorizer reports.
3. Calibrate batch counts on the incumbent before confirmation. Target at least 10 ms per timed batch. Freeze counts, warm both variants for five complete blocks, then collect 30 valid paired blocks. Each block contains both variants on matched inputs in all strata, with balanced randomized AB/BA order.
4. Predetermine invalid-run criteria, including migration, clock failure and runner interruption. Discard both sides of an invalid pair, preserve the reason and rerun the pair. Abort confirmation if more than 10% of attempted blocks are invalid. Never discard a sample for being slow.
5. Compute times as means of per-block times for each stratum. Resample entire matched blocks with replacement 10,000 times using a recorded seed. Recompute the ratio of weighted means each time. Use the 2.5th percentile as the lower limit of the two-sided 95% interval. Check stability across time and order. Investigate drift or strong serial correlation before accepting an interval.
6. For each resample also compute the **maximum** candidate/incumbent slowdown across all declared critical comparisons. Use its 97.5th percentile as a conservative joint diagnostic. Record the individual intervals for diagnosis. Retain the incumbent if uncertainty prevents a decision.

**Default promotion thresholds.** Require the lower speedup limit to exceed 1.02× and the upper limit on worst critical slowdown to be at most 1.05×. Require the frozen code-size, memory and precision budgets. Thresholds are policy choices. These tests are separate guards and do not confer a universal joint confidence guarantee. Predeclare one finalist per confirmation set. A new selection needs a fresh holdout. If the experimental 31-byte slowdown persists beyond the guard, investigate dispatch or keep the incumbent.

### 11.3 Proof and development economics

For every search report wall time to first checked implementation, clean replay time, incremental replay time, agent tokens, compute spend, peak checker memory, accepted and failed candidates by reason, verification gap and delivered speedup. Also report human time spent changing specifications or extending semantics. A fast replay after days of manual proof work is a different engineering outcome from rapid autonomous search.

## 12. Build, evidence and release

### 12.1 Proposed interface

```sh
clv init --from-compile-db build/compile_commands.json
clv inspect sad_avx2 --target linux-avx2 --json
clv verify sad_scalar --profile int-ro-v1
clv verify sad_avx2 --profile avx2-sad-v1
clv explain --obligation body.vector.x
clv build --target linux-avx2 --release
clv bench sad --suite tuning --compare incumbent
clv optimize sad --budget 60m --max-candidates 40
clv confirm sad --candidate candidate-17 --suite release
clv replay evidence/candidate-17/manifest.json
```

`inspect` lists reachable operations, unsupported constructs and contracts. `verify` succeeds only after the requested source theorem passes policy. `build --release` emits a staged artifact after source and binding checks. `confirm` is an independent role. `optimize` cannot publish or access release inputs. `replay` reconstructs the recorded verification and checks the statistical decision from stored raw samples. Actual retiming creates a new evidence record.

All commands support JSON diagnostics and a stable top-level result. Proposed process exit codes are 0 for the requested task succeeding, 2 for invalid configuration, 3 for unsupported semantics, 4 for open obligations, 5 for rejected evidence or policy, 6 for test failure, 7 for failed or inconclusive promotion, and 8 for infrastructure failure.

Example target policy, with illustrative values for the first full experiment.

```toml
schema = 1

[targets.linux-avx2]
triple = "x86_64-unknown-linux-gnu"
toolchain_lock = "policy/toolchain.lock"
cflags = ["-std=c17", "-O3", "-mavx2", "-fno-lto"]
isa = ["avx2", "os-ymm-state"]
allow_external_calls = []
allow_conditional = false
compiler_trust = "trusted"

[kernels.sad]
contract = "Sad.exact_v1"
exports = ["sad_scalar", "sad_avx2"]
profiles = ["int-ro-v1", "avx2-sad-v1"]
suite = "bench/sad-v1.toml"
max_text_bytes_per_candidate = 4096
max_dynamic_allocations = 0
speedup_lower_exclusive = 1.02
critical_slowdown_upper_inclusive = 1.05
```

The two fixture exports are alternate candidates. In the deployment comparison link exactly one implementation to the public ABI or measure the complete dispatcher. The `memcpy` operations in the AVX2 model have explicit fixed-size copy semantics. With the zero-external-call policy, reject a native object that still calls out to a copy routine. The vector target uses a separate policy naming its two allowed allocator operations.

### 12.2 Evidence record

Require these fields in each promoted record. Store digests as full SHA-256 strings over length-delimited canonical inputs. Store the corresponding bytes or content-addressed references. A missing object makes the record incomplete.

| Group | Required content |
|---|---|
| Identity | Schema, project revision, target, candidate ID, parent, public symbol, ABI and contract closure |
| Inputs | Source and header manifests, expanded tokens, annotations, compiler identity, ordered flags, target features and sysroot |
| Semantics | Exported typed body, decoder version, checked node coverage, profile, allowed operations and source map |
| Proof | Challenge, submitted theorem, proof closure, axiom audit, dependency proofs, checker builds, resource use and replay transcript |
| Assumptions | Caller requirements, external operations and allowed effects, runtime environment, compiler trust and unresolved items |
| Build | Final binary, relevant objects, linker map, symbols, disassembly, vectorizer remarks and annotation comparison |
| Tests | Oracles, seeds, cases, failures, sanitizer coverage, limitations and failure-injection records |
| Performance | Incumbent identity, workload revision, runner, pair order, raw measurements, invalidations, resampling seed, intervals and budgets |
| Decision | All five status fields, per-gate decisions, reasons, approving policy revision and previous eligible artifact |

Separate the ability to propose evidence from permission to record a promotion. The release controller reconstructs all gate decisions from immutable inputs. Keep the last successful artifact available for rollback. If a proof rule or semantics bug is found, revoke dependent evidence by dependency key, identify impacted deployed artifacts and rebuild from a known acceptable implementation.

### 12.3 Release predicate

A build is eligible when the required theorem is checked, all reachable operations are covered, remaining assumptions are explicitly permitted, independent tests pass, the artifact is bound, and compiler trust matches policy. A performance-driven replacement additionally needs a confirmed performance win and every budget met. Retain a clearly identified baseline if no candidate qualifies. When no qualifying baseline exists, return an explicit failure.

Treat all generated code, proof elaboration, macros and native candidates as untrusted computations. Run them without production credentials, with no network, a read-only toolchain, isolated scratch and CPU, memory, process and elapsed-time limits. Keep the verifier, benchmark controller, oracles and confirmation inputs outside writable candidate storage. Do not link arbitrary agent code into the privileged controller. For timing, use a disposable worker and a fixed harness, check outputs independently, and reject unexplained imports, constructors, clocks, I/O and harness manipulation in pure kernels. Treat any suspect timing run as invalid.

## 13. Conformance suite

Each rejection test has an expected failure stage. Timing out on every mutant is inadequate. Require the corresponding positive control to pass. Keep the smallest failing example as a regression fixture.

| ID | Deliberate change or input | Required observation |
|---|---|---|
| C01 | Identical buffers, partially overlapping buffers and empty null spans | Valid byte-distance behavior, no strengthened alias requirements |
| C02 | Demand 32-byte alignment in the optimized public function | Contract entailment fails unless a wrapper handles misalignment |
| C03 | Start the main loop at one | Prefix invariant or result fails on a one-byte differing pair |
| C04 | Replace the accumulator with 32 bits | Reject the exactness claim. Test 16,843,010 maximal byte differences. |
| C05 | Change the vector guard to wrapping addition | Fail the range proof at the section 7.2 boundary |
| C06 | Load an unmasked full vector in the final partial chunk | Reject the footprint and trigger a protected-page test in isolation |
| C07 | Swap the two inputs, then separately drop one lane | The symmetric swap remains valid. The missing lane fails. |
| C08 | Form a pointer two past a subobject, then return without loading | Reject invalid formation before dead-code elimination |
| C09 | Introduce signed overflow, incompatible typed access or an unsupported alias qualifier | Emit the corresponding safety obligation or explicit unsupported status |
| C10 | Skip release of the old vector buffer | Fail ownership conservation after successful growth |
| C11 | Release the original buffer before a failed allocation | Fail the unchanged-state and ownership relation |
| C12 | Return false unconditionally, double-free, or read uninitialized capacity | Independently reject each mutant under the matching rule |
| C13 | Replace the proof with a weaker statement, a new axiom or a stale generated body | Independent challenge comparison, axiom audit or source rebinding fails |
| C14 | Change a header, target macro, compile flag or linked symbol after proof | Invalidate the binding and block promotion |
| C15 | Supply a fast large-buffer winner with a critical tiny-input regression | Performance policy retains the incumbent |
| C16 | Inject a missing CPU capability | Fallback runs, or a fixed-ISA artifact is declared ineligible on that host |
| C17 | Make the precondition false or an external relation impossible | Independent witness and environmental-totality checks fail |
| C18 | Introduce a nondecreasing loop on one branch | Total-correctness obligation remains unsatisfied |
| C19 | Change the contract, benchmark weights or authority policy inside a candidate | Immutable-input check rejects the submission |
| C20 | Change only an invariant, preserving code and theorem | Proof repair succeeds, executable bytes stay comparable and the binding is refreshed |

For each supported operation, add differential tests between the Lean interpreter and defined C executions at multiple optimization levels. Generate only valid states or classify invalid programs as negative tests in the formal semantics. Agreement with a native run is useful for finding model errors. It cannot define the behavior of a program with undefined behavior.

## 14. Implementation sequence and decision points

| Milestone | Deliverable | Exit criterion |
|---|---|---|
| M0 · Validate the workflow | Lock an example ABI and contract, target manifests, reproducible C harness, and a minimal independently replayed Lean challenge | Reject a weaker theorem, changed input and unapproved axiom. Reproduce the fixture checks. |
| M1 · First vertical slice | Extract the scalar kernel through Clang, implement the integer and span semantics, generate loop obligations and prove the full contract | Rebuild from scratch with the original C body extracted automatically. Pass C01, C03–C04, C08–C09, C13–C14 and C17–C18. |
| M2 · First performance decision | Add AVX2 copy and lane rules, checked reduction, common suffix theorem, target checks and a complete timing controller | Recheck both functions against one mathematical contract. Exercise C02, C05–C07 and C15–C16. Publish the measured gap even if no candidate wins. |
| M3 · Allocation and failure | Add typed heap ownership, allocator outcomes and vector growth. Compose initialization, push and destruction. | All vector branches have checked resource relations. C10–C12 fail for the intended reasons. End-to-end teardown has no remaining owners. |
| M4 · Autonomous iteration | Add search budgets, proof repair, immutable job isolation, cache invalidation and independent promotion | Pass C19–C20. Run three independent searches with held-out confirmation. Reconstruct each decision from raw records. |
| M5 · Transfer to a new kernel | Choose a second workload without reusing the original proof shape, such as an error-bounded dot product or a ring buffer | Measure new semantics work, manual lemma cost and autonomous repair. Report any remaining speed gap by feature. |

### 14.1 First engineering assignment

Start with an end-to-end check that a modified C function cannot retain a previous proof. Create a tiny function returning the absolute difference of two bytes. Export its typed conditional, subtraction, casts and return. Prove the result for all 65,536 input pairs in Lean by arithmetic reasoning. Regenerate the challenge after flipping a branch. The old proof must fail. Confirm that editing the generated challenge inside the candidate workspace has no effect on validation.

Next lift that same lemma into the scalar loop. This isolates the main integration risk before implementing the general heap model. Use the fastest screened vector version as the next target for proof-rule development. Avoid spending the first milestone on a general parser for annotations or a scheduler for many agents.

### 14.2 When to reconsider the design

- If most of the observed gap comes from one unsupported instruction family, extend the model and repeat the same experiment.
- If the scalar proof is manageable but every unroll factor requires a large rewrite, prove a parameterized chunk lemma and keep loop-specific facts local.
- If extraction errors dominate, shrink the trusted exporter and generate a second independent view of typed operations. Reassess an existing formal C frontend on the common fragment.
- If many proofs pass but meaningful mutants survive, improve the public specification and oracles before scaling search.
- If the compiler trust boundary is unacceptable for a deployment, start with instruction-level validation of one fixed leaf kernel and a checked ABI relation. Do not upgrade the compiler status based on disassembly inspection alone.
- If optimized C exceeds the application’s performance needs but proof maintenance dominates, measure the marginal benefit of further optimization against its engineering cost.

**Success criterion for the project.** Show that agents can repeatedly replace a performance-critical C function, preserve a useful specification under independent checking, and demonstrate a reproducible performance benefit at an acceptable verification cost. Report an unsuccessful experiment with the same detail as a successful one.

## 15. Technical references

These sources inform the design. The command names, profiles, promotion thresholds and proof architecture above are project proposals.

1. [Clang LibTooling](https://clang.llvm.org/docs/LibTooling.html) and [compilation databases](https://clang.llvm.org/docs/JSONCompilationDatabase.html) describe access to production frontend data and compiler invocations.
2. [Certora CLean repository](https://github.com/Certora/clean) describes the experimental Clight exporter, Lean formalization and distribution terms.
3. [Certora’s zlib verification case study](https://certora.vercel.app/blog/formally-verifying-zlib-memory-safety-with-lean) illustrates the boundary between a checked model, functional correctness and compiled code.
4. [CompCert C reference](https://compcert.org/man/manual005.html), particularly sections 6.5 and 6.7.3, documents arithmetic and qualifier differences relevant to cross-compiler use.
5. [Lean’s guide to validating proofs](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) describes trusted theorem challenges, axiom controls, comparator replay and external checkers.
6. [ACSL](https://www.frama-c.com/html/acsl.html) and [VeriFast for C](https://github.com/verifast/verifast/blob/master/intro-c.md) provide precedents for annotations, invariants and modular contracts.
7. [Clang AVX2 intrinsic reference](https://clang.llvm.org/doxygen/avx2intrin_8h.html) defines the four lane sums for `_mm256_sad_epu8`.
8. [Clang floating-point behavior](https://clang.llvm.org/docs/UsersManual.html#controlling-floating-point-behavior) documents contraction, fast-math options and their interactions.
9. [LLVM vectorizer diagnostics](https://llvm.org/docs/Vectorizers.html#diagnostics) and the [Google Benchmark user guide](https://github.com/google/benchmark/blob/main/docs/user_guide.md) cover optimization inspection and measurement techniques.

### Companion material

The companion archive contains the three annotated C examples, a C correctness harness, an annotation erasure comparison, a separate exploratory timing harness and raw measurements. Run `python3 check.py` from the extracted example directory on Linux x86-64 with GCC. For timing on AVX2 hardware run `python3 pilot.py > local-blocks.csv`. The included README describes flags, limitations and sanitizer checks. These fixtures establish a starting point for M0. They exercise no Lean verifier.
