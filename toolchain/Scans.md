# Verified synthesis of byte scans on Apple Silicon

The unit of optimization is a C function with one immutable input span
and an ordered vector of answers. The search code receives a scalar
dataflow graph. A project owner supplies the contract and the evaluator
separately. The generated C includes only C and intrinsic headers.

## Try the development example

Use Python 3.10 or newer, the repo's Lean toolchain and native Apple Clang.
Start at the checkout root.

```sh
export CC=clang HOST_CC=clang LEAN="$(elan which lean)"
make scan-check
python3 -B toolchain/scan/agent.py examples/scan --target apple-silicon \
    --budget 240 --frozen --out build/my-scan
python3 -B toolchain/scan/agent.py examples/scan --replay build/my-scan \
    --pack build/my-pack
python3 -B toolchain/scan/agent.py examples/scan --replay build/my-pack --reprove
```

Use new output directories. Omit `--out` for an automatically named job.
`--budget` counts seconds including proof work. The development example
combines overlapping two-byte windows, a two-step history, two filters,
three reductions and repeated predicates. It is a test fixture and must be
excluded from transfer results. `make scan-check` additionally tests all
native operations, ASan and UBSan, ten refreshed-manifest mutations, the
proof feedback loop, a test-only control, stale evidence and the decision
rules. It needs Python, which the isolated compiler build excludes.

## Supply a new project

* `Goal.lean` defines `requested : CLean.Scan.Spec` using the library in
  [ScanIR](scan/ScanIR.lean). The owner writes the specification directly.
  A reach of k means evaluating each expression at the first max(n−k, 0)
  indices. This covers windows of k+1 bytes. Each output sums byte values
  or takes their minimum or maximum. Empty reductions yield 0, 255 and 0
  respectively. The input may contain every byte, including NUL.
* `scalar.h` supplies the starting C with signature
  `static inline void scan(const uint8_t *p, size_t n, uint64_t *out)`.
  Use the [example](../examples/scan/scalar.h) for spelling. Each loop has
  numbered byte temporaries in definition order, one or more accumulators,
  and optional previous-byte registers. Index offsets are constant.
  The Python reader requires a lossless round trip. Both headers also
  have to round-trip inside Lean. A program written in another C dialect
  needs a port to this grammar. Verification starts at the supplied header.
* `oracle.h` implements `oracle` at the same signature independently for
  native differential tests. `suite.json` maps task names to positive input
  lengths up to 64 MiB. `data.py` writes exactly that many bytes to stdout
  given phase (`screen` or `confirmation`), task, length and a decimal
  seed. Provide different data families for the two phases. The evaluator
  must reproduce each byte stream from its recorded arguments.
* Keep the five files under owner review. The agent cannot change them
  through its proposal interface. Run only reviewed code in a trusted
  checkout. C, Python and Lean metaprograms run as the current user.
  Hashes catch stale evidence. They provide no authentication against an
  attacker who can replace the evaluator, log and all hashes together.

### Composition and proof boundary

The byte IR has no fixed pattern length, pass count or prescribed graph
shape. `load`, constants, arithmetic, bitwise operations, unsigned comparisons,
min, max, nonzero selection and initialized delays compose recursively.
Arithmetic in a byte temporary wraps modulo 256. Comparisons produce 0
or 1. Each delay consumes the previous sample of any prior signal, so a
chain can retain finite history. State also includes each reduction.
Feedback cycles, arbitrary loop-carried recurrences, writes to the input,
gathers, variable shifts, aliasing and calls are outside this language.

[Schedule](scan/Schedule.lean) proves lane indexing, extraction of the
previous sample across blocks, preservation by regrouping, and scalar
completion of the remainder. The recursive block interpreter consumes
16 bytes or finishes with a terminating scalar fold. Its guard can skip
inactive work only with a neutral contribution. The checker also requires
all state updates before a skip. A separate register interpreter proves
the expansion used to check common subexpressions. Flattening the ordered
outputs proves that fusion, splitting and sharing preserve the result.
[Rewrite](scan/Rewrite.lean) proves predicate combination, factoring with
a zero-preserving operation, and substitution of arbitrary single-byte
circuits into a stream. The kernel checks equality at all 256 byte values
for the latter. The sequence theorem lifts each step through expressions,
including delays, and then to all inputs and lengths.

[ScanC](scan/ScanC.lean) defines the allowed source grammar and the
meaning of `Contract requested inputC outputC`. An earlier audited module
captures both actual headers and the independent specification. The
proposal must prove that exact proposition through the public
`clean verify` interface. Its proof witnesses both programs, checks exact
source equality, SSA and bounds, and checks the original against the
goal and the candidate against the certified transformation. A diagnostic
`#eval` helps search. The proofs use kernel reduction and the usual
CLean axiom audit. No Lean evaluation occurs in the shipped loop.

Assume an AArch64 LP64 implementation with NEON, normal intrinsic semantics,
8-bit bytes, 32-bit int, readable live input of length n < 2^56, and
sufficient aligned, writable, disjoint uint64_t output storage. No padding
is required. The load theorem covers even unused registers. Sixteen bytes
sum to at most 4080. The fold bound keeps all running sums within 64 bits.
The C renderer and the correspondence of its loops, scalar promotions and
intrinsics to the formal operations are trusted, as are CLean's source
capture, Lean kernel, standard headers, compiler, ABI and caller. This is
source verification. There is no proof of compiler output or of an
external application's conversion into the accepted scalar language.

### Search and independent evaluation

[synth.py](scan/synth.py) enumerates smaller circuits by their sampled
byte outputs. Constants are derived from the input. The search covers
binary trees up to two operations and pairs of one-operation subtrees
at cost three. A rejected table produces an edit index and byte. Search
restarts with that byte first and all remaining byte values. Structural
rewrites combine filters and move predicates. A dynamic program chooses
pass boundaries with sharing, guards and estimated register pressure.
The agent constructs code and proof terms from these decisions. It has
no list of application kernels, access to timing rows or task-specific
dispatch. Search is bounded and can miss good implementations.

[agent.py](scan/agent.py) captures owner files once, records every attempted
source, proof log, duration, native test result and artifact hash, and
uses the existing [promotion policy](optimize.py). The first speculative
proof can precede native tests to obtain a counterexample. All candidates
eligible for timing must pass differential and sanitizer tests. Supply
an extra C header with `--candidate path` to time a control outside the
search language. It receives the incumbent witness. Any different source
fails that witness. This measures the gap relative to the tested pool,
without claiming the control is impossible to prove.

Each timing is a fresh process. [test.c](scan/test.c) checks an independent
oracle outside the clock, then calls the same function through a volatile
pointer 1 + floor(8388608 / (n+64)) times on the same buffer. Reported
nanoseconds measure a batch of warm kernel calls. The timer excludes
process startup, data generation and I/O. The test program gets bytes
and length alone. A paired row uses identical data, flags and call count.
Every cycle rotates a shuffled order. Screening uses six rows per task.
Cost is the sum of task medians. The screening gap is
`min(verified costs) / min(test-passing costs) - 1`.

Freeze a single lowest-cost verified alternative and the verified
incumbent by artifact hash before drawing any confirmation seeds. Use
12 fresh pairs per task. Promotion requires at least 1.02× aggregate
speedup, at least 70% paired wins and no median task regression. Failed
verification, incomplete evidence or inconclusive performance keeps the
incumbent. A vote records eligibility and never overwrites owner files.
The pack preserves timings, input digests, headers, proofs, receipts and
logs. It omits binaries and shared owner inputs. Replay rederives the
search, checks inputs and regenerates evaluation bytes before reporting
the historical decision. Live replay additionally checks binaries.
`--reprove` reruns the verifier, native checks, sanitizers and all
recorded workload checksums. New runtimes do not replace old samples.

### Transfer protocol

Freeze this implementation, including the existing scoring code, with
[the machine manifest](scan/frozen.sha256) before adding transfer projects.
Require `--frozen` on the new runs. The owner must commit the new inputs
and test oracles before collecting performance data. Record each result
including losses. Do not use confirmation data to select a different
candidate. Compare on the same host against both the actual starting C
and an independently written native control. Report the two comparisons
separately. Exclude this fixture, cgrep and SQLite from transfer totals.
This is a local test of transfer to new programs in the supported domain.
External evaluator secrecy would require a separate owner and process
isolation.
