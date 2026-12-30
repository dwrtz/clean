# Verified Apple query experiments

Both proposals passed the fresh promotion vote. Use `make m4-queries` in
`examples/blood` for the opt-in pair. The generic build and the prior
four-worker release remain available as controls. No query needs Lean,
a JIT, a saved file list or an index at runtime.

[All workload medians and 2× budgets](RESULTS.md) include the misses.
On an Apple M4 the trial was faster than source-built Blood on 20/20
process workloads and 10/12 bbench tasks in each of two comparisons.
It reached twice Blood's speed on 8/20 and 7/20 process workloads,
and 3/12 bbench tasks both times. The two suites overlap. In particular,
the null-output `error_latency` and single-worker `compiler` bbench tasks
were still slower than Blood in the original three-way runs.

## Replay from a fresh checkout

Run these commands at the repository root with native arm64 Apple Clang,
GNU Make, Python 3.12, Lean 4.24.0, sha256sum, rg and jq. Proof and
archive replay need no Blood compiler, AVX, training corpus or network.

```sh
export CC=clang HOST_CC=clang LEAN="$(elan which lean)"
make -C examples/blood prove-queries replay-queries
```

`prove-queries` builds the verifier and runs two accepted rewrites plus
ten negative cases. Each case has a fresh snapshot and project manifest.
The tests change the guard, stride, mandatory comparison, right operand
start, lane spacing, printable range, equality test or emission condition,
or introduce unsupported C or a weaker theorem. Each failure must have
the intended diagnostic and no receipt. The last step proves the whole
LF cursor and nibble packing on the frozen pair. The original width
1–4 proof and mutations remain available through `make short-check`.

`replay-queries` checks the approved archive digest, source files, contract,
witnesses, logged proof costs and binary identities. It rebuilds the judge
from the checkout, scores the raw pairs again, regenerates the eight
holdout files from their recorded seed, checks both direct suites and
reproduces [RESULTS.md](RESULTS.md). A separate test rehashes altered
evidence and requires rejection. The reviewer owns the approval digest
and recipe. A hash alone proves neither semantics nor that timings were
honestly observed.

To rebuild and install the reviewed binaries on the recorded toolchain,
run the following additional commands. Installation checks the actual
captured headers against the release proof, verifies the entire 26-unit
project, compares executable hashes and runs differential and sanitizer
tests before atomically replacing a managed link. A different compiler
or different code generation requires its own measurement.

```sh
make -C examples/blood m4-queries check-m4-queries
examples/blood/build/m4-queries/cgrep --strict-fast -j1 -c 'theorem' examples/blood/Count.lean
printf '%s\n' '{"score":9,"name":"one"}' '{"score":10,"name":"two"}' > build/query-example.ndjson
examples/blood/build/m4-queries/cjq --strict-fast -r 'select(.score >= 10) | .name' build/query-example.ndjson
```

## What changed

The initial [grep pilot](results/pilot/first.in) used grouped four-vector
loads and a general comparison. Reducing instructions did little for
wall time. The second implementation uses four independent 16-byte
loads at each of two mandatory offsets. Only positive 64-start windows
construct a packed candidate mask. For widths 8 through 16, two
overlapping 8-byte comparisons cover the full key. `dev_names` dropped
from about 36 to 19 million cycles in the public counter runs. The
corresponding CLI still took 7.402 ms against a 4.858 ms budget in the
review-main process run.

[compiler.py](compiler.py) generates [grep](grep.in) and [JSON](json.in)
headers and splices calls into private copies of the approved M4
sources. The public CLI parser supplies literal bytes, widths and query
fields at runtime. No benchmark string is recognized specially. Grep
specializes count-only literals of at least six bytes and `L.*R` with
such a left literal and a nonempty right literal. It jumps directly to
the first possible matching line, searches for R after the whole L and
resumes after LF. Other patterns use the existing implementation.

JSON compiles the first validated record into masked key comparisons,
field kinds, filter position and projection flags. The winner processes
four records together. Only canonical digit strings are compared by
length and lexical order. It validates even fields omitted from output.
Fields preceding the predicate can require temporary spans. Only chosen
rows are formatted. Braces inside strings, layout drift, unsupported
values or a short tail can end speculation. The scalar parser resumes
at the last committed batch boundary. The strict CLI buffers output
until the entire document succeeds. This retains cjq's existing subset
of jq, including its rejection of escapes and non-ASCII string bytes.

## Scope of verification

[contract.clean](contract.clean) pins the engineer's [specification](QuerySpec.lean)
and [closed C grammar](QuerySource.lean) in modules preceding the agent.
The public `oblige` rule checks exactly
`CLean.Queries.Contract queryG queryJ`. Both captured headers must equal
the Lean rendering of one plan, byte for byte. A changed header with
refreshed manifests cannot change the grammar or relax the proposition.
A new C operation requires an independently reviewed translation rule.

* The [kernel proofs](QueryProof.lean) check mandatory probes, vector
  bounds, overlapping exact comparisons, first-left sufficiency, line
  selection, printable and digit lane arithmetic, numeric order for
  canonical 1–15 digit tokens and ordered conditional projection of
  validated rows. An invalid row invalidates the abstract batch.
* The additional [stream contract](StreamSpec.lean) and
  [proof](StreamProof.lean) use the same headers and witness. They
  compare a cursor jumping from hit to hit to an independent scalar
  walk over raw LF-delimited bytes. They prove termination with byte
  fuel, safe 64-start rejection, bounded count, no match crossing an LF,
  right-side confinement and final suffix handling. They also prove
  the pairwise narrowing and position of the first set nibble for a
  16-lane NEON predicate. This extra certificate was added after timing
  and consumes the unchanged winning inputs.
* Inputs are immutable spans below 2⁶³ bytes, live for all loads, with
  nonempty LF-free literal operands. There is no readable padding
  requirement. The target has little-endian AArch64 NEON, 8-bit bytes
  and 64-bit pointers and size values. Scalar fallbacks, layouts and
  indices must obey the host parser's existing preconditions.
* The grammar-to-semantics mapping is reviewed by hand. The theorems
  operate on its byte, search and row models. They rely on the meaning
  of libc calls, pointer accesses, intrinsics, mask enumeration and
  little-endian lane order. They do not mechanize the C frontend,
  argument parsing, dispatch, JSON recognition and field resolution,
  buffering, file access, native callers, compiler, ABI or linker.
  In particular the row theorem takes validation flags as inputs.
  Assembly is archived for performance analysis. There is no linked
  instruction proof. The Lean audits allow only the project's standard
  logical axioms.

## Search and promotion

The [public screen](bench.py) tries seven plans, each with a grep and
JSON implementation. The pilot is development history and receives
no vote. The screen tests each pair with [independent oracles](differential.py),
then uses the same fresh-process sampler as the tuner. All seven
round-tripped and passed the query proof. Consequently the public
per-task gap `T_fastest_verified / T_fastest_test_passing - 1` was
zero within that candidate set. Only the selected combination repeated
the full project proof. Each proposal cost about 5.5 s to check and
the combined proof cost 54.515 s. Screening uses six alternating pairs
per workload and two warmups. The greatest geometric mean of median
paired speedups determines the finalist for each executable.

[The evaluator](vote.py) compiles the combined pair from the CLean
snapshot and requires identical hashes to the public search. It
checks output against rg and jq, plus the existing grep, JSON and
tree suites under normal compilation and ASan/UBSan. It freezes source,
binaries, evaluator and policies before drawing a new 128-bit seed and
creating the [holdout](holdout.py). Each tool runs 24 alternating pairs
on each of four unseen inputs. The common checked policy requires
at least 1.02× wall, 1.00× CPU, 0.85× worst and 53 wins. There is an
additional veto for any task with median paired wall speedup below
one on the public or confirmation set. A failed proof or incomplete
vote cannot publish an executable. The process and bbench challenge
measurements follow confirmation and have no role in selection.

[Counter runs](counters.c) collect cycles, retired instructions and
user and system ticks with `proc_pid_rusage`. Their separate binaries
do no work in the vote. The [bandwidth calibration](bandwidth.c)
reads a 192 MiB resident array on one thread. Input bytes divided by
time indicate effective throughput. Physical DRAM traffic is unmeasured.
Inspect the actual uninstrumented target assembly with, for example,
`gzip -dc results/split/cgrep.s.gz` in this directory.

## Filesystem experiment and provenance

The [Darwin experiment](io.c) ran twelve interleaved rounds per mode
after two warmups, once inside the workspace sandbox and once outside.
The regular-file walkers checked path coverage on 191 directories and
2,388 files. Full reads covered 103,357,273 bytes. The mapping diagnostic
touches only one byte per page. The host's best full read took 35.857 ms
with positional reads. Opening and closing alone took 26.795 ms against
the 22.282 ms half-Blood budget. Bulk attributes, size hints and path
opens did not close that gap. The workspace and host observations are
close. They establish a stopping point for those implementations on
this machine, with no general lower bound on filesystem access.

The starting Apple branch was `0a260f4`. Upstream main at `ce0be1b`
incorporates the Linux-specific experimental changes. The Apple baseline
is the [port](../baseline.py) of review main `c024b2c`. The second
control is the promoted four-worker [M4 build](../overlap/README.md).
[Host details](results/diagnostic.json) and [idle samples](results/preflight.txt)
record the native M4, compiler versions, source-built Blood revision
and check before each run. Both one-second samples after the initial
reading had to show at least 85% idle. macOS provided no core pinning.
The original 20-workload harness drains stdout through pipes. bbench
preserves the original pipe or null destination and uses the original
three-way ordering. Additional four-way runs include the control.
All timed commands start fresh processes in strict mode for CLean.
The walker runs with its existing worker limits. Both suites disable
Blood caching and use ordinary corpus files. No indexes, grouped
queries, saved listings or persistent processes contribute to these
scores. Archived Linux and earlier Apple runs remain separate.

## Running a new experiment

Prepare the source-built rivals and datasets as described in
[the Blood README](../../../README.md). The source build requires
the Blood compiler. From `examples/blood`, after `make m4-queries`,
run each timing stage on an idle host.

```sh
make upstream target-tools baseline RIVALS=source
lab=lab/apple/queries
job=$(mktemp -d "$PWD/build/query-trial.XXXXXXXX")
python3 -B "$lab/vote.py" setup "$job"
python3 -B "$lab/vote.py" screen "$job"
python3 -B "$lab/vote.py" prove "$job"
python3 -B "$lab/vote.py" confirm "$job"
sh "$lab/suite.sh" "$job" main-port
sh "$lab/suite.sh" "$job" m4
python3 -B "$lab/query_evidence.py" pack "$job" "$job-archive"
```

For the optional I/O run, use `"$job/io" measure` from `build/corpus`
with `BGREP_NO_CACHE=1` and unset `BGREP_CACHE`, `BGREP_CONFIG_PATH`
and `RIPGREP_CONFIG_PATH`. Keep diagnostics apart from promotion data.
Use a new job for every search. The approval digest belongs to the
reviewer. Generating an archive never changes the reviewed release.
