# Incremental verification and graph schedules

The [graph optimizer](graph/opt.py) accepts an independently reviewed
scalar program, explores schedules on Apple Silicon, and selects a
standalone header using fresh data. It also runs the previous
[numerical kernels](Numeric.md) with the new verifier. Neither path adds
Lean calls to the kernel.

## Fresh checkout

Use arm64 macOS, Apple Clang, Python 3.10 or later and the repository's
pinned Lean toolchain. Start at the repository root.

```sh
export CC=clang HOST_CC=clang LEAN="$(elan which lean)"
make graph-check
make graph-replay
```

The first target exercises proof ordering, both audit paths, source and
schedule mutations, cache invalidation, native oracle comparisons,
ASan/UBSan and archive tampering. It compiles every verified header alone,
checks undefined symbols and rejects fused floating-point instructions
in the resulting assembly. The second reconstructs the frozen
candidates and **cold** proofs for every attempted certificate in the
[study](../examples/graphs/RESULTS.md). It recompiles the tested C,
regenerates the samples, checks the answers and rescores the saved
timings. It neither replaces the recorded durations nor draws new
confirmation data. Use `python3 -B examples/graphs/report.py --check`
to reconstruct headers, check archive consistency and rescore without
repeating the native and proof work.

### Run a new election

Choose fresh paths for job and archive. The following commands run a new
comparison, then replay the compact archive from scratch.

```sh
make build/clean
python3 -B toolchain/graph/opt.py examples/graphs/dense --frozen \
    --out build/my-layer --pack build/my-layer-pack --budget 180
python3 -B toolchain/graph/opt.py examples/graphs/dense --frozen \
    --replay build/my-layer-pack --reprove
```

The driver takes three CPU samples from `top`. Pass `--diagnostic` to run
without CPU sampling and force KEEP. A trusted evaluator can supply
three just-recorded lines from `top -l 3 -s 1 -n 0 | grep 'CPU usage'`
with `--load FILE`. The evaluator is responsible for the provenance and
freshness of these samples. `--workers 1` excludes parallel plans.
`--exhaustive` checks every test-passing implementation. `--numeric`
uses the earlier numerical search and its exact contract.

```sh
python3 -B toolchain/graph/opt.py examples/numeric/matrix --numeric \
    --frozen --exhaustive --out build/full-matrix
python3 -B toolchain/graph/opt.py examples/numeric/distances --frozen \
    --plan if:depth:32:panel:depth,64,4,1 --out build/my-distance
python3 -B toolchain/graph/opt.py examples/graphs/wave --frozen \
    --plan maps,fuse,cell,64,4,1 --plan maps,fuse,plane,128,8,2 \
    --out build/my-wave
```

Each `--plan` adds one challenger in place of the default pool. The
incumbent stays fixed. An arm is `plain`, `panel`,
`depth,tile,strip,workers` or `maps,fusion,layout,tile,strip,workers`.
Use `fuse` or `split` for fusion and `plane` or `cell` for layout.
`if:axis:cut:small:large` picks the first arm below the cut and the
second at or above it. The axis is `rows`, `cols` or `depth`.
Each arm must be legal even when the chosen suite never takes it.
The default transfer election fixes a two-worker limit. Use the
one-worker option for single-thread comparisons.

## Verification costs

The [line certificate](graph/Lines.lean) preserves the original
`String.intercalate` result by induction. The right-associated
construction visits each line without re-appending the accumulated
prefix. The Lean kernel checks equality of the full captured strings
using `decide +kernel`. The source hash is used for identity. No
native-decision axiom is admitted.

[Session](graph/verify.py) builds and audits the generic library once
and the owner proposition once per configuration. It mounts only its
own freshly built objects in a private checker directory. Content
identities cover the generic proofs and their source dependencies,
verifier and audit requirements, Lean executable and version, toolchain
pin, goal, input C, initial proof and compiler flags. The graph engine
fingerprint also pins the earlier numerical, scheduling and scan
machinery. Reuse checks object contents against in-memory digests.
The session assumes a stable trusted installation, including Lean's
standard library and dynamic dependencies. Cache objects are discarded
when it ends. A new process never accepts a cache directory from an
earlier run. The candidate-dependent check always runs.

Two [public CLean project](Projects.md) modes check the same goal.

* The incremental consumer accepts typed schedule data, generates a
  fixed theorem with no premises and pins the entire assembled module,
  including the driver-quoted captured C. It uses the Apple launcher's
  seed with the session's audited imports and `audit-embedded` for the
  exact one-theorem report. The trusted consumer owns the theorem type,
  template and assembly. An edited certificate is rejected before use.
  A live incremental recipe depends on its session and cannot be used
  by itself after that session closes.
* Cold replay assembles the shared library, owner, scalar C and proposed
  C in a fresh project. A separate proof module supplies the certificate.
  After import, `oblige` independently checks its declaration, origin and
  exact application to the three captured constants. Both modes enforce
  the normal axiom allowlist. The archive stores certificates and
  receipts, never imported object files. Cold replay is the review path
  for a release.

The two verification paths have different overheads. The cost experiment
includes the change to a pinned embedded audit on the incremental path.
Run the same six historical projects on your machine with fresh output
paths. Use `cold` to check all candidates with the new linear renderer
and a full independent audit per candidate.

```sh
for mode in legacy all ranked cold; do
    python3 -B toolchain/graph/cost.py "$mode" "build/cost-$mode.json"
done
```

The report reconstructs the archived runner fingerprint with the extra
final newline present at measurement time. Only that trailing blank line
changed before the first commit. The Lean sources are byte-identical.
The historical inputs and earlier raw rows remain fixed. No transfer
holdout is used for this cost experiment. The archived original pass
timed the 36 projects in source order. The comparison command visits
the same sources in screening order. A proof time is the elapsed
verification call including snapshot checks. In the new modes the
first call pays for compilation of shared modules and totals include
session initialization. Proposal generation, native compilation and
execution are separate. A single measurement is a point estimate.

## Add a graph

Copy [center](../examples/graphs/center). The programmer specifies
`Goal.lean` independently. `graph.txt` gives the proposal generator the
graph in topological order. Number instructions from zero. The last
line lists one to four output indices. Use one instruction per line.

| Instruction | Result |
|---|---|
| `read plane position` | Load one of six image planes at `here`, `west`, `east`, `north`, `south`, `half` or `halfNext` |
| `width`, `odd`, `constant n` | Column count, parity of column index, or an integer in 0…65536 converted to binary32 |
| `abs i`, `neg i`, `sqrt i`, `exp i` | Unary operation on a previous value |
| `add i j`, `sub i j`, `mul i j`, `div i j`, `max i j`, `min i j` | Binary operation in the given order |
| `dense`, `sparse` | Ordered dot product with one dense or CSR row |
| `sum i`, `maximum i` | Reduce the previous vector from left to right and broadcast the result |
| `output i ...` | Publish the named vectors in plane order |

Use `python3 -B toolchain/graph/scalar.py path/to/graph.txt` to print a
canonical scalar header. Review it against the independent goal. Supply
`oracle.h` with `PLANES` and a separate C implementation of
`oracle(const CleanView *, float *)`. The test compares all output bytes.
`suite.json` maps dimension strings `RxNxK` to
`6 + 4*(6*R*N + (R+N)*K)` bytes. The first six bytes store the three
little-endian 16-bit extents. The rest generate bounded finite floats.
The harness also builds CSR metadata from the right matrix, including
empty rows. The butterfly example takes arbitrary complex multipliers.
Unit-circle twiddles specialize it to one FFT stage.

## Storage, arithmetic and scope

* The graph interface uses 64-bit size_t, binary32 storage, and at most
  512 rows, columns and depth steps. Up to 32 nodes use at most 64 KiB
  of private row storage per worker. Provide sufficient stack. Empty
  row or column extents return without data access. Depth zero yields
  a zero dense dot. Inputs, metadata and outputs are separate live
  objects. No concurrent mutation is allowed.
* `image` holds six adjacent R-by-N row-major planes. Horizontal and
  vertical neighbors clamp at the edge. For 2× interpolation the first
  ceil(N/2) cells in each N-wide row hold the input. `lhs` is R-by-K,
  `rhs` is N-by-K. Sparse inputs have N+1 nondecreasing offsets from
  zero to nnz, nnz initialized indices below K and nnz initialized
  values. The output has one R-by-N plane per result. Unused input
  fields need no storage. Buffers must be aligned, live and large
  enough for the stated extents.
* Use the specified strict flags, round-to-nearest, gradual underflow
  and no traps. Supply finite data and finite defined intermediate
  operations. The model preserves the exact order of deterministic
  target arithmetic, including library calls. Only output bits are
  observable. Flags, errno and timing are outside the contract. The
  [earlier forward-error proof](Numeric.md) covers its binary32
  dot-product model. It gives no accuracy bound for expf or sqrtf.
* The [graph proof](graph/Graph.lean) establishes prior definitions,
  ordered barrier semantics, pointwise fusion equivalence, bounded
  intermediate slots, layout injectivity, row and tile coverage,
  disjoint worker partitions and legality of both dispatch branches.
  The dense and sparse primitives receive the same ordered terms in
  both schedules. Address lemmas assume valid supplied extents and
  CSR metadata. The [renderer](graph/Code.lean) selects only the
  supported loop, access and arithmetic templates.
* The metric extension supports canonical rank-three byte dot and
  squared-distance inputs under the [numeric storage limits](Numeric.md).
  Its horizontal vectors require both innermost accesses to have unit
  stride. Two eight-product widening sums per vector, with scalar
  cleanup, partition the original exact sum. The panel arm uses the
  existing checked packing chain. No floating-point reassociation
  is enabled.
* The checked source must match the renderer. The correspondence of
  its templates to the abstract operations, the C compiler, ABI,
  intrinsic and library behavior, allocator, hardware and callers are
  trusted. Parallel execution also assumes normal pthread creation,
  inherited arithmetic settings, join semantics and no cancellation.
  Creation failure falls back to the caller running both ranges.
  A join error aborts. The proof covers the partition and per-row
  computation. It is not a proof of the C memory model, OS scheduler
  or linked instructions.

The [study plan](../examples/graphs/PLAN.md) fixes selection and
confirmation. Screened sources without an attempted proof are marked
skipped. Only verified arms reach confirmation. A failed proof advances
to the next screened source. An unsuccessful confirmation keeps the
incumbent. Timing ranks use the measured binary built from the same
captured inputs. Digests support consistency checks inside reviewed
archives. They do not authenticate replacement of the entire study.
Run only reviewed projects in a trusted directory. C, Lean and Python
execute locally.
