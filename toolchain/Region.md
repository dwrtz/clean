# Checked ownership of a reusable allocation

Import `Region` and open `CLean.Region` to use the executable Lean model.
A block represents one allocation slot. Give simultaneously live slots
different numeric IDs. A handle identifies a slot, allocation generation
and half-open interval of elements. Only the current state determines
whether a handle is active.

~~~lean
import Region
open CLean.Region

def edit : Option (Array Nat) := do
  let (b, all) ← allocate (empty 42) 4 0
  let (b, left, right) ← splitAt b all 2
  let b ← write b left 1 5
  let b ← write b right 0 9
  let (b, all) ← join b left right
  let _ ← free b all
  pure b.cells

#guard edit = some #[0, 5, 9, 0]
~~~

Each operation returns an optional result. A caller threads the returned
state through successful updates and keeps the previous state on failure.
A vacant block has no cells. Allocation requires a positive element count,
initializes every element, and advances the generation. The generation
cannot wrap in the model.

Splitting inserts a cut strictly inside the interval. The resulting handles
own consecutive subintervals. The parent becomes inactive until its
interval is restored. Joining requires two active, adjacent handles in
increasing order and removes their common cut. Either operation leaves
the cells unchanged. Checked reads and writes take a relative element
index. Freeing requires one active handle spanning the entire allocation.

## Which facts to use

| Property | Lean declarations |
| --- | --- |
| Allocation initializes cells and cannot overwrite a live block | allocated, busy, allocate_free |
| Distinct active handles are disjoint | separate |
| A split covers the parent and preserves relative reads | split_valid, split_reads |
| Join consumes both children and can undo a split | joined, rejoin |
| Other owners survive changes to the partition | split_frame, join_frame |
| Access succeeds exactly for an active handle and in-range index | read_iff, write_iff, bounded, past_end |
| Writing preserves access rights and other addresses | write_access, read_after_write, frame, other_owner |
| Free excludes other active owners and prohibits reuse of the released handle | no_alias_at_free, no_double_free, no_use_after_free, reused |
| Invalid slot IDs and retired generations fail | wrong_slot, stale, never_revives |
| An accepted element index fits in a 64-bit sum when the capacity fits | index64 |

`History` composes successful allocations, splits, joins, writes and
releases. Reads and failures use the identity transition. The theorem
`never_revives` covers any subsequent history, including reallocation
at the original size and repeated partitioning. It covers handles from
older generations even if their particular partition was absent at free.

## Applying the model to C

Use the proofs as contracts for a specific allocator or data structure.
The implementation still has to establish that distinct slot IDs represent
disjoint storage, each access uses the latest state, and address and size
computations fit the chosen machine widths. Include byte scaling, alignment,
generation exhaustion, allocation failure, and synchronization when relevant.
An implementation with finite generations can retire a slot before wrap.

This is a Lean reference model. It does not instrument C or establish that
an arbitrary allocator implements these transitions. Handles are ordinary
copyable values. Copies of the same handle can alias and an interval restored
by a later join in the same generation becomes active again. The disjointness
proof applies to distinct active intervals. A client must also prove eventual
release to claim absence of leaks.

The [executable tests](tests/RegionCases.lean) cover boundary failures,
partial and repeated release, nested splitting and joining, writes to
independent spans, stale handles and same-size reuse.

## Lending a span to a verified C procedure

Import `Borrow` to connect one active interval of UInt64 elements to one
named pointer field in a procedure state. With an ownership proof, use
`view live "data" s` and `projected live "data" s` to construct the
state and its correspondence proof. When checking an untrusted handle, use
`borrow` instead. It rejects stale, inactive or mismatched handles.

The correspondence proof provides the following operations.

- `Models.get` relates loads and failed index expressions to region reads.
- `Models.store_iff` characterizes successful stores. `Models.matches_store`
  identifies the exact checked region write for a particular procedure step.
- `Models.run` lifts an execution, including calls and loops.
  `Models.total` applies an existing procedure contract and its precondition.
- `Effect.frame` proves every distinct active interval retains ownership
  and its original values. Other pointer fields in the procedure must
  represent storage independent of the entire modelled block.

[BorrowFill.lean](../examples/procedure/BorrowFill.lean) applies this result
to the checked reverse-fill procedure. It proves that every cell in the
requested prefix of a borrowed interval receives the selected value.
Indices are relative to the interval even at nonzero physical offsets.
Run the complete project with a fresh output directory.

~~~sh
./build/clean verify examples/project.clean build/region-fill
~~~

See [BorrowCases.lean](tests/BorrowCases.lean) for executable checks
including invalid borrows, failed index and value expressions, and
preserving a second handle during a write.
