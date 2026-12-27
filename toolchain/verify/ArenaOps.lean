import Arena

/-!
A restricted C profile. An append publishes a complete record, a lookup
borrows a live slot, and a recursive call can only pass the current index
as the new limit. The same comparison operators, field selectors and
ordered edges drive the C spelling and the executable semantics below.
-/
namespace CLean.ArenaC
open Arena

inductive Rel where | gt | ge

def Rel.test (r : Rel) (a b : Nat) : Bool :=
  match r with
  | .gt => decide (b < a)
  | .ge => decide (b ≤ a)

def Rel.c : Rel → String
  | .gt => " > "
  | .ge => " >= "

inductive Field where | x | y | z

def Field.c : Field → String
  | .x => "x" | .y => "y" | .z => "z"

def Field.read (n : Record) : Field → Nat
  | .x => n.x.toNat | .y => n.y.toNat | .z => n.z.toNat

structure Edge where
  field : Field
  phase : Nat
  active : Rel
  invalid : Rel

def edges : List Edge :=
  [⟨.x, 1, .ge, .ge⟩, ⟨.y, 2, .ge, .ge⟩, ⟨.z, 3, .ge, .ge⟩]

def full : Rel := .ge
def corrupt : Rel := .gt
def outside : Rel := .ge
def excessive : Rel := .gt
def nondecreasing : Rel := .ge

def Edge.enabled (e : Edge) (n : Record) := e.active.test n.arity.toNat e.phase

def Edge.bad (e : Edge) (n : Record) (i : Nat) :=
  e.enabled n && e.invalid.test (e.field.read n) i

def Edge.guardC (e : Edge) : String :=
  "(n.arity" ++ e.active.c ++ toString e.phase ++ "u && n." ++ e.field.c ++ e.invalid.c ++ "i)"

def Edge.callC (e : Edge) : String :=
  "    if (n->arity" ++ e.active.c ++ toString e.phase ++ "u) {\n" ++
  "        if (!cl_walk(a, n->" ++ e.field.c ++ ", i, visit, ctx)) return 0;\n" ++
  "        visit(ctx, n, " ++ toString e.phase ++ "u);\n    }\n"

variable {cap : Nat}

def denied (s : State cap) (n : Record) : Bool :=
  full.test s.used.toNat cap || excessive.test n.arity.toNat 3 ||
    edges.any (fun e => e.bad n s.used.toNat)

def absent (s : State cap) (i : Nat) : Bool :=
  corrupt.test s.used.toNat cap || outside.test i s.used.toNat

theorem checkStore (s : State cap) (n : Record) :
    denied s n = false ↔ permittedStore s n := by
  simp [denied, full, excessive, edges, Edge.bad, Edge.enabled, Field.read, Rel.test,
    permittedStore, Record.Valid]
  omega

theorem checkGet (s : State cap) (i : Nat) :
    absent s i = false ↔ permittedGet s i := by
  simp [absent, corrupt, outside, Rel.test, permittedGet]

/-- No out-of-bounds operation is treated as a successful write. An
    authorized operation must establish the subscript bound before use. -/
theorem write_index (s : State cap) (n : Record) (h : denied s n = false) :
    s.used.toNat < cap := ((checkStore s n).mp h).1

def append (s : State cap) (n : Record) : Nat × State cap :=
  if denied s n then (cap, s)
  else (s.used.toNat, ⟨s.used + 1, fun j => if j.val = s.used.toNat then n else s.nodes j⟩)

theorem append_eq (s : State cap) (n : Record) : append s n = store s n := by
  unfold append store
  cases h : denied s n <;> simp [← checkStore, h]

def lookup (s : State cap) (i : Nat) : Option Record :=
  if h : absent s i = false then
    let allowed := (checkGet s i).mp h
    some (s.nodes ⟨i, Nat.lt_of_lt_of_le allowed.2 allowed.1⟩)
  else none

theorem lookup_eq (s : State cap) (i : Nat) : lookup s i = get s i := by
  unfold lookup Arena.get
  by_cases h : absent s i = false
  · rw [dif_pos h, dif_pos ((checkGet s i).mp h)]
  · rw [dif_neg h, dif_neg (mt (checkGet s i).mpr h)]

def runEdges (i : Nat) (n : Record) (recur : Nat → Result) : Result :=
  edges.foldl (fun r e => if e.enabled n then
      r.resume i e.phase (fun _ => recur (e.field.read n)) else r)
    ⟨true, [(i, 0)]⟩

theorem runEdges_eq (i : Nat) (n : Record) (recur : Nat → Result) :
    runEdges i n recur = children i n recur := by
  simp [runEdges, edges, Edge.enabled, Rel.test, Field.read, children]

/-- No assumption on stored child indices is needed for termination.
    The test happens before a read, before a callback and before recursion. -/
def traverse (s : State cap) (i limit : Nat) : Result :=
  if nondecreasing.test i limit then failed
  else
    match lookup s i with
    | none => failed
    | some n =>
      if excessive.test n.arity.toNat 3 then failed
      else runEdges i n (fun j => traverse s j i)
termination_by limit
decreasing_by
  simp [nondecreasing, Rel.test] at *
  omega

theorem traverse_eq (s : State cap) (i limit : Nat) :
    traverse s i limit = walk s i limit := by
  induction limit using Nat.strongRecOn generalizing i with
  | ind limit ih =>
    rw [traverse, walk, lookup_eq]
    by_cases hl : i < limit
    · simp only [nondecreasing, Rel.test, decide_eq_true_eq, if_neg (Nat.not_le.mpr hl),
        if_pos hl, runEdges_eq, ih i hl]
      cases get s i with
      | none => rfl
      | some n =>
        simp only [excessive, decide_eq_true_eq]
        split <;> split <;> first | rfl | omega
    · simp [nondecreasing, Rel.test, Nat.le_of_not_lt hl, hl]

def render (cap : Nat) : String :=
  r#"#ifndef CLEAN_ARENA_H
#define CLEAN_ARENA_H
#include <stdint.h>
#include <stddef.h>
#define CL_CAPACITY "# ++ toString cap ++ r#"u

struct cl_record {
    uint64_t value;
    uint32_t x, y, z;
    uint16_t op;
    uint8_t condition, arity;
};
struct cl_arena {
    uint32_t used;
    struct cl_record nodes[CL_CAPACITY];
};

static inline void cl_reset(struct cl_arena *a) {
    a->used = 0u;
}

static inline uint32_t cl_store(struct cl_arena *a, struct cl_record n) {
    uint32_t i = a->used;
    if (i"# ++ full.c ++ "CL_CAPACITY || n.arity" ++ excessive.c ++ "3u ||\n        " ++
  String.intercalate " ||\n        " (edges.map Edge.guardC) ++ r#") return CL_CAPACITY;
    a->nodes[i] = n;
    a->used = i + 1u;
    return i;
}

static inline const struct cl_record *cl_get(const struct cl_arena *a, uint32_t i) {
    if (a->used"# ++ corrupt.c ++ "CL_CAPACITY || i" ++ outside.c ++ r#"a->used) return NULL;
    return &a->nodes[i];
}

typedef void (*cl_visit)(void *, const struct cl_record *, uint32_t);

static inline int cl_walk(const struct cl_arena *a, uint32_t i, uint32_t limit,
                          cl_visit visit, void *ctx) {
    if (i"# ++ nondecreasing.c ++ r#"limit) return 0;
    const struct cl_record *n = cl_get(a, i);
    if (!n || n->arity"# ++ excessive.c ++ r#"3u) return 0;
    visit(ctx, n, 0u);
"# ++ String.join (edges.map Edge.callC) ++ "    return 1;\n}\n\n"

end CLean.ArenaC
