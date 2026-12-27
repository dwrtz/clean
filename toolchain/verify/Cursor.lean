import Std

/-!
A cursor borrows an immutable, initialized byte span. Its position may be
arbitrary, including beyond the end. A literal also has a live span of
exactly the requested count. No extra sentinel byte is required in either
span. The index and cursor arithmetic uses the 64-bit size_t of cursor.h.
-/
namespace CLean.Cursor

structure State where
  size : UInt64
  pos : UInt64
  data : Fin size.toNat → UInt8

abbrev Literal (count : UInt64) := Fin count.toNat → UInt8

-- These guards and subscript expressions determine both the C spelling
-- and the machine operations. Bounds are tested by subtraction before any
-- offset is added. Equality is allowed for consuming but not for reading.
inductive Rel where | gt | ge

def Rel.c : Rel → String
  | .gt => " > "
  | .ge => " >= "

def Rel.test (r : Rel) (x y : UInt64) : Bool :=
  match r with
  | .gt => decide (y.toNat < x.toNat)
  | .ge => decide (y.toNat ≤ x.toNat)

structure Bounds where
  nonempty : Bool
  invalid : Rel
  exceeds : Rel

def Bounds.c (b : Bounds) (arg : String) : String :=
  (if b.nonempty then "!" ++ arg ++ " || " else "") ++
  "c->pos" ++ b.invalid.c ++ "c->size || " ++ arg ++ b.exceeds.c ++ "c->size - c->pos"

def Bounds.reject (b : Bounds) (s : State) (amount : UInt64) : Bool :=
  (b.nonempty && decide (amount.toNat = 0)) ||
  b.invalid.test s.pos s.size || b.exceeds.test amount (s.size - s.pos)

inductive Index where | pos | offset | sum

def Index.c (arg : String) : Index → String
  | .pos => "c->pos"
  | .offset => arg
  | .sum => "c->pos + " ++ arg

def Index.eval (s : State) (arg : UInt64) : Index → UInt64
  | .pos => s.pos
  | .offset => arg
  | .sum => s.pos + arg

def readBounds : Bounds := ⟨false, .gt, .ge⟩
def spanBounds : Bounds := ⟨true, .gt, .gt⟩
def readIndex : Index := .sum
def nextPos : Index := .sum
def inputIndex : Index := .sum
def literalIndex : Index := .offset

def source : String :=
  r#"#ifndef CLEAN_CURSOR_H
#define CLEAN_CURSOR_H
#include <stddef.h>
#include <stdint.h>

#if SIZE_MAX != UINT64_MAX
#error CLean requires 64-bit size_t
#endif

struct cl_cursor {
    const unsigned char *data;
    size_t size, pos;
};

static inline unsigned cl_read(const struct cl_cursor *c, size_t ahead) {
    if ("# ++ readBounds.c "ahead" ++ ") return 0;\n    return c->data[" ++
  readIndex.c "ahead" ++ r#"];
}

static inline int cl_advance(struct cl_cursor *c, size_t count) {
    if ("# ++ spanBounds.c "count" ++ ") return 0;\n    c->pos = " ++
  nextPos.c "count" ++ r#";
    return 1;
}

static inline int cl_match(struct cl_cursor *c, const char *text, size_t count) {
    if ("# ++ spanBounds.c "count" ++ r#") return 0;
    for (size_t i = 0; i < count; ++i)
        if (c->data["# ++ inputIndex.c "i" ++ "] != (unsigned char)text[" ++
  literalIndex.c "i" ++ r#"]) return 0;
    return cl_advance(c, count);
}
#endif
"#

/-- An invalid memory access gives none, distinct from reading byte zero
or the ordinary rejection of a match. -/
def load {n : Nat} (bytes : Fin n → UInt8) (i : Nat) : Option UInt8 :=
  if h : i < n then some (bytes ⟨i,h⟩) else none

def read (s : State) (ahead : UInt64) : Option UInt8 :=
  if readBounds.reject s ahead then some 0
  else load s.data (readIndex.eval s ahead).toNat

def advance (s : State) (count : UInt64) : Bool × State :=
  if spanBounds.reject s count then (false, s)
  else (true, {s with pos := nextPos.eval s count})

def Fits (s : State) (count : UInt64) : Prop :=
  0 < count.toNat ∧ s.pos.toNat + count.toNat ≤ s.size.toNat

theorem read_guard (s : State) (ahead : UInt64) :
    readBounds.reject s ahead = false ↔ s.pos.toNat + ahead.toNat < s.size.toNat := by
  simp [Bounds.reject, readBounds, Rel.test]
  by_cases h : s.pos.toNat ≤ s.size.toNat
  · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)]
    omega
  · omega

theorem span_guard (s : State) (count : UInt64) :
    spanBounds.reject s count = false ↔ Fits s count := by
  simp [Bounds.reject, spanBounds, Rel.test, Fits]
  by_cases h : s.pos.toNat ≤ s.size.toNat
  · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)]
    omega
  · omega

theorem add_exact {s : State} {offset : UInt64}
    (h : s.pos.toNat + offset.toNat ≤ s.size.toNat) :
    (s.pos + offset).toNat = s.pos.toNat + offset.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h s.size.toNat_lt)]

def ReadSafe (s : State) (ahead : UInt64) : Prop :=
  (s.size.toNat ≤ s.pos.toNat + ahead.toNat ∧ read s ahead = some 0) ∨
  (∃ j : Fin s.size.toNat, j.val = s.pos.toNat + ahead.toNat ∧
    (s.pos + ahead).toNat = j.val ∧ read s ahead = some (s.data j))

theorem read_safe (s : State) (ahead : UInt64) : ReadSafe s ahead := by
  cases h : readBounds.reject s ahead with
  | true =>
    have miss := mt (read_guard s ahead).mpr (by simp [h])
    exact Or.inl ⟨Nat.le_of_not_lt miss, by simp [read, h]⟩
  | false =>
    have inside := (read_guard s ahead).mp h
    have eq := add_exact (Nat.le_of_lt inside)
    refine Or.inr ⟨⟨_,inside⟩,rfl,eq,?_⟩
    simp [read, h, readIndex, Index.eval, eq, load, inside]

def AdvanceSafe (s : State) (count : UInt64) : Prop :=
  (¬ Fits s count ∧ advance s count = (false, s)) ∨
  (Fits s count ∧ (s.pos + count).toNat = s.pos.toNat + count.toNat ∧
    advance s count = (true, {s with pos := s.pos + count}))

theorem advance_safe (s : State) (count : UInt64) : AdvanceSafe s count := by
  cases h : spanBounds.reject s count with
  | true =>
    have miss := mt (span_guard s count).mpr (by simp [h])
    exact Or.inl ⟨miss, by simp [advance, h]⟩
  | false =>
    have room := (span_guard s count).mp h
    exact Or.inr ⟨room, add_exact room.2, by simp [advance, h, nextPos, Index.eval]⟩

theorem progress (s : State) (count : UInt64) (ok : (advance s count).1 = true) :
    s.pos.toNat < (advance s count).2.pos.toNat ∧
    (advance s count).2.pos.toNat ≤ s.size.toNat ∧
    s.size.toNat - (advance s count).2.pos.toNat < s.size.toNat - s.pos.toNat := by
  rcases advance_safe s count with ⟨_, h⟩ | ⟨⟨positive, room⟩, eq, h⟩
  · simp [h] at ok
  · rw [h]
    change s.pos.toNat < (s.pos + count).toNat ∧ (s.pos + count).toNat ≤ s.size.toNat ∧
      s.size.toNat - (s.pos + count).toNat < _
    omega

theorem next_exact {i count : UInt64} (h : i.toNat < count.toNat) :
    (i + 1).toNat = i.toNat + 1 := by
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt]
  exact Nat.lt_of_le_of_lt h count.toNat_lt

/-- Bytewise loop with short-circuit mismatches. Its rank is the remaining
literal length, including when the count equals SIZE_MAX. -/
def loop (s : State) (count : UInt64) (text : Literal count) (i : UInt64) : Option Bool :=
  if _h : i.toNat < count.toNat then
    match load s.data (inputIndex.eval s i).toNat, load text (literalIndex.eval s i).toNat with
    | some x, some y => if x = y then loop s count text (i+1) else some false
    | _, _ => none
  else some true
termination_by count.toNat - i.toNat
decreasing_by rw [next_exact _h]; omega

def matchesAt (s : State) (count : UInt64) (text : Literal count) : Option (Bool × State) := do
  if spanBounds.reject s count then return (false, s)
  if ← loop s count text 0 then return advance s count
  return (false, s)

/-- Independent specification of a matching suffix of the literal. It
uses unbounded arithmetic and every byte, including embedded zeros. -/
def SameFrom (s : State) (count : UInt64) (text : Literal count) (start : Nat) : Prop :=
  ∀ j : Fin count.toNat, start ≤ j.val →
    load s.data (s.pos.toNat + j.val) = some (text j)

theorem loop_safe (s : State) (count : UInt64) (text : Literal count) (i : UInt64)
    (room : s.pos.toNat + count.toNat ≤ s.size.toNat) :
    ∃ ok, loop s count text i = some ok ∧ (ok = true ↔ SameFrom s count text i.toNat) := by
  rw [loop]
  split
  · next inside =>
    have src : s.pos.toNat + i.toNat < s.size.toNat := by omega
    have sum := add_exact (Nat.le_of_lt src)
    have inc := next_exact inside
    let j : Fin count.toNat := ⟨i.toNat, inside⟩
    let k : Fin s.size.toNat := ⟨s.pos.toNat + i.toNat, src⟩
    have readAt : load s.data (s.pos.toNat + j.val) = some (s.data k) :=
      dif_pos src
    simp only [inputIndex, literalIndex, Index.eval, sum, load, dif_pos src, dif_pos inside]
    split
    · next equal =>
      obtain ⟨ok, result, tail⟩ := loop_safe s count text (i+1) room
      refine ⟨ok, result, tail.trans ?_⟩
      constructor
      · intro rest a h
        by_cases eq : a.val = i.toNat
        · have eqj : a = j := Fin.ext eq
          rw [eqj, readAt]
          exact congrArg some equal
        · exact rest a (by omega)
      · intro all a h
        exact all a (by omega)
    · next different =>
      refine ⟨false, rfl, ⟨(by intro h; cases h), ?_⟩⟩
      intro all
      exact False.elim (different (Option.some.inj (readAt.symm.trans (all j (Nat.le_refl _)))))
  · next past =>
    refine ⟨true, rfl, ⟨?_, fun _ => rfl⟩⟩
    intro _ j hj
    have := j.isLt
    omega
termination_by count.toNat - i.toNat
decreasing_by omega

def MatchSafe (s : State) (count : UInt64) (text : Literal count) : Prop :=
  (¬ (Fits s count ∧ SameFrom s count text 0) ∧ matchesAt s count text = some (false, s)) ∨
  (Fits s count ∧ SameFrom s count text 0 ∧
    (s.pos + count).toNat = s.pos.toNat + count.toNat ∧
    matchesAt s count text = some (true, {s with pos := s.pos + count}))

theorem match_safe (s : State) (count : UInt64) (text : Literal count) :
    MatchSafe s count text := by
  cases h : spanBounds.reject s count with
  | true =>
    have miss := mt (span_guard s count).mpr (by simp [h])
    exact Or.inl ⟨fun ok => miss ok.1, by simp [matchesAt, h]⟩
  | false =>
    have room := (span_guard s count).mp h
    obtain ⟨ok, result, same⟩ := loop_safe s count text 0 room.2
    cases ok with
    | false =>
      exact Or.inl ⟨(fun hit => by cases same.mpr hit.2), by simp [matchesAt, h, result]⟩
    | true =>
      refine Or.inr ⟨room, same.mp rfl, add_exact room.2, ?_⟩
      simp [matchesAt, h, result, advance, nextPos, Index.eval]

structure Certified (text : String) : Prop where
  matchesSource : text = source
  reads : ∀ s i, ReadSafe s i
  moves : ∀ s n, AdvanceSafe s n
  progress : ∀ s n, (advance s n).1 = true →
    s.pos.toNat < (advance s n).2.pos.toNat ∧
    (advance s n).2.pos.toNat ≤ s.size.toNat ∧
    s.size.toNat - (advance s n).2.pos.toNat < s.size.toNat - s.pos.toNat
  matchesLiteral : ∀ s n literal, MatchSafe s n literal

theorem certified : Certified source :=
  ⟨rfl, read_safe, advance_safe, progress, match_safe⟩

end CLean.Cursor
