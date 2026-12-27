import Std

/-!
Fixed-size identifier records and a bounded table of parameter names. The
model distinguishes an attempted invalid access (outer `none`) from an
ordinary rejection (a false return or a null pointer). Unwritten character
slots may have arbitrary contents, including uninitialized bytes.
-/
namespace CLean.Names

def width : Nat := 64
def capacity : Nat := 16
abbrev Name := Fin width → Option UInt8
structure Table where
  used : UInt32
  items : Fin capacity → Name

/-! The three instruction forms use the same typed guards and indices for
C rendering and execution. The character buffer has no used-count field. -/
inductive Area where | chars | names
inductive Index : Area → Type where
  | i : Index a
  | next : Index a
  | last : Index .chars
  | used : Index .names
  | limit : Index .names

def Index.render : Index a → String
  | .i => "i"
  | .next => "i + 1u"
  | .last => "CL_WIDTH - 1u"
  | .used => "a->used"
  | .limit => "CL_ARGS"

def Index.eval (i used : UInt32) : Index a → UInt32
  | .i => i
  | .next => i + 1
  | .last => UInt32.ofNat width - 1
  | .used => used
  | .limit => UInt32.ofNat capacity

inductive Guard (a : Area) where
  | ge (l r : Index a)
  | gt (l r : Index a)
  | either (l r : Guard a)

def Guard.render : Guard a → String
  | .ge l r => l.render ++ " >= " ++ r.render
  | .gt l r => l.render ++ " > " ++ r.render
  | .either l r => l.render ++ " || " ++ r.render

def Guard.test (i used : UInt32) : Guard a → Bool
  | .ge l r => decide ((r.eval i used).toNat ≤ (l.eval i used).toNat)
  | .gt l r => decide ((r.eval i used).toNat < (l.eval i used).toNat)
  | .either l r => l.test i used || r.test i used

structure Put where
  reject : Guard .chars
  pos : Index .chars
  terminator : Index .chars
structure Define where
  reject : Guard .names
  slot : Index .names
  count : Index .names
structure Lookup where
  reject : Guard .names
  slot : Index .names

def put : Put := ⟨.ge .i .last, .i, .next⟩
def define : Define := ⟨.ge .i .limit, .i, .next⟩
def lookup : Lookup := ⟨.either (.gt .used .limit) (.ge .i .used), .i⟩

def Put.render (p : Put) : String :=
  "static inline int cl_put(struct cl_name *a, uint32_t i, char c) {\n" ++
  "    if (" ++ p.reject.render ++ ") return 0;\n" ++
  "    a->text[" ++ p.pos.render ++ "] = c;\n" ++
  "    a->text[" ++ p.terminator.render ++ "] = 0;\n" ++
  "    return 1;\n}\n"

def Define.render (p : Define) : String :=
  "static inline int cl_define(struct cl_names *a, struct cl_name n) {\n" ++
  "    uint32_t i = a->used;\n" ++
  "    if (" ++ p.reject.render ++ ") return 0;\n" ++
  "    a->items[" ++ p.slot.render ++ "] = n;\n" ++
  "    a->used = " ++ p.count.render ++ ";\n" ++
  "    return 1;\n}\n"

def Lookup.render (p : Lookup) : String :=
  "static inline const char *cl_lookup(const struct cl_names *a, uint32_t i) {\n" ++
  "    if (" ++ p.reject.render ++ ") return NULL;\n" ++
  "    return a->items[" ++ p.slot.render ++ "].text;\n}\n"

def source : String :=
  "#define CL_WIDTH " ++ toString width ++ "u\n#define CL_ARGS " ++ toString capacity ++ "u\n\n" ++
  "struct cl_name { char text[CL_WIDTH]; };\nstruct cl_names {\n" ++
  "    uint32_t used;\n    struct cl_name items[CL_ARGS];\n};\n\n" ++
  put.render ++ "\n" ++ define.render ++ "\n" ++ lookup.render

def Put.run (p : Put) (s : Name) (i : UInt32) (c : UInt8) : Option (Bool × Name) :=
  if p.reject.test i 0 then some (false, s)
  else
    let pos := (p.pos.eval i 0).toNat
    let stop := (p.terminator.eval i 0).toNat
    if pos < width ∧ stop < width then
      some (true, fun j => if j.val = stop then some 0 else if j.val = pos then some c else s j)
    else none

def Define.run (p : Define) (s : Table) (n : Name) : Option (Bool × Table) :=
  let i := s.used
  if p.reject.test i s.used then some (false, s)
  else
    let slot := (p.slot.eval i s.used).toNat
    if slot < capacity then
      some (true, ⟨p.count.eval i s.used, fun j => if j.val = slot then n else s.items j⟩)
    else none

def Lookup.run (p : Lookup) (s : Table) (i : UInt32) : Option (Option Name) :=
  if p.reject.test i s.used then some none
  else
    let slot := (p.slot.eval i s.used).toNat
    if h : slot < capacity then some (some (s.items ⟨slot, h⟩)) else none

def PutSafe (s : Name) (i : UInt32) (c : UInt8) (r : Option (Bool × Name)) : Prop :=
  (width - 1 ≤ i.toNat ∧ r = some (false, s)) ∨
  (i.toNat + 1 < width ∧ (i + 1).toNat = i.toNat + 1 ∧
    ∃ t, r = some (true, t) ∧ ∀ j : Fin width,
      t j = if j.val = i.toNat + 1 then some 0 else if j.val = i.toNat then some c else s j)

theorem put_safe (s : Name) (i : UInt32) (c : UInt8) : PutSafe s i c (put.run s i c) := by
  simp only [put, Put.run, Guard.test, Index.eval, decide_eq_true_eq]
  change PutSafe s i c (if width - 1 ≤ i.toNat then _ else _)
  split
  · next h => exact .inl ⟨h, rfl⟩
  · next h =>
    have room : i.toNat + 1 < width := by omega
    have exactAdd : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt32.toNat_add, Nat.mod_eq_of_lt]
      · rfl
      · exact Nat.lt_trans room (by decide)
    rw [exactAdd, if_pos (show i.toNat < width ∧ i.toNat + 1 < width by omega)]
    exact .inr ⟨room, exactAdd, _, rfl, fun _ => rfl⟩

def DefineSafe (s : Table) (n : Name) (r : Option (Bool × Table)) : Prop :=
  (capacity ≤ s.used.toNat ∧ r = some (false, s)) ∨
  (s.used.toNat < capacity ∧ ∃ t, r = some (true, t) ∧ t.used.toNat = s.used.toNat + 1 ∧
    ∀ j : Fin capacity, t.items j = if j.val = s.used.toNat then n else s.items j)

theorem define_safe (s : Table) (n : Name) : DefineSafe s n (define.run s n) := by
  simp only [define, Define.run, Guard.test, Index.eval, decide_eq_true_eq]
  change DefineSafe s n (if capacity ≤ s.used.toNat then _ else _)
  split
  · next h => exact .inl ⟨h, rfl⟩
  · next h =>
    have room := Nat.lt_of_not_le h
    rw [if_pos room]
    refine .inr ⟨room, _, rfl, ?_, fun _ => rfl⟩
    change (s.used + 1).toNat = s.used.toNat + 1
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt]
    · rfl
    · exact Nat.lt_of_le_of_lt room (by decide)

def LookupSafe (s : Table) (i : UInt32) (r : Option (Option Name)) : Prop :=
  ((capacity < s.used.toNat ∨ s.used.toNat ≤ i.toNat) ∧ r = some none) ∨
  (s.used.toNat ≤ capacity ∧ i.toNat < s.used.toNat ∧
    ∃ j : Fin capacity, j.val = i.toNat ∧ r = some (some (s.items j)))

theorem lookup_safe (s : Table) (i : UInt32) : LookupSafe s i (lookup.run s i) := by
  simp only [lookup, Lookup.run, Guard.test, Index.eval, Bool.or_eq_true, decide_eq_true_eq]
  change LookupSafe s i (if capacity < s.used.toNat ∨ s.used.toNat ≤ i.toNat then _ else _)
  split
  · next h => exact .inl ⟨h, rfl⟩
  · next h =>
    have inside : i.toNat < capacity := by omega
    rw [dif_pos inside]
    exact .inr ⟨by omega, by omega, ⟨i.toNat, inside⟩, rfl, rfl⟩

/-- Every byte below the cursor has been initialized, regardless of the
previous contents of the buffer. A successful write also leaves a NUL
immediately following the new prefix. -/
def Initialized (s : Name) (xs : List UInt8) : Prop :=
  ∀ j : Fin width, j.val < xs.length → s j = xs[j.val]?

def Terminated (s : Name) (xs : List UInt8) : Prop :=
  xs.length < width ∧ Initialized s xs ∧ ∀ j : Fin width, j.val = xs.length → s j = some 0

theorem put_prefix (s : Name) (i : UInt32) (xs : List UInt8) (c : UInt8)
    (init : Initialized s xs) (cursor : i.toNat = xs.length) (room : xs.length + 1 < width) :
    ∃ t, put.run s i c = some (true, t) ∧ Terminated t (xs ++ [c]) := by
  rcases put_safe s i c with ⟨_, _⟩ | ⟨_, _, t, step, slots⟩
  · omega
  · refine ⟨t, step, by simpa, ?_, ?_⟩
    · intro j hj
      simp only [List.length_append, List.length_singleton] at hj
      rw [slots, cursor, if_neg (by omega)]
      by_cases h : j.val < xs.length
      · rw [if_neg (by omega), init j h, List.getElem?_append_left h]
      · rw [if_pos (by omega), List.getElem?_append_right (by omega),
            show j.val - xs.length = 0 by omega]
        rfl
    · intro j hj
      rw [slots, cursor, if_pos (by simpa using hj)]

/-- Sequence of checked writes performed by the identifier scanner. -/
def fill (s : Name) (i : UInt32) : List UInt8 → Option Name
  | [] => some s
  | c :: cs => do
    let (true, t) ← put.run s i c | none
    fill t (i + 1) cs

theorem fill_prefix (s : Name) (i : UInt32) (xs ys : List UInt8)
    (init : Initialized s xs) (cursor : i.toNat = xs.length)
    (room : xs.length + ys.length < width) (nonempty : ys ≠ []) :
    ∃ t, fill s i ys = some t ∧ Terminated t (xs ++ ys) := by
  induction ys generalizing xs s i with
  | nil => contradiction
  | cons c cs ih =>
    simp only [List.length_cons] at room
    obtain ⟨t, step, ht⟩ := put_prefix s i xs c init cursor (by omega)
    simp only [fill, step, Option.bind_eq_bind, Option.bind_some]
    by_cases h : cs = []
    · subst cs
      exact ⟨t, rfl, ht⟩
    · have next : (i + 1).toNat = (xs ++ [c]).length := by
        rw [UInt32.toNat_add, Nat.mod_eq_of_lt]
        · simp [cursor]
        · have bound : width < 2^32 := by decide
          change i.toNat + 1 < 2^32
          omega
      simpa using ih t (i + 1) (xs ++ [c]) ht.2.1 next (by simp; omega) h

theorem identifier (s : Name) (xs : List UInt8) (nonempty : xs ≠ []) (room : xs.length < width) :
    ∃ t, fill s 0 xs = some t ∧ Terminated t xs := by
  simpa using fill_prefix s 0 [] xs (by simp [Initialized]) rfl (by simpa) nonempty

/-- Only the published prefix must contain initialized, terminated names.
A successful lookup may safely return a pointer into that prefix. -/
def Valid (s : Table) : Prop :=
  s.used.toNat ≤ capacity ∧
    ∀ j : Fin capacity, j.val < s.used.toNat → ∃ xs, Terminated (s.items j) xs

theorem define_valid (s : Table) (n : Name) (xs : List UInt8)
    (hs : Valid s) (hn : Terminated n xs) :
    ∃ ok t, define.run s n = some (ok, t) ∧ Valid t := by
  rcases define_safe s n with ⟨_, same⟩ | ⟨room, t, step, used, slots⟩
  · exact ⟨false, s, same, hs⟩
  · refine ⟨true, t, step, by omega, ?_⟩
    intro j hj
    rw [slots]
    split
    · exact ⟨xs, hn⟩
    · exact hs.2 j (by omega)

theorem lookup_valid (s : Table) (i : UInt32) (n : Name)
    (hs : Valid s) (hit : lookup.run s i = some (some n)) : ∃ xs, Terminated n xs := by
  rcases lookup_safe s i with ⟨_, miss⟩ | ⟨_, inside, j, eq, found⟩
  · rw [hit] at miss
    cases miss
  · rw [hit] at found
    have same := Option.some.inj (Option.some.inj found)
    rw [same]
    exact hs.2 j (by omega)

/-- Bind the concrete C source and the semantics of the very instructions
rendered above. This includes failed operations on corrupt counts. -/
structure Certified (text : String) : Prop where
  matchesSource : text = source
  writes : ∀ s i c, PutSafe s i c (put.run s i c)
  appends : ∀ s n, DefineSafe s n (define.run s n)
  reads : ∀ s i, LookupSafe s i (lookup.run s i)
  complete : ∀ s xs, xs ≠ [] → xs.length < width →
    ∃ t, fill s 0 xs = some t ∧ Terminated t xs
  preserves : ∀ s n xs, Valid s → Terminated n xs →
    ∃ ok t, define.run s n = some (ok, t) ∧ Valid t
  terminated : ∀ s i n, Valid s → lookup.run s i = some (some n) →
    ∃ xs, Terminated n xs

theorem certified : Certified source :=
  ⟨rfl, put_safe, define_safe, lookup_safe, identifier, define_valid, lookup_valid⟩

end CLean.Names
