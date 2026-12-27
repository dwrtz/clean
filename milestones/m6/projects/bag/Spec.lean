-- A fixed-capacity bag has a live prefix. Unused words in the backing
-- allocation are outside its contents but still part of the exact state.
def fits (b : Obj) : Prop :=
  b.f_len ≤ b.f_cap ∧ b.f_cap ≤ b.f_data.size

def hit (value query : Nat) : Nat := if value = query then 1 else 0

def tally (buf : Buf) (query : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => tally buf query n + hit (buf.data n) query

def count (b : Obj) (query : Nat) : Nat := tally b.f_data query b.f_len

-- A nonempty bag with a duplicate and one free slot.
def sample : Obj := ⟨⟨3, fun _ => 7⟩, 3, 2⟩

namespace F_bag_insert

def pre (a : Args) : Prop := fits a.p_b

def inserted (a : Args) : Args :=
  {a with p_b := {a.p_b with
    f_data := a.p_b.f_data.put a.p_b.f_len a.p_x
    f_len := a.p_b.f_len + 1}}

def post (a t : Args) (r : Bool) : Prop :=
  valid t ∧ pre t ∧
  if a.p_b.f_len ≥ a.p_b.f_cap then r = false ∧ t = a
  else r = true ∧ t = inserted a ∧
    ∀ x, count t.p_b x = count a.p_b x + hit a.p_x x

theorem witness : ∃ a : Args, valid a ∧ pre a := by
  refine ⟨⟨sample, 9⟩, ?_⟩
  simp [valid, pre, fits, sample, Buf.ok, maxWord]

end F_bag_insert

namespace F_bag_erase

def pre (a : Args) : Prop := fits a.p_b

def erased (a : Args) : Args :=
  let last := a.p_b.f_len - 1
  {a with p_b := {a.p_b with
    f_data := a.p_b.f_data.put a.p_i (a.p_b.f_data.data last)
    f_len := last}}

def post (a t : Args) (r : Bool) : Prop :=
  valid t ∧ pre t ∧
  if a.p_i ≥ a.p_b.f_len then r = false ∧ t = a
  else r = true ∧ t = erased a ∧
    ∀ x, count t.p_b x + hit (a.p_b.f_data.data a.p_i) x = count a.p_b x

theorem witness : ∃ a : Args, valid a ∧ pre a := by
  refine ⟨⟨sample, 0⟩, ?_⟩
  simp [valid, pre, fits, sample, Buf.ok, maxWord]

end F_bag_erase

namespace F_bag_clear

def pre (a : Args) : Prop := fits a.p_b

def post (a t : Args) (r : Bool) : Prop :=
  valid t ∧ pre t ∧ r = true ∧ t = ⟨{a.p_b with f_len := 0}⟩ ∧
    ∀ x, count t.p_b x = 0

theorem witness : ∃ a : Args, valid a ∧ pre a := by
  refine ⟨⟨sample⟩, ?_⟩
  simp [valid, pre, fits, sample, Buf.ok, maxWord]

end F_bag_clear

namespace F_bag_peek

def pre (a : Args) : Prop := fits a.p_b ∧ 0 < a.p_out.size

def post (a t : Args) (r : Bool) : Prop :=
  valid t ∧ pre t ∧
  if a.p_i ≥ a.p_b.f_len then r = false ∧ t = a
  else r = true ∧ t = {a with p_out := a.p_out.put 0 (a.p_b.f_data.data a.p_i)}

theorem witness : ∃ a : Args, valid a ∧ pre a := by
  refine ⟨⟨sample, 1, ⟨1, fun _ => 0⟩⟩, ?_⟩
  simp [valid, pre, fits, sample, Buf.ok, maxWord]

end F_bag_peek
