/- A trace contains one byte per event. Each slot can be acquired only
   while vacant and released only while live. The native recorder maps
   resource identities to these reusable slots. -/
namespace Lifetime

abbrev Live := List Nat

inductive Run : Live → List Nat → Live → Prop where
  | done : Run s [] s
  | acquire (upper : 65 ≤ b ∧ b < 91) (free : b+32 ∉ s)
      (rest : Run ((b+32) :: s) cs t) : Run s (b::cs) t
  | release (lower : 97 ≤ b ∧ b < 123) (live : b ∈ s)
      (rest : Run (s.erase b) cs t) : Run s (b::cs) t

def execute (s : Live) : List Nat → Option Live
  | [] => some s
  | b::cs =>
    if 65 ≤ b ∧ b < 91 ∧ b+32 ∉ s then execute ((b+32) :: s) cs
    else if 97 ≤ b ∧ b < 123 ∧ b ∈ s then execute (s.erase b) cs
    else none

variable {s t : Live} {cs : List Nat}

theorem sound (ok : execute s cs = some t) : Run s cs t := by
  induction cs generalizing s with
  | nil => simp [execute] at ok; subst t; exact .done
  | cons b cs ih =>
    rw [execute] at ok
    split at ok
    · next h => exact .acquire ⟨h.1,h.2.1⟩ h.2.2 (ih ok)
    · split at ok
      · next h => exact .release ⟨h.1,h.2.1⟩ h.2.2 (ih ok)
      · contradiction

/-- A live slot either reaches the end or has a matching release. -/
theorem discharged (ok : Run s cs t) (live : b ∈ s) : b ∈ cs ∨ b ∈ t := by
  induction ok with
  | done => exact .inr live
  | acquire upper free rest ih =>
    exact (ih (List.mem_cons_of_mem _ live)).imp_left (List.mem_cons_of_mem _)
  | @release c a ds u lower held rest ih =>
    by_cases same : b = c
    · exact .inl (by simp [same])
    · exact (ih ((List.mem_erase_of_ne same).mpr live)).imp_left (List.mem_cons_of_mem _)

/-- Splitting at any prefix exposes a state with no duplicate owners. -/
theorem prefixSafe {pre post : List Nat} (ok : Run s (pre ++ post) t) (unique : s.Nodup) :
    ∃ mid, Run s pre mid ∧ mid.Nodup ∧ Run mid post t := by
  induction pre generalizing s with
  | nil => exact ⟨s,.done,unique,ok⟩
  | cons a pre ih =>
    cases ok with
    | acquire upper free rest =>
      obtain ⟨u,before,distinct,afterRead⟩ := ih rest (List.nodup_cons.mpr ⟨free,unique⟩)
      exact ⟨u,.acquire upper free before,distinct,afterRead⟩
    | release lower held rest =>
      obtain ⟨u,before,distinct,afterRead⟩ := ih rest (unique.erase _)
      exact ⟨u,.release lower held before,distinct,afterRead⟩

def Closed (xs : List Nat) : Prop :=
  Run [] xs [] ∧
  ∀ pre post, xs = pre ++ post →
    ∃ mid, Run [] pre mid ∧ mid.Nodup ∧ Run mid post [] ∧ ∀ b ∈ mid, b ∈ post

theorem balanced (ok : execute [] cs = some []) : Closed cs := by
  have valid := sound ok
  refine ⟨valid,?_⟩
  rintro pre post rfl
  obtain ⟨mid,before,unique,afterRead⟩ := prefixSafe valid (by simp)
  refine ⟨mid,before,unique,afterRead,?_⟩
  intro b hb
  simpa using discharged afterRead hb

def events := recorded.toList.map Char.toNat

set_option maxRecDepth 32768 in
set_option maxHeartbeats 24000000 in
theorem observed : events ≠ [] ∧ Closed events :=
  ⟨by decide +kernel, balanced (by decide +kernel)⟩

end Lifetime
