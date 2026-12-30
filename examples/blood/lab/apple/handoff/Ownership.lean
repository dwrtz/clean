import Init

namespace CLean.Ownership

/- Tokens name successful opens, never reusable descriptor numbers. Erase
   jobs that only borrow a directory. A local scan can be interleaved with
   claims and closes while its descriptor stays with the producer. -/
structure State where
  future : List Nat
  producer : List Nat
  ring : List Nat
  workers : List Nat
  closed : List Nat

def copies (s : State) (id : Nat) : Nat :=
  s.future.count id + s.producer.count id + s.ring.count id +
  s.workers.count id + s.closed.count id

def safe (s : State) : Prop :=
  s.producer.length ≤ 1 ∧ s.ring.length ≤ 64 ∧ s.workers.length ≤ 4 * 4

def fuel (s : State) : Nat :=
  4*s.future.length + 3*s.producer.length + 2*s.ring.length + s.workers.length

inductive Step : State → State → Prop
  | acquire (i : Nat) (f q w c : List Nat) :
      Step ⟨i::f, [], q, w, c⟩ ⟨f, [i], q, w, c⟩
  | publish (i : Nat) (f q w c : List Nat) (room : q.length < 64) :
      Step ⟨f, [i], q, w, c⟩ ⟨f, [], q ++ [i], w, c⟩
  | fallback (i : Nat) (f q w c : List Nat) :
      Step ⟨f, [i], q, w, c⟩ ⟨f, [], q, w, i::c⟩
  | claim (f p batch rest w c : List Nat)
      (size : 1 ≤ batch.length ∧ batch.length ≤ 4) (room : w.length + batch.length ≤ 16) :
      Step ⟨f, p, batch ++ rest, w, c⟩ ⟨f, p, rest, batch ++ w, c⟩
  | finish (i : Nat) (f p q a b c : List Nat) :
      Step ⟨f, p, q, a ++ i::b, c⟩ ⟨f, p, q, a ++ b, i::c⟩

theorem conserved {s t} (move : Step s t) (i : Nat) : copies t i = copies s i := by
  cases move <;> simp [copies, List.count_cons] <;> omega

theorem bounded {s t} (move : Step s t) (h : safe s) : safe t := by
  cases move <;> simp [safe] at * <;> omega

theorem decreases {s t} (move : Step s t) : fuel t < fuel s := by
  cases move <;> simp [fuel] <;> omega

def empty (s : State) : Prop :=
  s.future = [] ∧ s.producer = [] ∧ s.ring = [] ∧ s.workers = []

theorem progress (s : State) (ok : safe s) (live : ¬ empty s) : ∃ t, Step s t := by
  rcases s with ⟨f,p,q,w,c⟩
  cases p with
  | cons i rest =>
    cases rest with
    | nil => exact ⟨_, .fallback i f q w c⟩
    | cons j tail => simp [safe] at ok
  | nil =>
    cases f with
    | cons i tail => exact ⟨_, .acquire i tail q w c⟩
    | nil =>
      cases w with
      | cons i tail => exact ⟨_, .finish i [] [] q [] tail c⟩
      | nil =>
        cases q with
        | nil => exact False.elim (live ⟨rfl,rfl,rfl,rfl⟩)
        | cons i tail => exact ⟨_, .claim [] [] [i] tail [] c (by simp) (by simp)⟩

inductive Run : State → State → Prop
  | refl (s : State) : Run s s
  | next {s t u} : Step s t → Run t u → Run s u

theorem once {s t} (run : Run s t) (stop : empty t) (i : Nat)
    (one : copies s i = 1) : t.closed.count i = 1 := by
  induction run with
  | refl => simpa [copies, stop.1, stop.2.1, stop.2.2.1, stop.2.2.2] using one
  | next move _ ih => exact ih stop ((conserved move i).trans one)

end CLean.Ownership
