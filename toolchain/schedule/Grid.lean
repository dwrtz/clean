import Init

namespace CLean.Grid

/- A rectangular nest enumerates points. Extents cannot depend on the
   outer indices. Interchanging axes permutes whole iterations, before
   choosing any particular reduction or address calculation. -/
variable {α : Type} [DecidableEq α]

def set (x : α → Nat) (a : α) (i : Nat) := fun k => if k = a then i else x k

def events (dims : α → Nat) : List α → (α → Nat) → List (α → Nat)
  | [], x => [x]
  | a::rest, x => (List.range (dims a)).flatMap fun i => events dims rest (set x a i)

private theorem columns {β : Type} (xs : List Nat) (f g : Nat → List β) :
    (xs.flatMap f ++ xs.flatMap g).Perm (xs.flatMap fun x => f x ++ g x) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    apply List.Perm.append_left
    have h : (xs.flatMap f ++ g x).Perm (g x ++ xs.flatMap f) := List.perm_append_comm
    exact (by simpa only [List.append_assoc] using
      (h.append_right (xs.flatMap g)).trans (by
        rw [List.append_assoc]
        exact List.Perm.append_left _ ih))

private theorem swapLoops {β : Type} (xs ys : List Nat) (f : Nat → Nat → List β) :
    (xs.flatMap fun i => ys.flatMap (f i)).Perm
      (ys.flatMap fun j => xs.flatMap fun i => f i j) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact (List.Perm.append_left _ ih).trans (columns ys (f x) _)

private theorem inside {β : Type} (xs : List Nat) (f g : Nat → List β)
    (h : ∀ x, (f x).Perm (g x)) : (xs.flatMap f).Perm (xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact (h x).append ih

theorem interchange (dims : α → Nat) (left right : List α) (perm : left.Perm right)
    (unique : left.Nodup) (x : α → Nat) :
    (events dims left x).Perm (events dims right x) := by
  induction perm generalizing x with
  | nil => exact .refl _
  | cons a _ ih =>
    simp only [events]
    apply inside
    exact fun _ => ih (List.nodup_cons.mp unique).2 _
  | swap a b rest =>
    have ne : b ≠ a := fun eq => (List.nodup_cons.mp unique).1 (by simp [eq])
    have commute (i j : Nat) : set (set x b i) a j = set (set x a j) b i := by
      funext c
      by_cases h : c = b
      · simp [set,h,ne]
      · simp [set,h]
    simp only [events,commute]
    apply swapLoops
  | trans h _ ih jh => exact (ih unique _).trans (jh (h.nodup_iff.mp unique) _)

variable {β : Type}

def total (xs : List β) (f : β → Nat) := xs.foldl (fun s x => s + f x) 0

theorem totalPerm {xs ys : List β} (p : xs.Perm ys) (f : β → Nat) :
    total xs f = total ys f := by
  apply p.foldl_eq'
  intros
  omega

private theorem initial (xs : List β) (f : β → Nat) (n : Nat) :
    xs.foldl (fun s x => s + f x) n = n + total xs f := by
  induction xs generalizing n with
  | nil => simp [total]
  | cons x xs ih =>
    unfold total
    rw [List.foldl_cons, List.foldl_cons, ih, ih (0+f x)]
    omega

theorem totalCons (x : β) (xs : List β) (f : β → Nat) :
    total (x::xs) f = f x + total xs f := by
  unfold total
  rw [List.foldl_cons, initial, Nat.zero_add]
  rfl

theorem totalAppend (xs ys : List β) (f : β → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  unfold total
  rw [List.foldl_append, initial]
  rfl

theorem totalFlat {γ : Type} (xs : List γ) (g : γ → List β) (f : β → Nat) :
    total (xs.flatMap g) f = total xs (fun i => total (g i) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, totalAppend, ih, totalCons]

theorem totalZero (xs : List β) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [totalCons,ih]

theorem single (xs : List Nat) (f : Nat → Nat) (i : Nat) (unique : xs.Nodup) :
    total xs (fun x => if x = i then f x else 0) = if i ∈ xs then f i else 0 := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [List.nodup_cons] at unique
    rw [totalCons, ih unique.2]
    by_cases h : x = i
    · subst x; simp [unique.1]
    · simp [h,Ne.symm h]

end CLean.Grid
