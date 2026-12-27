namespace Batch
open CM Project

-- Fix the allocation choices for each logical request. Delays or reordering
-- of actions on *different* shards do not affect any result buffer.
def target (n : Nat) (d : Input) (i : Nat) := index n (d.ops i)

inductive Cross (n : Nat) (d : Input) : List Nat → List Nat → Prop where
  | unchanged (xs) : Cross n d xs xs
  | adjacent (xs : List Nat) (i j : Nat) (different : target n d i ≠ target n d j) :
      Cross n d ((xs ++ [i]) ++ [j]) ((xs ++ [j]) ++ [i])
  | snoc {xs ys} (earlier : Cross n d xs ys) (i : Nat) :
      Cross n d (xs ++ [i]) (ys ++ [i])
  | trans {xs ys zs} (a : Cross n d xs ys) (b : Cross n d ys zs) :
      Cross n d xs zs

variable {n : Nat} {d : Input} {p : Nat → Permit} {seed out : Results}
  {ids rest : List Nat} {s : Tables}

private theorem peel {j : Nat} (hist : Run n d p seed (ids ++ [j]) s out) :
    ∃ before replies r o, Run n d p seed ids before replies ∧
      Exec (before (target n d j)) (d.ops j) (p j) r o ∧
      s = CM.set before (target n d j) o ∧ out = CM.set replies j r := by
  generalize eq : ids ++ [j] = xs at hist
  cases hist with
  | start => simp at eq
  | @step more st vals k r o prior body =>
    obtain ⟨same,last⟩ := List.append_inj eq (by simpa using congrArg List.length eq)
    have := List.singleton_inj.mp last
    subst k
    subst more
    exact ⟨st,vals,r,o,prior,body,rfl,rfl⟩

private theorem swap_set {α : Type} (a : Nat → α) {i j : Nat} (x y : α) (ne : i ≠ j) :
    CM.set (CM.set a i x) j y = CM.set (CM.set a j y) i x := by
  funext k
  by_cases same : k = i
  · simp [CM.set,same,ne]
  · simp [CM.set,same]

theorem reorder (cross : Cross n d ids rest) (hist : Run n d p seed ids s out) :
    Run n d p seed rest s out := by
  induction cross generalizing s out with
  | unchanged => exact hist
  | trans _ _ ih1 ih2 => exact ih2 (ih1 hist)
  | snoc _ j ih =>
    obtain ⟨_,_,r,o,prev,body,rfl,rfl⟩ := peel hist
    exact (ih prev).step j r o body
  | adjacent xs i j diff =>
    obtain ⟨_,_,w,b,mid,right,rfl,rfl⟩ := peel hist
    obtain ⟨t,out,r,a,prior,left,rfl,rfl⟩ := peel mid
    have ne : i ≠ j := by intro eq; exact diff (congrArg (target n d) eq)
    rw [swap_set _ _ _ diff,swap_set _ _ _ ne]
    have right' : Exec (t (target n d j)) (d.ops j) (p j) w b := by
      simpa only [CM.set,if_neg (Ne.symm diff)] using right
    have second := prior.step j w b right'
    apply second.step i r a
    change Exec (CM.set t (target n d j) b (target n d i)) _ _ _ _
    simpa only [CM.set,if_neg diff] using left

theorem interleaved {sched : List Block} (width : 0 < n) (ad : Admitted n d sched)
    (cross : Cross n d ids (writes (expand sched))) (hist : Run n d p seed ids s out) :
    Linearizable ((events d out (expand sched)).filterMap visible) (contents n s) :=
  linear width ad (reorder cross hist)
end Batch
