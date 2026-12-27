namespace LF
open CM Project CL

-- Good describes the logical arrays visible through the root. Unpublished
-- values at empty slots are invisible to a reader. M9's allocation counters
-- belong to that logical table; physical generations have separate lifetimes.
def maxOld : Nat := ((maxWord - 16) / 16 - 1) / 2

-- M16 may need a reservation while the old table still has room.
-- Cutover admits a different collision layout from the original bulk
-- rehash. Inc.finish proves the new layout by prefix migration.
inductive Publish (o : Obj) (k v : Nat) (grant : Bool) : Bool → Obj → Prop
  | zero (bad : k = 0) : Publish o k v grant false o
  | denied (need : Missing o k) (fail : maxOld < o.f_cap ∨ grant = false) :
      Publish o k v grant false o
  | store {i} (nz : k ≠ 0) (stop : Stop o.f_keys.buf k i)
      (room : o.f_keys.buf.data i = 0 → o.f_used < o.f_cap / 2) :
      Publish o k v grant true (F_table_put.wrote o i k v)
  | grow {t} (nz : k ≠ 0) (need : NeedsGrowth o k) (limit : o.f_cap ≤ maxOld)
      (granted : grant = true)
      (migration : Good t ∧ Updated o t k v)
      (size : t.f_cap = nextSize o.f_cap) : Publish o k v grant true t

structure Advance (o t : Obj) : Prop where
  larger : o.f_cap ≤ t.f_cap
  kept : t.f_cap = o.f_cap → ∀ i, i < o.f_cap → o.f_keys.buf.data i ≠ 0 →
    t.f_keys.buf.data i = o.f_keys.buf.data i

variable {o t u : Obj} {k v : Nat} {grant ok : Bool}

theorem stationary (o : Obj) : Advance o o := ⟨Nat.le_refl _,fun _ _ _ _ => rfl⟩

theorem advance_trans (a : Advance o t) (b : Advance t u) : Advance o u := by
  have ot := a.larger
  have tu := b.larger
  refine ⟨Nat.le_trans ot tu,?_⟩
  intro eq i hi nz
  have same := a.kept (by omega) i hi nz
  exact (b.kept (by omega) i (by omega) (same.symm ▸ nz : t.f_keys.buf.data i ≠ 0)).trans same

theorem alloc_limit (cap : Nat) :
    cap ≤ maxOld ↔ 16 + 16 * nextSize cap ≤ maxWord := by
  unfold maxOld nextSize maxWord
  split <;> omega

theorem publish_possible (h : Good o) (valid : (Op.put k v).valid) (allow : Bool) :
    ∃ result next, Publish o k v allow result next := by
  by_cases zero : k = 0
  · exact ⟨_,_,.zero zero⟩
  by_cases need : NeedsGrowth o k
  · by_cases limit : o.f_cap ≤ maxOld
    · cases allow with
      | false => exact ⟨_,_,.denied need.1 (.inr rfl)⟩
      | true =>
        have small : o.f_cap ≤ 1152921504606846975 :=
          Nat.le_trans limit (show maxOld ≤ 1152921504606846975 by decide)
        obtain ⟨f,u,r,_,good,post⟩ := checked_table_put ⟨o,k,v⟩ (fun _ => true) ⟨h,valid⟩
        simp only [F_table_put.post,if_neg zero,if_pos need,Nat.not_lt.mpr small,
          Bool.true_eq_false,or_self,if_false,if_true] at post
        have yes : r = true := post.1
        subst r
        exact ⟨_,_,.grow zero need limit rfl ⟨good,post.2.1⟩ post.2.2.1⟩
    · exact ⟨_,_,.denied need.1 (.inl (Nat.lt_of_not_le limit))⟩
  · have nz : o.f_cap ≠ 0 := by
      intro empty
      apply need
      refine ⟨?_,by simp [empty]⟩
      rintro _ ⟨_,i,hi,_⟩
      omega
    obtain ⟨i,stop⟩ := exists_stop k (space h nz)
    refine ⟨_,_,.store zero stop ?_⟩
    intro miss
    exact Nat.lt_of_not_ge (fun full => need ⟨absent h zero stop miss,full⟩)

private theorem view_change (h : Good o) (ht : Good t) (changed : Updated o t k v) :
    view t = fun x => if x = k then some v else view o x := by
  funext x
  by_cases same : x = k
  · subst x
    exact ((view_maps ht k v).mpr ((changed k v).mpr (.inl ⟨rfl,rfl⟩))).trans (if_pos rfl).symm
  rw [if_neg same]
  cases old : view o x with
  | none =>
    apply (view_missing ht _).mpr
    intro y mem
    rcases (changed x y).mp mem with yes|no
    · exact same yes.1
    · exact (view_missing h x).mp old y no.2
  | some y => exact (view_maps ht x y).mpr ((changed x y).mpr (.inr ⟨same,(view_maps h x y).mp old⟩))

theorem publish_sound (h : Good o) (valid : (Op.put k v).valid) (pub : Publish o k v grant ok t) :
    Good t ∧ Advance o t ∧ Spec (view o) (.put k v) (.put ok) (view t) := by
  cases pub with
  | zero _ | denied _ _ => exact ⟨h,stationary o,.failed⟩
  | @store i nz stop room =>
    obtain ⟨good,updated⟩ := F_table_put.written h nz valid.1 valid.2 stop room
    refine ⟨good,⟨Nat.le_refl _,?_⟩,?_⟩
    · intro _ j _ occupied
      change (o.f_keys.buf.put i k).data j = o.f_keys.buf.data j
      by_cases same : j = i
      · subst j
        rw [Buf.put_same]
        exact (stop.2.resolve_left occupied).symm
      · simp [Buf.put,same]
    · rw [view_change h good updated]
      exact .write nz
  | grow nz _ _ _ migration size =>
    obtain ⟨good,change⟩ := migration
    have step : Spec (view o) (.put k v) (.put true) (view t) := by
      rw [view_change h good change]
      exact .write nz
    have strict : o.f_cap < t.f_cap := by rw [size]; unfold nextSize; split <;> omega
    exact ⟨good,⟨Nat.le_of_lt strict,fun eq => by omega⟩,step⟩

-- The shared state changes at a value overwrite, key publication or root
-- publication. All other instructions, including a paused writer, stutter.
inductive Tick (n : Nat) (before : Tables) : Option (Op × Reply) → Tables → Prop
  | idle : Tick n before none before
  | write {k v ok allow after} (valid : (Op.put k v).valid)
      (pub : Publish (before (k % n)) k v allow ok after) :
      Tick n before (some (.put k v,.put ok)) (CM.set before (k % n) after)

variable {n : Nat} {before after : Tables} {item : Option (Op × Reply)}

theorem tick_sound (good : ∀ i, Good (before i)) (step : Tick n before item after) :
    (∀ i, Good (after i) ∧ Advance (before i) (after i)) ∧
    match item with
    | none => contents n before = contents n after
    | some (op,r) => Spec (contents n before) op r (contents n after) := by
  cases step with
  | idle => exact ⟨fun i => ⟨good i,stationary _⟩,rfl⟩
  | @write k v ok grant obj valid pub =>
    obtain ⟨g,m,spec⟩ := publish_sound (good _) valid pub
    constructor
    · intro i
      by_cases same : i = k % n
      · subst i; simpa [CM.set] using And.intro g m
      · simp [CM.set,same,good,stationary]
    · generalize eq : view obj = z at spec
      cases spec with
      | failed =>
        have same : contents n (CM.set before (k%n) obj) = contents n before := by
          funext x
          unfold contents CM.set
          split
          next h => rw [eq,h]
          next => rfl
        rw [same]
        exact .failed
      | write nz =>
        have e : contents n (CM.set before (k%n) obj) =
            fun x => if x = k then some v else contents n before x := by
          funext x
          by_cases same : x%n = k%n
          · simp [contents,CM.set,same,eq]
          · have ne : x ≠ k := fun h => same (congrArg (· % n) h)
            simp [contents,CM.set,same,ne]
        rw [e]
        exact .write nz

end LF
