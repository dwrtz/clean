-- A client of the generated table theorems. Append to evidence/table/Checked.lean.
namespace Project.Retry
open F_table_put

-- Each failed put either gets no allocation or gets a temporary key block only.
def permitFirst (b : Bool) : Permit := fun i => if i = 0 then b else false

def after (o : Obj) (xs : List Bool) : Obj :=
  {o with cancelled := o.cancelled + xs.count true}

inductive Failed (k v : Nat) : Obj → List Bool → Obj → Prop where
  | nil (o : Obj) : Failed k v o [] o
  | cons {o z : Obj} {b : Bool} {bs : List Bool} (f : Nat) (t : State)
      (step : body f (init ⟨o,k,v⟩ (permitFirst b)) = some (t, some false))
      (ok : Good t.a.p_t) (tail : Failed k v t.a.p_t bs z) : Failed k v o (b::bs) z

theorem failures {o : Obj} {k v : Nat} (ho : Good o) (hk : k ≠ 0)
    (kw : k ≤ maxWord) (vw : v ≤ maxWord) (need : NeedsGrowth o k)
    (small : o.f_cap ≤ 1152921504606846975) (xs : List Bool) :
    Failed k v o xs (after o xs) := by
  induction xs generalizing o with
  | nil => exact .nil o
  | cons b bs ih =>
    cases b
    · obtain ⟨f,t,r,step,ok,result⟩ := checked_table_put ⟨o,k,v⟩ (permitFirst false) ⟨ho,kw,vw⟩
      simp [post, hk, need, permitFirst] at result
      obtain ⟨rfl,eq⟩ := result
      refine .cons f t step ok ?_
      rw [eq]
      simpa [after] using ih ho need small
    · obtain ⟨f,t,step,ok,eq,_⟩ :=
        second_failure ⟨o,k,v⟩ (permitFirst true) ⟨ho,kw,vw⟩ hk need small rfl rfl
      refine .cons f t step ok ?_
      rw [eq]
      have same : after o (true::bs) = after (rollback o) bs := by
        simp [after, rollback, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      rw [same]
      exact ih ho need small

-- One successful retry after any finite failure schedule. This states an
-- execution of the real generated put, get and destroy bodies in sequence.
theorem recover {o : Obj} {k v : Nat} (ho : Good o) (hk : k ≠ 0)
    (kw : k ≤ maxWord) (vw : v ≤ maxWord) (need : NeedsGrowth o k)
    (small : o.f_cap ≤ 1152921504606846975) (xs : List Bool) :
    Failed k v o xs (after o xs) ∧
    (after o xs).issued = o.issued + xs.count true ∧
    (after o xs).released = o.released + xs.count true ∧
    ∃ f t g u d z,
      body f (init ⟨after o xs,k,v⟩ (fun _ => true)) = some (t,some true) ∧
      Good t.a.p_t ∧ Updated o t.a.p_t k v ∧ t.a.p_t.f_cap = nextSize o.f_cap ∧
      t.a.p_t.f_used = o.f_used + 1 ∧
      F_table_get.body g (F_table_get.init ⟨t.a.p_t,k,Buf.zero 1⟩ (fun _ => true)) =
        some (u,some true) ∧ u.a.p_t = t.a.p_t ∧ u.a.p_out.data 0 = v ∧
      F_table_destroy.body d (F_table_destroy.init ⟨u.a.p_t⟩ (fun _ => true)) =
        some (z,some true) ∧ Drained z.a.p_t ∧ z.a.p_t.released = o.issued + xs.count true + 2 := by
  have issued : (after o xs).issued = o.issued + xs.count true := by
    simp [Obj.issued, after, Nat.add_assoc]
  refine ⟨failures ho hk kw vw need small xs, issued, by simp [Obj.released, after, Nat.add_assoc], ?_⟩
  obtain ⟨f,t,r,put,ht,result⟩ := checked_table_put ⟨after o xs,k,v⟩ (fun _ => true) ⟨ho,kw,vw⟩
  have full : NeedsGrowth (after o xs) k := need
  have size : ¬ (after o xs).f_cap > 1152921504606846975 := Nat.not_lt.mpr small
  simp [post, hk, full, size] at result
  obtain ⟨rfl,update,cap,used,count,_⟩ := result
  have present : Maps t.a.p_t k v := (update k v).mpr (Or.inl ⟨rfl,rfl⟩)
  obtain ⟨g,u,r,get,hu,hg⟩ :=
    checked_table_get ⟨t.a.p_t,k,Buf.zero 1⟩ (fun _ => true)
      ⟨ht,kw,Buf.zero_ok (by decide),Nat.zero_lt_succ 0⟩
  cases r
  · exact False.elim (hg.2 v present)
  · have val := maps_unique ht hg.1 present
    have eq : u.a.p_t = t.a.p_t := congrArg F_table_get.Args.p_t hg.2
    obtain ⟨d,z,r,drop,_,hd,drained⟩ :=
      checked_table_destroy ⟨u.a.p_t⟩ (fun _ => true) ⟨hu,trivial⟩
    obtain ⟨rfl,_,_,_,released,_⟩ := hd
    exact ⟨f,t,g,u,d,z,put,ht,update,cap,used,get,eq,val,drop,drained,
      by rw [released]; change u.a.p_t.issued = _; rw [eq,count,issued]⟩
end Project.Retry

#print axioms Project.F_table_put.second_failure
#print axioms Project.maps_unique
#print axioms Project.Retry.failures
#print axioms Project.Retry.recover

-- A reachable populated state forces growth. These keys all hash to the last
-- index in both the old and new buffers, exercising a wrap at each capacity.
namespace Project.Retry
open F_table_put

def key (j : Nat) : Nat := 464 + 465*j

inductive Seeded : Nat → Obj → Prop where
  | start : Seeded 0 Obj.empty
  | step {n : Nat} {o : Obj} (prior : Seeded n o) (fuel : Nat) (t : State)
      (run : body fuel (init ⟨o,key n,n⟩ (fun _ => true)) = some (t,some true))
      (ok : Good t.a.p_t) : Seeded (n+1) t.a.p_t

private theorem seed (n : Nat) (bound : n ≤ 7) :
    ∃ o, Seeded n o ∧ Good o ∧ o.f_used = n ∧ o.f_cap = (if n = 0 then 0 else 15) ∧
      (∀ j, j < n → Maps o (key j) j) ∧ (∀ j, n ≤ j → Missing o (key j)) := by
  induction n with
  | zero =>
    refine ⟨Obj.empty,.start,good_empty,rfl,rfl,fun _ h => by omega,?_⟩
    simp [Missing,Maps,Entry,Obj.empty]
  | succ n ih =>
    obtain ⟨o,prior,ho,used,cap,old,fresh⟩ := ih (by omega)
    have miss := fresh n (Nat.le_refl n)
    have hk : key n ≠ 0 := by unfold key; omega
    have kw : key n ≤ maxWord := by unfold key maxWord; omega
    have vw : n ≤ maxWord := by unfold maxWord; omega
    obtain ⟨f,t,r,step,ok,result⟩ :=
      checked_table_put ⟨o,key n,n⟩ (fun _ => true) ⟨ho,kw,vw⟩
    have effect : r = true ∧ Updated o t.a.p_t (key n) n ∧
        t.a.p_t.f_used = n+1 ∧ t.a.p_t.f_cap = 15 := by
      by_cases first : n = 0
      · rw [if_pos first] at cap
        have need : NeedsGrowth o (key n) := ⟨miss,by omega⟩
        have size : ¬ o.f_cap > 1152921504606846975 := by omega
        simp [post,hk,need,size] at result
        exact ⟨result.1,result.2.1,by rw [result.2.2.2.1,used],
          by rw [result.2.2.1,cap]; rfl⟩
      · rw [if_neg first] at cap
        have fits : ¬ NeedsGrowth o (key n) := fun h => by have := h.2; omega
        simp [post,hk,fits,miss] at result
        exact ⟨result.1,result.2.1,by rw [result.2.2.2.1,used],result.2.2.1.trans cap⟩
    obtain ⟨rfl,update,now,num⟩ := effect
    refine ⟨_,.step prior f t step ok,ok,now,num,?_,?_⟩
    · intro j hj
      apply (update (key j) j).mpr
      by_cases eq : j = n
      · subst j
        exact Or.inl ⟨rfl,rfl⟩
      · exact Or.inr ⟨by unfold key; omega,old j (by omega)⟩
    · intro j hj v h
      rcases (update (key j) v).mp h with h | h
      · have eq := h.1
        unfold key at eq
        omega
      · exact fresh j (by omega) v h.2

theorem collision :
    ∃ o, Seeded 7 o ∧ Good o ∧ o.f_used = 7 ∧ o.f_cap = 15 ∧
      (∀ j, j < 7 → Maps o (key j) j) ∧ NeedsGrowth o (key 7) ∧
      (∀ j, j ≤ 7 → key j % o.f_cap = 14 ∧ key j % nextSize o.f_cap = 30) := by
  obtain ⟨o,steps,ok,num,cap,values,more⟩ := seed 7 (Nat.le_refl 7)
  change o.f_cap = 15 at cap
  refine ⟨o,steps,ok,num,cap,values,⟨more 7 (Nat.le_refl 7),by omega⟩,?_⟩
  intro j _
  rw [cap]
  change key j % 15 = 14 ∧ key j % 31 = 30
  unfold key
  omega
end Project.Retry
#print axioms Project.Retry.collision
