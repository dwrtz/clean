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
  obtain ⟨rfl,update,cap,count,_⟩ := result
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
    obtain ⟨rfl,_,_,released,_⟩ := hd
    exact ⟨f,t,g,u,d,z,put,ht,update,cap,get,eq,val,drop,drained,
      by rw [released]; change u.a.p_t.issued = _; rw [eq,count,issued]⟩
end Project.Retry

#print axioms Project.F_table_put.second_failure
#print axioms Project.maps_unique
#print axioms Project.Retry.failures
#print axioms Project.Retry.recover

-- The premise of recover is reachable with a live old pair of arrays.
namespace Project.Retry
open F_table_put
theorem collision :
    ∃ f t, body f (init ⟨Obj.empty,1,9⟩ (fun _ => true)) = some (t,some true) ∧
      Good t.a.p_t ∧ Maps t.a.p_t 1 9 ∧ t.a.p_t.f_cap = 64 ∧ NeedsGrowth t.a.p_t 65 := by
  obtain ⟨f,t,r,step,ok,result⟩ := checked_table_put ⟨Obj.empty,1,9⟩
    (fun _ => true) ⟨good_empty,by decide,by decide⟩
  have need : NeedsGrowth Obj.empty 1 := by simp [NeedsGrowth,Obj.empty]
  have small : ¬ Obj.empty.f_cap > 1152921504606846975 := by decide
  simp [post,need,small] at result
  obtain ⟨rfl,update,cap,_⟩ := result
  have h : Maps t.a.p_t 1 9 := (update 1 9).mpr (Or.inl ⟨rfl,rfl⟩)
  change t.a.p_t.f_cap = 64 at cap
  refine ⟨f,t,step,ok,h,cap,?_⟩
  obtain ⟨_,j,hj,key,_⟩ := h
  have loc := (ok.2.2.2.2 j hj (by omega)).1
  intro i hi lane
  have eq : i = j := by omega
  rw [eq,key]
  decide
end Project.Retry
#print axioms Project.Retry.collision
