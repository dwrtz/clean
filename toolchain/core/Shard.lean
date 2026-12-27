namespace CM
open CL Project

inductive Op where
  | get (k old : Nat)
  | put (k v : Nat)
  deriving DecidableEq, Repr

def Op.key : Op → Nat
  | .get k _ => k
  | .put k _ => k

def Op.valid : Op → Prop
  | .get k old => k ≤ maxWord ∧ old ≤ maxWord
  | .put k v => k ≤ maxWord ∧ v ≤ maxWord

inductive Reply where
  | get (found : Bool) (value : Nat)
  | put (ok : Bool)
  deriving DecidableEq, Repr

abbrev View := Nat → Option Nat

-- This logical snapshot has no role in native execution.
def readPrefix (o : Obj) (k : Nat) : Nat → Option Nat
  | 0 => none
  | n+1 =>
    if k ≠ 0 ∧ o.f_keys.buf.data n = k then some (o.f_values.buf.data n)
    else readPrefix o k n

def view (o : Obj) : View := fun k => readPrefix o k o.f_cap

inductive Spec : View → Op → Reply → View → Prop where
  | hit {m : View} {k old v : Nat} (seen : m k = some v) :
      Spec m (.get k old) (.get true v) m
  | miss {m : View} {k old : Nat} (seen : m k = none) :
      Spec m (.get k old) (.get false old) m
  | write {m : View} {k v : Nat} (nz : k ≠ 0) :
      Spec m (.put k v) (.put true) (fun x => if x = k then some v else m x)
  | failed {m : View} {k v : Nat} :
      Spec m (.put k v) (.put false) m

def getArgs (o : Obj) (k old : Nat) : F_table_get.Args :=
  ⟨o,k,⟨1,fun _ => old⟩⟩

-- Every successful evaluation of the generated C body is eligible.
-- No postcondition or shard invariant is assumed by these constructors.
inductive Exec : Obj → Op → Permit → Reply → Obj → Prop where
  | get {o : Obj} {k old : Nat} {p : Permit} {f : Nat} {u : F_table_get.State} {r : Bool}
      (run : F_table_get.body f (F_table_get.init (getArgs o k old) p) = some (u,some r)) :
      Exec o (.get k old) p (.get r (u.a.p_out.data 0)) u.a.p_t
  | put {o : Obj} {k v : Nat} {p : Permit} {f : Nat} {u : F_table_put.State} {r : Bool}
      (run : F_table_put.body f (F_table_put.init ⟨o,k,v⟩ p) = some (u,some r)) :
      Exec o (.put k v) p (.put r) u.a.p_t

def Destroy (o t : Obj) : Prop :=
  ∃ f u, F_table_destroy.body f (F_table_destroy.init ⟨o⟩ (fun _ => true)) =
    some (u,some true) ∧ u.a.p_t = t

theorem empty_good : Good Obj.empty := good_empty

theorem empty_view : view Obj.empty = fun _ => none := rfl

-- The sequential certificate gives one successful fuel budget. Stability
-- lifts its postcondition to every successful run, including nested loops.
private def Stable {S : Type} (c : CL.Cmd S Bool) : Prop :=
  ∀ {f g : Nat} {s : S} {z : S × Option Bool}, f ≤ g → c f s = some z → c g s = some z

section
variable {S : Type} {a b : CL.Cmd S Bool} {c : CL.Expr S Bool}

private theorem stableSeq (ha : Stable a) (hb : Stable b) : Stable (seq a b) := by
  intro f g s z fg run
  cases h : a f s with
  | none => simp [seq,h] at run
  | some pair =>
    have h' := ha fg h
    obtain ⟨t,r⟩ := pair
    cases r with
    | none =>
      simp only [seq,h,Option.bind_eq_bind,Option.bind] at run
      simpa [seq,h'] using hb fg run
    | some => simp [seq,h] at run; simp [seq,h']; exact run

private theorem stableBranch (ha : Stable a) (hb : Stable b) : Stable (branch c a b) := by
  intro f g s z fg run
  cases h : c s with
  | none => simp [branch,h] at run
  | some x =>
    cases x <;> simp [branch,h] at run ⊢
    · exact hb fg run
    · exact ha fg run

private theorem stableLoop (ha : Stable a) : Stable (loop c a) := by
  intro f g s z fg run
  induction f generalizing g s with
  | zero => simp [loop] at run
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      have le := Nat.le_of_succ_le_succ fg
      cases test : c s with
      | none => simp [loop,test] at run
      | some x =>
        cases x with
        | false => simp [loop,test] at run ⊢; exact run
        | true =>
          cases h : a f s with
          | none => simp [loop,test,h] at run
          | some pair =>
            have h' := ha le h
            obtain ⟨t,r⟩ := pair
            cases r <;> simp [loop,test,h,h'] at run ⊢
            · exact ih le run
            · exact run

private theorem postOfRun {s : S} {P : S → Bool → Prop} {f : Nat} {t : S} {r : Bool}
    (st : Stable a) (total : Total a s P) (run : a f s = some (t,some r)) : P t r := by
  obtain ⟨g,u,b',exec,post⟩ := total
  have eq := (st (Nat.le_max_left f g) run).symm.trans (st (Nat.le_max_right f g) exec)
  cases eq
  exact post
end

private theorem put_stable : Stable F_table_put.body := by
  repeat' first | apply stableSeq | apply stableBranch | apply stableLoop | exact fun _ h => h

private theorem get_stable : Stable F_table_get.body := by
  repeat' first | apply stableSeq | apply stableBranch | apply stableLoop | exact fun _ h => h

private theorem destroy_stable : Stable F_table_destroy.body := by
  repeat' first | apply stableSeq | exact fun _ h => h

private theorem valid_get {o : Obj} {k old : Nat} (h : Good o) (valid : (Op.get k old).valid) :
    F_table_get.valid (getArgs o k old) :=
  ⟨h,valid.1,⟨by change 1 ≤ maxWord / 8; decide,fun _ _ => valid.2⟩,by change 0 < 1; decide⟩

theorem exists_exec {o : Obj} {op : Op} (h : Good o) (valid : op.valid) (p : Permit) :
    ∃ r t, Exec o op p r t := by
  cases op with
  | get k old =>
    obtain ⟨f,u,r,run,_⟩ := checked_table_get _ p (valid_get h valid)
    exact ⟨_,_,.get run⟩
  | put k v =>
    obtain ⟨f,u,r,run,_⟩ := checked_table_put ⟨o,k,v⟩ p ⟨h,valid⟩
    exact ⟨_,_,.put run⟩

theorem exists_destroy {o : Obj} (h : Good o) : ∃ t, Destroy o t := by
  obtain ⟨f,u,r,run,_,post,_⟩ := checked_table_destroy ⟨o⟩ (fun _ => true) ⟨h,trivial⟩
  exact ⟨_,f,u,by rw [run,post.1],rfl⟩

theorem destroyed {o t : Obj} (h : Good o) (e : Destroy o t) :
    Good t ∧ Drained t ∧ t.issued = o.issued ∧ t.released = o.issued := by
  obtain ⟨f,u,run,rfl⟩ := e
  obtain ⟨ok,post,drained⟩ :=
    postOfRun (a := F_table_destroy.body) destroy_stable (checked_table_destroy ⟨o⟩ (fun _ => true) ⟨h,trivial⟩) run
  exact ⟨ok,drained,post.2.2.2.1,post.2.2.2.2.1⟩

private theorem prefix_maps {o : Obj} {k v n : Nat} (h : Good o) (limit : n ≤ o.f_cap) :
    readPrefix o k n = some v ↔ Entry o.f_keys.buf o.f_values.buf n k v := by
  induction n with
  | zero => simp [readPrefix,Entry]
  | succ n ih =>
    have step := ih (by omega)
    rw [readPrefix]
    split
    next present =>
      obtain ⟨nz,key⟩ := present
      constructor
      · intro value
        exact ⟨nz,n,Nat.lt_succ_self _,key,Option.some.inj value⟩
      · rintro ⟨_,i,lt,ki,vi⟩
        have a : Maps o k (o.f_values.buf.data n) := ⟨nz,n,limit,key,rfl⟩
        have b : Maps o k v := ⟨nz,i,Nat.lt_of_lt_of_le lt limit,ki,vi⟩
        exact congrArg some (maps_unique h a b)
    next absent =>
      rw [step]
      constructor
      · rintro ⟨nz,i,lt,ki,vi⟩
        exact ⟨nz,i,by omega,ki,vi⟩
      · rintro ⟨nz,i,lt,ki,vi⟩
        have ne : i ≠ n := by rintro rfl; exact absent ⟨nz,ki⟩
        exact ⟨nz,i,by omega,ki,vi⟩

theorem view_maps {o : Obj} (h : Good o) (k v : Nat) : view o k = some v ↔ Maps o k v :=
  prefix_maps h (Nat.le_refl _)

theorem view_missing {o : Obj} (h : Good o) (k : Nat) : view o k = none ↔ Missing o k := by
  constructor
  · intro missing v seen
    have e := (view_maps h k v).mpr seen
    simp [missing] at e
  · intro missing
    cases seen : view o k with
    | none => rfl
    | some v => exact False.elim (missing v ((view_maps h k v).mp seen))

private theorem updated_view {o t : Obj} {k v : Nat} (h : Good o) (ok : Good t)
    (changeMap : Updated o t k v) :
    view t = fun x => if x = k then some v else view o x := by
  funext x
  by_cases same : x = k
  · subst x
    rw [if_pos rfl]
    exact (view_maps ok _ _).mpr ((changeMap k v).mpr (.inl ⟨rfl,rfl⟩))
  · rw [if_neg same]
    cases seen : view o x with
    | none =>
      apply (view_missing ok x).mpr
      intro y member
      rcases (changeMap x y).mp member with new | old
      · exact same new.1
      · exact (view_missing h x).mp seen y old.2
    | some y =>
      exact (view_maps ok x y).mpr ((changeMap x y).mpr (.inr ⟨same,(view_maps h x y).mp seen⟩))

private theorem put_result {o : Obj} {k v : Nat} {p : Permit} {r : Bool}
    {t : F_table_put.Args} (post : F_table_put.post ⟨o,k,v⟩ t p r) :
    (r = true ∧ k ≠ 0 ∧ Updated o t.p_t k v) ∨
    (r = false ∧ (k = 0 ∨ (NeedsGrowth o k ∧
      (o.f_cap > 1152921504606846975 ∨ p 0 = false ∨ p 1 = false))) ∧
        (t.p_t = o ∨ t.p_t = rollback o)) := by
  unfold F_table_put.post at post
  split at post
  next zero => exact .inr ⟨post.1,.inl zero,.inl (congrArg F_table_put.Args.p_t post.2)⟩
  next nz =>
    split at post
    next need =>
      split at post
      next denied =>
        have fail : o.f_cap > 1152921504606846975 ∨ p 0 = false ∨ p 1 = false :=
          denied.elim Or.inl (fun no => .inr (.inl no))
        exact .inr ⟨post.1,.inr ⟨need,fail⟩,.inl (congrArg F_table_put.Args.p_t post.2)⟩
      next =>
        split at post
        next => exact .inl ⟨post.1,nz,post.2.1⟩
        next no =>
          have denied : p 1 = false := Bool.eq_false_iff.mpr no
          exact .inr ⟨post.1,.inr ⟨need,.inr (.inr denied)⟩,.inr (congrArg F_table_put.Args.p_t post.2.1)⟩
    next => exact .inl ⟨post.1,nz,post.2.1⟩

theorem put_failure {o t : Obj} {k v : Nat} {p : Permit} (h : Good o)
    (valid : (Op.put k v).valid) (e : Exec o (.put k v) p (.put false) t) :
    (k = 0 ∨ (NeedsGrowth o k ∧ (o.f_cap > 1152921504606846975 ∨ p 0 = false ∨ p 1 = false))) ∧
      (t = o ∨ t = rollback o) := by
  cases e with
  | put run =>
    obtain ⟨_,post⟩ := postOfRun (a := F_table_put.body) put_stable
      (checked_table_put ⟨o,k,v⟩ p ⟨h,valid⟩) run
    rcases put_result post with yes | no
    · exact Bool.noConfusion yes.1
    · exact no.2

private theorem rollback_view (o : Obj) : view (rollback o) = view o := by
  funext k
  unfold view
  have equal (n : Nat) : readPrefix (rollback o) k n = readPrefix o k n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [readPrefix,readPrefix,ih]
      rfl
  exact equal _

theorem refines {o t : Obj} {op : Op} {p : Permit} {r : Reply} (h : Good o)
    (valid : op.valid) (e : Exec o op p r t) : Good t ∧ Spec (view o) op r (view t) := by
  cases e with
  | @get k old _ _ u r run =>
    obtain ⟨ok,post⟩ := postOfRun (a := F_table_get.body) get_stable
      (checked_table_get _ p (valid_get h valid)) run
    refine ⟨ok,?_⟩
    unfold F_table_get.post at post
    split at post
    next hit =>
      have same : u.a.p_t = o := congrArg F_table_get.Args.p_t post.2
      rw [hit,same]
      exact .hit ((view_maps h _ _).mpr post.1)
    next miss =>
      have same : u.a.p_t = o := congrArg F_table_get.Args.p_t post.1
      have out : u.a.p_out.data 0 = old := congrArg (fun a : F_table_get.Args => a.p_out.data 0) post.1
      rw [Bool.eq_false_iff.mpr miss,same,out]
      exact .miss ((view_missing h _).mpr post.2)
  | @put k v _ _ u r run =>
    obtain ⟨ok,post⟩ := postOfRun (a := F_table_put.body) put_stable
      (checked_table_put ⟨o,k,v⟩ p ⟨h,valid⟩) run
    refine ⟨ok,?_⟩
    rcases put_result post with yes | no
    · rw [yes.1,updated_view h ok yes.2.2]
      exact .write yes.2.1
    · have unchanged : view u.a.p_t = view o := by
        rcases no.2.2 with same | cancel
        · rw [same]
        · rw [cancel,rollback_view]
      rw [no.1,unchanged]
      exact .failed

end CM
