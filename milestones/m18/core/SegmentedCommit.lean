namespace Inc
open CL Project F_table_put CM LF

variable {o : Obj} {d : Draft} {q k v n : Nat} {p : Pair}

noncomputable def installKey (o : Obj) (p : Pair) (k v : Nat) : Obj :=
  wrote (replaced o (nextSize o.f_cap) p.keys p.vals) (locate p.keys k) k v

-- After the final chunk the entire old map is present. Prove that adding
-- the triggering key has room and changes exactly its own mapping.
theorem finish (g : Good o) (kw : k ≤ maxWord) (vw : v ≤ maxWord) (nz : k ≠ 0)
    (fits : o.f_cap ≤ maxOld) (miss : Missing o k)
    (img : Prefix o (nextSize o.f_cap) o.f_cap p) :
    let t := installKey o p k v
    Good t ∧ Updated o t k v ∧ t.f_cap = nextSize o.f_cap ∧ t.f_used = o.f_used + 1 := by
  let n := nextSize o.f_cap
  let r := replaced o n p.keys p.vals
  have big : o.f_cap < n := by unfold n nextSize; split <;> omega
  have fit : n ≤ maxWord := by have := (Epoch.allocation _).2.mp fits; unfold n; omega
  obtain ⟨sx,sy,ox,oy,ord,num,entries⟩ := img
  have space_ : o.f_used < n / 2 := by
    have := g.2.2.2.1
    unfold n nextSize
    split <;> omega
  have good : Good r := by
    refine ⟨⟨Heap.installed_ok _ ox (by omega),Heap.installed_ok _ oy (by omega),fit,g.1.2.2.2⟩,
      sx,sy,Nat.le_of_lt space_,num.trans g.2.2.2.2.1,ord⟩
  have equiv : ∀ x y, Maps r x y ↔ Maps o x y := entries
  have stop : Stop r.f_keys.buf k (locate p.keys k) := found _ (space good (by
    change n ≠ 0; omega))
  have empty : r.f_keys.buf.data (locate p.keys k) = 0 := by
    apply stop.2.resolve_right
    intro e
    exact miss _ ((equiv _ _).mp ⟨nz,_,Nat.lt_of_lt_of_eq (stop_lt stop) good.2.1,e,rfl⟩)
  obtain ⟨ok,update⟩ := written good nz kw vw stop (fun _ => space_)
  refine ⟨ok,?_,rfl,?_⟩
  · intro x y
    exact (update x y).trans (by rw [equiv])
  · change (wrote r (locate p.keys k) k v).f_used = r.f_used + 1
    simp [wrote,empty]

noncomputable def finalPair (o : Obj) (d : Draft) (q : Nat) :=
  let a := copyStart q o.f_used
  let prev := match d with
    | .moving p => p
    | _ => blank 0 -- unreachable at the cutover
  transfer o prev a (copyEnd q o.f_used o.f_cap - a)

theorem complete (phase : Phase o q d) (f : Form o.f_cap q) (g : Good o)
    (last : o.f_used = 4*q-1) :
    o.f_cap ≤ maxOld ∧ Prefix o (nextSize o.f_cap) o.f_cap (finalPair o d q) := by
  have sq := windows q f.2.1
  obtain ⟨p,rfl,ok,img⟩ := ready phase f (by omega)
  have sl := slice f (show beginCopy q ≤ o.f_used by omega) (bounds f g)
  have end_ := (sl.2.2.2.2.2.1 (by omega)).1
  have cap := f.1
  have big := (unit_exact f).2.2.2
  have eq : copyStart q o.f_used + (copyEnd q o.f_used o.f_cap - copyStart q o.f_used)
      = o.f_cap := by omega
  have done := transfer_ok g (show o.f_cap < nextSize o.f_cap by omega) img (Nat.le_of_eq eq)
  rw [eq] at done
  exact ⟨ok,done⟩

structure State where
  root : Obj
  draft : Draft

-- 'allow' combines the outcome of any directory and segment allocations
-- on this call. A failure leaves both the draft and the published root intact.
noncomputable def put (o : Obj) (d : Draft) (k v : Nat) (allow : Bool) : Bool × State :=
  if k = 0 then (false,⟨o,d⟩)
  else if o.f_cap = 0 then
    if allow then (true,⟨installKey o (blank 15) k v,.idle⟩) else (false,⟨o,d⟩)
  else
    let q := unitSize o.f_cap
    let i := locate o.f_keys.buf k
    let fresh := o.f_keys.buf.data i = 0
    if fresh ∧ beginInit q ≤ o.f_used ∧ o.f_used < beginCopy q ∧
       offset (initStart q o.f_used) = 0 ∧ (o.f_cap > maxOld ∨ allow = false) then (false,⟨o,d⟩)
    else if fresh ∧ o.f_used = 4*q-1 then
      (true,⟨installKey o (finalPair o d q) k v,.idle⟩)
    else (true,⟨wrote o i k v,maintain o d q i k v⟩)

def Refines (o : Obj) (d : Draft) (k v : Nat) (out : Bool × State) : Prop :=
  Valid out.2.root out.2.draft ∧ (∃ grant, Publish o k v grant out.1 out.2.root) ∧
  (out.1 = false → out.2 = ⟨o,d⟩)

theorem first (g : Good o) (z : o.f_cap = 0) (kw : k ≤ maxWord) (vw : v ≤ maxWord)
    (nz : k ≠ 0) (d : Draft) :
    Refines o d k v (true,⟨installKey o (blank 15) k v,.idle⟩) := by
  have miss : Missing o k := by
    rintro _ ⟨_,i,h,_⟩
    omega
  have used : o.f_used = 0 := by have := g.2.2.2.1; omega
  have img : Prefix o (nextSize o.f_cap) o.f_cap (blank 15) := by
    rw [z]; exact start o 15 (by decide)
  obtain ⟨ok,change,sz,cnt⟩ := finish g kw vw nz (by omega) miss img
  have cap : (installKey o (blank 15) k v).f_cap = 15 := by rw [sz,z]; rfl
  refine ⟨⟨ok,.inr ⟨2,?_,.idle (by dsimp [beginInit,span]; omega)⟩⟩,
    ⟨true,.grow nz ⟨miss,by omega⟩ (by omega) rfl ⟨ok,change⟩ sz⟩,by simp⟩
  change Form (installKey o (blank 15) k v).f_cap 2
  rw [cap]
  unfold Form Epoch.limit maxWord
  omega

theorem cutover (phase : Phase o q d) (f : Form o.f_cap q) (g : Good o)
    (kw : k ≤ maxWord) (vw : v ≤ maxWord) (nz : k ≠ 0)
    (miss : Missing o k) (last : o.f_used = 4*q-1) :
    Refines o d k v (true,⟨installKey o (finalPair o d q) k v,.idle⟩) := by
  obtain ⟨fits,all⟩ := complete phase f g last
  obtain ⟨ok,change,sz,cnt⟩ := finish g kw vw nz fits miss all
  have qq := f.2.1
  have win := windows (2*q) (by omega)
  have cap := (unit_exact f).2.1
  refine ⟨⟨ok,.inr ⟨2*q,?_,.idle (by dsimp; omega)⟩⟩,
    ⟨true,.grow nz ⟨miss,by omega⟩ fits rfl ⟨ok,change⟩ sz⟩,by simp⟩
  exact (double f fits).1

theorem put_refines (valid : Valid o d) (kw : k ≤ maxWord) (vw : v ≤ maxWord)
    (allow : Bool) : Refines o d k v (put o d k v allow) := by
  have g := valid.good
  unfold put
  split
  · rename_i z
    exact ⟨valid,⟨false,.zero z⟩,fun _ => rfl⟩
  rename_i nz
  split
  · rename_i z
    split
    · exact first g z kw vw nz d
    · have miss : Missing o k := by rintro _ ⟨_,i,h,_⟩; omega
      exact ⟨valid,⟨false,.denied miss (.inr rfl)⟩,fun _ => rfl⟩
  rename_i pos
  obtain ⟨q,f,phase⟩ := valid.phase.resolve_left (fun h => pos h.1)
  have stop := found k (space g pos)
  have half := (unit_exact f).2.1
  have lim := bounds f g
  simp only [(unit_exact f).1]
  split
  · rename_i h
    exact ⟨valid,⟨allow,.denied (absent g nz stop h.1) h.2.2.2.2⟩,fun _ => rfl⟩
  rename_i permitted
  split
  · rename_i last
    exact cutover phase f g kw vw nz (absent g nz stop last.1) last.2
  rename_i ordinary
  have room_ : o.f_keys.buf.data (locate o.f_keys.buf k) = 0 → o.f_used < o.f_cap/2 := by
    intro h
    have ne : o.f_used ≠ 4*q-1 := fun eq => ordinary ⟨h,eq⟩
    omega
  have reserved : o.f_keys.buf.data (locate o.f_keys.buf k) = 0 →
      o.f_used = beginInit q → o.f_cap ≤ maxOld := by
    intro fresh eq
    have win := windows q f.2.1
    exact Nat.le_of_not_gt (fun bad => permitted ⟨fresh,by omega,by omega,
      by simp [eq,initStart,offset],.inl bad⟩)
  exact ⟨⟨(written g nz kw vw stop room_).1,.inr ⟨q,f,
    maintained phase g f kw vw nz stop room_ reserved⟩⟩,
    ⟨allow,.store nz stop room_⟩,by simp⟩

end Inc
