-- Circular addresses cover the table exactly once in its first size steps.
theorem slot_lt {n k d : Nat} (hd : d < n) : slot n k d < n := by
  have := Nat.mod_lt k (by omega : 0 < n)
  unfold slot
  split <;> omega

theorem slot_inj {n k d e : Nat} (hd : d < n) (he : e < n)
    (same : slot n k d = slot n k e) : d = e := by
  have := Nat.mod_lt k (by omega : 0 < n)
  unfold slot at same
  split at same <;> split at same <;> omega

theorem slot_onto {n k j : Nat} (hj : j < n) : ∃ d < n, slot n k d = j := by
  have := Nat.mod_lt k (by omega : 0 < n)
  by_cases h : k % n ≤ j
  · refine ⟨j - k%n, by omega, ?_⟩
    unfold slot
    split <;> omega
  · refine ⟨n - k%n + j, by omega, ?_⟩
    unfold slot
    split <;> omega

theorem slot_next {n k d : Nat} (hd : d+1 < n) :
    slot n k (d+1) = if slot n k d + 1 = n then 0 else slot n k d + 1 := by
  have := Nat.mod_lt k (by omega : 0 < n)
  unfold slot
  split <;> split <;> split <;> omega

-- The size of an occupied prefix counts only nonzero keys.
theorem count_le (b : Buf) (n : Nat) : count b n ≤ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [count]
    split <;> omega

theorem count_zero (n m : Nat) : count (Buf.zero n) m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [count, ih]

theorem ordered_zero (n : Nat) : Ordered (Buf.zero n) := by simp [Ordered, Buf.zero]

theorem count_mono (b : Buf) {n m : Nat} (le : n ≤ m) : count b n ≤ count b m := by
  induction m with
  | zero =>
    have hn : n = 0 := by omega
    exact hn ▸ Nat.le_refl _
  | succ m ih =>
    by_cases h : n = m+1
    · exact h ▸ Nat.le_refl _
    · rw [count]
      exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

private theorem count_same_prefix (b : Buf) (i k n : Nat) (hi : n ≤ i) :
    count (b.put i k) n = count b n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [count, count, Buf.put_other _ _ _ _ (by omega), ih (by omega)]

theorem count_put {b : Buf} {i k n : Nat} (hi : i < n) (hk : k ≠ 0) :
    count (b.put i k) n = count b n + (if b.data i = 0 then 1 else 0) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [count, count]
    by_cases h : i = m
    · subst m
      rw [count_same_prefix _ _ _ _ (Nat.le_refl i), Buf.put_same, if_neg hk]
      split <;> omega
    · rw [Buf.put_other _ _ _ _ (Ne.symm h), ih (by omega)]
      omega

private theorem full_prefix (b : Buf) (n : Nat) (full : ∀ i, i < n → b.data i ≠ 0) :
    count b n = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [count, if_neg (full m (by omega)), ih (fun i hi => full i (by omega))]

-- A vacant position has a distance on the circular path. An earlier
-- matching key or vacancy takes priority over that particular witness.
theorem exists_stop {b : Buf} (k : Nat) (space : count b b.size < b.size) :
    ∃ i, Stop b k i := by
  have hole : ∃ i < b.size, b.data i = 0 := by
    apply Classical.byContradiction
    intro no
    have full := full_prefix b b.size (fun i hi h => no ⟨i,hi,h⟩)
    omega
  obtain ⟨i,hi,hole⟩ := hole
  obtain ⟨d,hd,eq⟩ := slot_onto (k := k) hi
  have forward : ∀ n, n ≤ d →
      (∃ i, Stop b k i) ∨
      (∀ e, e ≤ n → b.data (slot b.size k e) ≠ 0 ∧ b.data (slot b.size k e) ≠ k) := by
    intro n hn
    induction n with
    | zero =>
      by_cases h : b.data (slot b.size k 0) = 0 ∨ b.data (slot b.size k 0) = k
      · exact Or.inl ⟨_,⟨0,by omega,rfl,fun e he => by omega⟩,h⟩
      · right
        intro e he
        have : e = 0 := by omega
        subst e
        exact ⟨fun h0 => h (.inl h0),fun h1 => h (.inr h1)⟩
    | succ n ih =>
      rcases ih (by omega) with found | checked
      · exact .inl found
      by_cases h : b.data (slot b.size k (n+1)) = 0 ∨ b.data (slot b.size k (n+1)) = k
      · exact Or.inl ⟨_,⟨n+1,by omega,rfl,fun e he => checked e (by omega)⟩,h⟩
      · right
        intro e he
        by_cases earlier : e ≤ n
        · exact checked e earlier
        have : e = n + 1 := by omega
        subst e
        exact ⟨fun h0 => h (.inl h0),fun h1 => h (.inr h1)⟩
  rcases forward d (Nat.le_refl d) with found | checked
  · exact found
  · exact False.elim ((checked d (Nat.le_refl d)).1 (by rwa [eq]))

theorem stop_lt {b : Buf} {k i : Nat} (hs : Stop b k i) : i < b.size := by
  obtain ⟨d,hd,rfl,_⟩ := hs.1
  exact slot_lt hd

theorem stop_unique {b : Buf} {k i j : Nat} (hs : Stop b k i) (ht : Stop b k j) :
    i = j := by
  obtain ⟨⟨d,_,rfl,priorD⟩,atD⟩ := hs
  obtain ⟨⟨e,_,rfl,priorE⟩,atE⟩ := ht
  rcases Nat.lt_trichotomy d e with lt | eq | gt
  · exact False.elim (atD.elim (priorE d lt).1 (priorE d lt).2)
  · rw [eq]
  · exact False.elim (atE.elim (priorD e gt).1 (priorD e gt).2)

theorem stop_key {b : Buf} {k i j : Nat} (ord : Ordered b) (hk : k ≠ 0)
    (hs : Stop b k i) (hj : j < b.size) (key : b.data j = k) : j = i := by
  have scanned := ord j hj (by rwa [key])
  rw [key] at scanned
  exact stop_unique ⟨scanned,Or.inr key⟩ hs

theorem key_unique {b : Buf} {i j : Nat} (ord : Ordered b) (hi : i < b.size)
    (hj : j < b.size) (nz : b.data i ≠ 0) (same : b.data i = b.data j) : i = j :=
  (stop_key ord nz ⟨ord i hi nz,Or.inr rfl⟩ hj same.symm).symm

-- No insertion can hide a different key behind a vacancy. A key's own
-- path cannot revisit its destination before reaching it.
theorem ordered_put {b : Buf} {k i : Nat} (ord : Ordered b) (hk : k ≠ 0)
    (hs : Stop b k i) : Ordered (b.put i k) := by
  intro j hj nz
  by_cases eq : j = i
  · subst j
    rw [Buf.put_same]
    obtain ⟨d,hd,atD,prior⟩ := hs.1
    refine ⟨d,hd,atD,?_⟩
    intro e he
    have other : slot b.size k e ≠ i := by
      intro same
      have := slot_inj (by omega) hd (same.trans atD)
      omega
    rw [Buf.put_size, Buf.put_other _ _ _ _ other]
    exact prior e he
  · rw [Buf.put_other _ _ _ _ eq] at nz ⊢
    obtain ⟨d,hd,atD,prior⟩ := ord j hj nz
    refine ⟨d,hd,atD,?_⟩
    intro e he
    rw [Buf.put_size]
    by_cases touches : slot b.size (b.data j) e = i
    · rw [touches, Buf.put_same]
      exact ⟨hk,fun same => eq (stop_key ord hk hs hj same.symm)⟩
    · rw [Buf.put_other _ _ _ _ touches]
      exact prior e he

theorem entry_put {b c : Buf} {k i : Nat} (v x y : Nat) (ord : Ordered b)
    (hk : k ≠ 0) (hs : Stop b k i) :
    Entry (b.put i k) (c.put i v) b.size x y ↔
    (x = k ∧ y = v) ∨ (x ≠ k ∧ Entry b c b.size x y) := by
  constructor
  · rintro ⟨nz,j,hj,key,val⟩
    by_cases eq : j = i
    · subst j
      rw [Buf.put_same] at key val
      exact Or.inl ⟨key.symm,val.symm⟩
    · rw [Buf.put_other _ _ _ _ eq] at key val
      exact Or.inr ⟨fun same => eq (stop_key ord hk hs hj (key.trans same)), nz,j,hj,key,val⟩
  · rintro (⟨rfl,rfl⟩ | ⟨ne,nz,j,hj,key,val⟩)
    · exact ⟨hk,i,stop_lt hs,Buf.put_same _ _ _,Buf.put_same _ _ _⟩
    · have other : j ≠ i := by
        intro eq
        subst j
        exact hs.2.elim (fun empty => nz (key.symm.trans empty))
          (fun matchK => ne (key.symm.trans matchK))
      exact ⟨nz,j,hj,(Buf.put_other _ _ _ _ other).trans key,
                      (Buf.put_other _ _ _ _ other).trans val⟩
-- A concrete bound on guard evaluations applies to all four probe loops.
theorem probe_run {S : Type} {b : Buf} {k i : Nat} (hs : Stop b k i)
    (st : Nat → S) (c : CL.Expr S Bool) (step : CL.Cmd S Bool)
    (guard : ∀ j, j < b.size → c (st j) = some (decide (b.data j ≠ 0 ∧ b.data j ≠ k)))
    (move : ∀ j, j < b.size → ∀ f,
      step f (st j) = some (st (if j+1 = b.size then 0 else j+1),none))
    (fuel : Nat) (enough : b.size ≤ fuel) :
    CL.loop c step fuel (st (k % b.size)) = some (st i,none) := by
  obtain ⟨⟨d,hd,eq,before⟩,last⟩ := hs
  have run (f e : Nat) (le : e ≤ d) (room : d-e < f) :
      CL.loop c step f (st (slot b.size k e)) = some (st i,none) := by
    induction f generalizing e with
    | zero => omega
    | succ f ih =>
      have valid : slot b.size k e < b.size := slot_lt (by omega)
      rw [CL.loop, guard _ valid]
      by_cases done : e = d
      · subst e
        rw [← eq]
        rcases last with h|h <;> simp [h]
      · have take := before e (by omega)
        have next := ih (e+1) (by omega) (by omega)
        rw [slot_next (by omega : e+1 < b.size)] at next
        simpa [take.1,take.2,move _ valid] using next
  have start : slot b.size k 0 = k % b.size := by
    simp [slot, Nat.mod_lt k (by omega : 0 < b.size)]
  simpa only [start] using run fuel 0 (by omega) (by omega)

theorem space {o : Obj} (ho : Good o) (positive : o.f_cap ≠ 0) :
    count o.f_keys.buf o.f_keys.buf.size < o.f_keys.buf.size := by
  rw [ho.2.1,ho.2.2.2.2.1]
  have := ho.2.2.2.1
  omega

theorem absent {o : Obj} {k i : Nat} (ho : Good o) (hk : k ≠ 0)
    (hs : Stop o.f_keys.buf k i) (zero : o.f_keys.buf.data i = 0) : Missing o k := by
  rintro v ⟨_,j,hj,key,_⟩
  have eq := stop_key ho.2.2.2.2.2 hk hs (Nat.lt_of_lt_of_eq hj ho.2.1.symm) key
  subst j
  exact hk (key.symm.trans zero)

theorem missing_at {o : Obj} {k : Nat} (ho : Good o) (hk : k ≠ 0) (missing : Missing o k)
    (j : Nat) (hj : j < o.f_keys.buf.size) : o.f_keys.buf.data j ≠ k := by
  intro eq
  exact missing _ ⟨hk,j,Nat.lt_of_lt_of_eq hj ho.2.1,eq,rfl⟩

theorem maps_unique {o : Obj} (ho : Good o) {k x y : Nat}
    (hx : Maps o k x) (hy : Maps o k y) : x = y := by
  obtain ⟨hk,i,hi,ki,vi⟩ := hx
  obtain ⟨_,j,hj,kj,vj⟩ := hy
  have eq := key_unique ho.2.2.2.2.2 (Nat.lt_of_lt_of_eq hi ho.2.1.symm) (Nat.lt_of_lt_of_eq hj ho.2.1.symm)
    (ki ▸ hk) (ki.trans kj.symm)
  subst j
  exact vi.symm.trans vj
namespace F_table_put
theorem search (a : Args) (p : Permit) (hv : valid a) (nz : a.p_t.f_cap ≠ 0)
    (fuel : Nat) (enough : a.p_t.f_cap ≤ fuel) :
    ∃ i, Stop a.p_t.f_keys.buf a.p_k i ∧
      CL.loop cond1 step1 fuel {init a p with v_i := a.p_k % a.p_t.f_cap} =
        some ({init a p with v_i := i}, none) := by
  obtain ⟨i,hs⟩ := exists_stop a.p_k (space hv.1 nz)
  have sz := hv.1.2.1
  refine ⟨i,hs,?_⟩
  rw [← sz]
  apply probe_run hs (fun j => {init a p with v_i := j}) cond1 step1
  · intro j hj
    have read := Heap.load_live hv.1.1.1.1.1 hj
    by_cases z : a.p_t.f_keys.buf.data j = 0 <;>
      simp [cond1, init, CL.both, CL.ne, CL.get, CL.lit, read, z]
  · intro j hj f
    have room : j+1 ≤ maxWord := Nat.le_trans hj (sz.symm ▸ hv.1.1.2.2.1)
    rw [sz]
    by_cases wrap : j + 1 = a.p_t.f_cap <;>
      simp [step1, CL.seq, CL.assign, CL.add, CL.branch, CL.eq, CL.get, CL.lit, CL.skip, init, hv.1.1.2.2.1, room, wrap]
  · rwa [sz]
end F_table_put

namespace F_table_get
theorem search (a : Args) (p : Permit) (hv : valid a) (nz : a.p_t.f_cap ≠ 0)
    (fuel : Nat) (enough : a.p_t.f_cap ≤ fuel) :
    ∃ i, Stop a.p_t.f_keys.buf a.p_k i ∧
      CL.loop cond1 step1 fuel {init a p with v_i := a.p_k % a.p_t.f_cap} =
        some ({init a p with v_i := i}, none) := by
  obtain ⟨i,hs⟩ := exists_stop a.p_k (space hv.1 nz)
  have sz := hv.1.2.1
  refine ⟨i,hs,?_⟩
  rw [← sz]
  apply probe_run hs (fun j => {init a p with v_i := j}) cond1 step1
  · intro j hj
    have read := Heap.load_live hv.1.1.1.1.1 hj
    by_cases z : a.p_t.f_keys.buf.data j = 0 <;>
      simp [cond1, init, CL.both, CL.ne, CL.get, CL.lit, read, z]
  · intro j hj f
    have room : j+1 ≤ maxWord := Nat.le_trans hj (sz.symm ▸ hv.1.1.2.2.1)
    rw [sz]
    by_cases wrap : j + 1 = a.p_t.f_cap <;>
      simp [step1, CL.seq, CL.assign, CL.add, CL.branch, CL.eq, CL.get, CL.lit, CL.skip, init, hv.1.1.2.2.1, room, wrap]
  · rwa [sz]
end F_table_get

namespace F_table_get
theorem proved : Claim := by
  intro a p hv
  by_cases early : a.p_k = 0 ∨ a.p_t.f_cap = 0
  · refine ⟨0, init a p, false,?_,hv.1,rfl,?_⟩
    · rcases early with h|h <;>
        simp [body, CL.seq, CL.branch, CL.either, CL.eq, CL.get, CL.lit, CL.ret, init, h]
    · rintro _ ⟨nz, j, hj, _⟩
      omega
  obtain ⟨hk,nz⟩ := not_or.mp early
  obtain ⟨i,hs,loop⟩ := search a p hv nz a.p_t.f_cap (by omega)
  let here := {init a p with v_i := i}
  have before (t : State) (r : Bool) (run : rest1 a.p_t.f_cap here = some (t,some r)) :
      body a.p_t.f_cap (init a p) = some (t,some r) := by
    have first : (CL.loop cond1 step1) a.p_t.f_cap {init a p with v_i := a.p_k % a.p_t.f_cap} =
        some (here, none) := loop
    simp only [body]
    rw [CL.seq_continue (t := init a p), CL.seq_continue (t := {init a p with v_i := a.p_k % a.p_t.f_cap}),
      CL.seq_continue first, run]
    · simp [CL.assign,CL.umod,CL.get,init,nz]
    · simp [CL.branch,CL.either,CL.eq,CL.get,CL.lit,CL.skip,init,nz,hk]
  have hi := stop_lt hs
  have readK := Heap.load_live hv.1.1.1.1.1 hi
  have lt := Nat.lt_of_lt_of_eq hi hv.1.2.1
  by_cases empty : a.p_t.f_keys.buf.data i = 0
  · refine ⟨a.p_t.f_cap,here,false,before _ _ ?_,hv.1,rfl,absent hv.1 hk hs empty⟩
    simp [rest1,here,init,CL.seq,CL.branch,CL.eq,CL.get,CL.lit,CL.ret,empty,readK]
  have readV := Heap.load_live hv.1.1.2.1.1.1 (Nat.lt_of_lt_of_eq lt hv.1.2.2.1.symm)
  let v := a.p_t.f_values.buf.data i
  refine ⟨a.p_t.f_cap,{here with a := {a with p_out := a.p_out.put 0 v}},true,
    before _ _ ?_,hv.1,?_⟩
  · simp [rest1,here,init,CL.seq,CL.branch,CL.eq,CL.get,CL.lit,CL.store,CL.skip,CL.ret,
      empty,readK,readV,hv.2.2.2,v]
  · simp only [post, if_true, Buf.put_same]
    exact ⟨⟨hk,i,lt,hs.2.resolve_left empty,rfl⟩,trivial⟩
end F_table_get
namespace F_table_put

-- The two old owners remain live while their new arrays are being filled.
def staged (a : Args) (p : Permit) (i n j h : Nat) (x y : Buf) : State :=
  let o := a.p_t
  let l := {o.f_keys with issued := o.f_keys.issued + 1, tmp := some x}
  let r := {o.f_values with issued := o.f_values.issued + 1, tmp := some y}
  ⟨{a with p_t := {o with f_keys := l, f_values := r}},p,i,n,j,h,false,false⟩

-- After j old slots exactly the entries of the old prefix have migrated.
private def Moved (o : Obj) (n j : Nat) (x y : Buf) : Prop :=
  x.size = n ∧ y.size = n ∧ x.ok ∧ y.ok ∧ Ordered x ∧
  count x n = count o.f_keys.buf j ∧
  ∀ k v, Entry x y n k v ↔ Entry o.f_keys.buf o.f_values.buf j k v

private theorem moved_skip {o : Obj} {n j : Nat} {x y : Buf} (m : Moved o n j x y)
    (vacant : o.f_keys.buf.data j = 0) : Moved o n (j+1) x y := by
  obtain ⟨sx,sy,ox,oy,ord,num,pairs⟩ := m
  refine ⟨sx,sy,ox,oy,ord, by simp [count, vacant, num], ?_⟩
  intro k v
  rw [pairs]
  constructor
  · rintro ⟨hk,t,lt,key,val⟩
    exact ⟨hk,t,by omega,key,val⟩
  · rintro ⟨hk,t,lt,key,val⟩
    have ne : t ≠ j := by intro h; subst t; exact hk (key.symm.trans vacant)
    exact ⟨hk,t,by omega,key,val⟩

-- An occupied old slot has not occurred earlier since the old keys are unique.
private theorem next_absent {o : Obj} {n j : Nat} {x y : Buf} (m : Moved o n j x y)
    (ord : Ordered o.f_keys.buf) (hj : j < o.f_keys.buf.size) (nz : o.f_keys.buf.data j ≠ 0)
    (v : Nat) : ¬ Entry x y n (o.f_keys.buf.data j) v := by
  intro hit
  obtain ⟨_,t,lt,key,_⟩ := (m.2.2.2.2.2.2 _ v).mp hit
  exact (Nat.ne_of_lt lt) (key_unique ord hj (by omega) nz key.symm).symm

private theorem moved_add {o : Obj} {n j h : Nat} {x y : Buf} (m : Moved o n j x y)
    (kw : o.f_keys.buf.data j ≤ maxWord) (vw : o.f_values.buf.data j ≤ maxWord)
    (nz : o.f_keys.buf.data j ≠ 0) (stop : Stop x (o.f_keys.buf.data j) h)
    (empty : x.data h = 0) (absent : ∀ v, ¬ Entry x y n (o.f_keys.buf.data j) v) :
    Moved o n (j+1) (x.put h (o.f_keys.buf.data j)) (y.put h (o.f_values.buf.data j)) := by
  obtain ⟨sx,sy,ox,oy,ord,num,pairs⟩ := m
  subst n
  refine ⟨rfl,sy,Buf.ok_put ox _ kw,Buf.ok_put oy _ vw,ordered_put ord nz stop,?_,?_⟩
  · rw [count_put (stop_lt stop) nz, num]
    simp [count,empty,nz]
  intro k v
  rw [entry_put _ _ _ ord nz stop]
  constructor
  · rintro (⟨rfl,rfl⟩|⟨_,old⟩)
    · exact ⟨nz,j,Nat.lt_succ_self _,rfl,rfl⟩
    obtain ⟨nk,t,lt,key,val⟩ := (pairs k v).mp old
    exact ⟨nk,t,by omega,key,val⟩
  · rintro ⟨nk,t,lt,key,val⟩
    by_cases h : t = j
    · subst t
      exact Or.inl ⟨key.symm,val.symm⟩
    have old := (pairs k v).mpr ⟨nk,t,by omega,key,val⟩
    exact Or.inr ⟨fun e => absent v (e ▸ old),old⟩

-- During migration a search for an old key is a search for a vacant slot.
private theorem fresh_probe (a : Args) (p : Permit) (i n j fuel : Nat)
    {x y : Buf} (sx : x.size = n) (bytes : n ≤ maxWord / 8) (fuelOk : n ≤ fuel)
    (space : count x n < n) (k : Nat) (nz : k ≠ 0)
    (absent : ∀ v, ¬ Entry x y n k v) :
    ∃ h, CL.loop cond3 step3 fuel (staged a p i n j (k % n) x y) =
      some (staged a p i n j h x y, none) ∧ Stop x k h ∧ x.data h = 0 := by
  have ne : ∀ z, z < x.size → x.data z ≠ k := by
    intro z hz eq
    exact absent (y.data z) ⟨nz,z,by omega,eq,rfl⟩
  obtain ⟨h,hs⟩ := exists_stop k (by rw [sx]; exact space : count x x.size < x.size)
  refine ⟨h,?_,hs,hs.2.resolve_right (ne h (stop_lt hs))⟩
  subst n
  refine probe_run hs (fun h => staged a p i x.size j h x y) cond3 step3 ?_ ?_ fuel fuelOk
  · intro z hz
    simp [cond3,CL.ne,CL.get,CL.lit,staged,Heap.freshLoad,hz,ne z hz]
  · intro z hz f
    have inc : z + 1 ≤ maxWord := by unfold maxWord at *; omega
    have fits : x.size ≤ maxWord := by unfold maxWord at *; omega
    by_cases wrap : z + 1 = x.size <;>
      simp [step3,CL.seq,CL.assign,CL.branch,CL.eq,CL.add,CL.get,CL.lit,CL.skip,
        staged,inc,wrap,fits]

-- Both stores address the same new slot and read the same old slot.
private theorem fresh_writes (a : Args) (p : Permit) (i n j h fuel : Nat) (x y : Buf)
    (hv : valid a) (hj : j < a.p_t.f_cap) (hx : h < x.size) (hy : h < y.size) :
    rest3 fuel (staged a p i n j h x y) =
      some (staged a p i n j h (x.put h (a.p_t.f_keys.buf.data j))
        (y.put h (a.p_t.f_values.buf.data j)),none) := by
  obtain ⟨ka,va,_⟩ := hv.1.1
  obtain ⟨sk,sv,_⟩ := hv.1.2
  simp [rest3, CL.seq, CL.get, staged, Heap.load, ka.1.1, va.1.1, sk, sv, hj,
    Heap.freshStore, hx, hy]

private theorem migrate_one (a : Args) (p : Permit) (i n j h fuel : Nat) (x y : Buf)
    (hv : valid a) (large : a.p_t.f_cap < n) (bytes : n ≤ maxWord / 8)
    (hj : j < a.p_t.f_cap) (m : Moved a.p_t n j x y) (enough : n ≤ fuel) :
    ∃ l u w, step2 fuel (staged a p i n j h x y) =
        some (staged a p i n (j+1) l u w, none) ∧ Moved a.p_t n (j+1) u w := by
  obtain ⟨ka,va,cap,_⟩ := hv.1.1
  obtain ⟨sk,sv,_,_,old⟩ := hv.1.2
  have next : j + 1 ≤ maxWord := by omega
  by_cases nz : a.p_t.f_keys.buf.data j = 0
  · refine ⟨h,x,y,?_,moved_skip m nz⟩
    simp [step2,CL.seq,CL.branch,CL.ne,CL.get,CL.lit,CL.skip,CL.assign,CL.add,
      staged,Heap.load,ka.1.1,sk,hj,nz,next]
  have ki : j < a.p_t.f_keys.buf.size := by omega
  have vi : j < a.p_t.f_values.buf.size := by omega
  have absent := next_absent m old ki nz
  have room : count x n < n := by
    rw [m.2.2.2.2.2.1]
    exact Nat.lt_of_le_of_lt (count_le _ _) (by omega)
  obtain ⟨l,run,stop,empty⟩ := fresh_probe a p i n j fuel m.1 bytes enough room _ nz absent
  have lx := stop_lt stop
  have ly : l < y.size := by rw [m.2.1,←m.1]; exact lx
  have write := fresh_writes a p i n j l fuel x y hv hj lx ly
  refine ⟨l,_,_,?_,moved_add m (ka.2.2 _ ki) (va.2.2 _ vi) nz stop empty absent⟩
  have pos : n ≠ 0 := by omega
  simp only [staged, ka.1.1] at run write
  simp [step2,CL.seq,CL.branch,CL.ne,CL.get,CL.lit,CL.assign,CL.add,CL.umod,
    staged,Heap.load,ka.1.1,sk,hj,nz,next,pos,run,write]

-- Reserve n guard evaluations for each inner probe. Only outer steps
-- consume fuel as the source index advances from j to the old capacity.
private theorem migrate_rest (a : Args) (p : Permit) (i n j h fuel : Nat) (x y : Buf)
    (hv : valid a) (large : a.p_t.f_cap < n) (bytes : n ≤ maxWord / 8)
    (hj : j ≤ a.p_t.f_cap) (m : Moved a.p_t n j x y)
    (enough : a.p_t.f_cap - j + n + 1 < fuel) :
    ∃ l u w, CL.loop cond2 step2 fuel (staged a p i n j h x y) =
      some (staged a p i n a.p_t.f_cap l u w, none) ∧ Moved a.p_t n a.p_t.f_cap u w := by
  induction fuel generalizing j h x y with
  | zero => omega
  | succ f ih =>
    have test : cond2 (staged a p i n j h x y) = some (decide (j < a.p_t.f_cap)) := rfl
    by_cases take : j < a.p_t.f_cap
    · obtain ⟨l,u,w,step,moved⟩ := migrate_one a p i n j h f x y hv large bytes take m (by omega)
      obtain ⟨last,r,s,tail,final⟩ := ih (j+1) l u w (by omega) moved (by omega)
      refine ⟨last,r,s,?_,final⟩
      rw [CL.loop,test]
      simp [take,step,tail]
    · have done : j = a.p_t.f_cap := by omega
      subst j
      refine ⟨h,x,y,?_,m⟩
      rw [CL.loop,test]
      simp

theorem rehash (a : Args) (p : Permit) (i n fuel : Nat) (hv : valid a)
    (large : a.p_t.f_cap < n) (bytes : n ≤ maxWord / 8)
    (hf : a.p_t.f_cap + n + 1 < fuel) :
    ∃ h x y, CL.loop cond2 step2 fuel (staged a p i n 0 0 (Buf.zero n) (Buf.zero n)) =
      some (staged a p i n a.p_t.f_cap h x y, none) ∧
      x.size = n ∧ y.size = n ∧ x.ok ∧ y.ok ∧ Ordered x ∧ count x n = a.p_t.f_used ∧
      ∀ k v, Entry x y n k v ↔ Maps a.p_t k v := by
  have start : Moved a.p_t n 0 (Buf.zero n) (Buf.zero n) := by
    refine ⟨rfl,rfl,Buf.zero_ok bytes,Buf.zero_ok bytes,ordered_zero n,count_zero n n,?_⟩
    intro k v
    simp [Entry]
    omega
  obtain ⟨h,x,y,run,sx,sy,ox,oy,ord,num,pairs⟩ :=
    migrate_rest a p i n 0 0 fuel _ _ hv large bytes (Nat.zero_le _) start hf
  exact ⟨h,x,y,run,sx,sy,ox,oy,ord,num.trans hv.1.2.2.2.2.1,pairs⟩

end F_table_put
namespace F_table_put

def changed (h : Heap) (i z : Nat) : Heap := {h with buf := h.buf.put i z}
def wrote (o : Obj) (i k v : Nat) : Obj :=
  ⟨changed o.f_keys i k, changed o.f_values i v, o.f_cap,
   o.f_used + (if o.f_keys.buf.data i = 0 then 1 else 0), o.cancelled⟩

theorem written {o : Obj} {k i v : Nat} (ho : Good o) (hk : k ≠ 0)
    (kw : k ≤ maxWord) (vw : v ≤ maxWord) (hs : Stop o.f_keys.buf k i)
    (room : o.f_keys.buf.data i = 0 → o.f_used < o.f_cap / 2) :
    Good (wrote o i k v) ∧ Updated o (wrote o i k v) k v := by
  obtain ⟨kl,vl,cap,_⟩ := ho.1
  obtain ⟨ks,vs,limit,num,ord⟩ := ho.2
  have hi := Nat.lt_of_lt_of_eq (stop_lt hs) ks
  have next : (wrote o i k v).f_used ≤ o.f_cap/2 := by
    simp only [wrote]
    split <;> grind
  refine ⟨⟨⟨⟨kl.1,Buf.ok_put kl.2 i kw⟩,⟨vl.1,Buf.ok_put vl.2 i vw⟩,cap,?_⟩,
    ks,vs,next,?_,ordered_put ord hk hs⟩,?_⟩
  · exact Nat.le_trans next (by omega)
  · simp only [wrote,changed,count_put hi hk,num]
  · intro x y
    have e := entry_put (c := o.f_values.buf) v x y ord hk hs
    rw [ks] at e
    exact e

theorem overwrite {o : Obj} {k i v : Nat} (key : o.f_keys.buf.data i = k) (hk : k ≠ 0) :
    wrote o i k v = {o with f_values := changed o.f_values i v} := by
  have same : o.f_keys.buf.put i k = o.f_keys.buf := by
    unfold Buf.put
    congr
    funext j
    by_cases h : j = i <;> simp [h,key]
  simp [wrote,changed,key,hk,same]

def install (old : Heap) (fresh : Buf) : Heap :=
  ⟨old.issued + 1,old.issued,fresh,none,false⟩

def replaced (o : Obj) (n : Nat) (x y : Buf) : Obj :=
  ⟨install o.f_keys x,install o.f_values y,n,o.f_used,o.cancelled⟩

-- The four loops in the source share one execution budget.
theorem commit (a : Args) (p : Permit) (i n h f : Nat) (x y : Buf)
    (hv : valid a) (hk : a.p_k ≠ 0) (missing : Missing a.p_t a.p_k)
    (hf : n ≤ f) (bytes : n ≤ maxWord / 8) (room : a.p_t.f_used < n/2)
    (sx : x.size = n) (sy : y.size = n) (ox : x.ok) (oy : y.ok)
    (ord : Ordered x) (num : count x n = a.p_t.f_used)
    (pairs : ∀ k v, Entry x y n k v ↔ Maps a.p_t k v) :
    let m := replaced a.p_t n x y
    ∃ z, rest2 f (staged a p i n a.p_t.f_cap h x y) =
      some (⟨{a with p_t := m},p,z,n,a.p_t.f_cap,h,true,true⟩,none) ∧
      Good m ∧ Stop x a.p_k z ∧ x.data z = 0 := by
  let m := replaced a.p_t n x y
  have npos : 0 < n := by omega
  have bound : n ≤ maxWord := by omega
  have good : Good m :=
    ⟨⟨Heap.installed_ok _ ox (by omega),Heap.installed_ok _ oy (by omega),bound,hv.1.1.2.2.2⟩,
      sx,sy,by exact Nat.le_of_lt room,num,ord⟩
  have ne (j : Nat) (hj : j < x.size) : x.data j ≠ a.p_k := by
    intro eq
    exact missing _ ((pairs a.p_k (y.data j)).mp ⟨hk,j,by omega,eq,rfl⟩)
  obtain ⟨z,stop⟩ := exists_stop a.p_k (b := x) (by rw [sx,num]; omega)
  let st := fun j => (⟨{a with p_t := m},p,j,n,a.p_t.f_cap,h,true,true⟩ : State)
  have loop : CL.loop cond4 step4 f (st (a.p_k % n)) = some (st z,none) := by
    rw [← sx]
    apply probe_run stop st cond4 step4
    · intro j hj
      have read := Heap.load_live good.1.1.1.1 hj
      simp [cond4,st,CL.ne,CL.get,CL.lit,read,show m.f_keys.buf = x from rfl,ne j hj]
    · intro j hj budget
      have add : j+1 ≤ maxWord := by omega
      rw [sx]
      by_cases wrap : j+1 = n <;>
        simp [st,step4,CL.seq,CL.branch,CL.assign,CL.get,CL.lit,CL.add,CL.eq,CL.skip,add,wrap,bound]
    · omega
  refine ⟨z,?_,good,stop,stop.2.resolve_right (ne z (stop_lt stop))⟩
  obtain ⟨ka,va,_⟩ := hv.1.1
  obtain ⟨ks,vs,_⟩ := hv.1.2
  have run : rest2 f (staged a p i n a.p_t.f_cap h x y) = CL.loop cond4 step4 f (st (a.p_k % n)) := by
    by_cases zero : a.p_t.f_cap = 0 <;>
      simp [rest2,staged,CL.seq,CL.branch,CL.assign,CL.get,CL.lit,CL.umod,
        Heap.free, Heap.install, ka.1.1, va.1.1, ks, vs, zero, ka.1.count, va.1.count,
        Nat.ne_of_gt npos,st,m,replaced,install]
  exact run.trans loop

end F_table_put
namespace F_table_put
-- Names for two short pieces of body. The final proof uses definitional
-- equality to check their exact correspondence to the generated commands.
def inspect : CL.Cmd State Bool :=
  CL.branch (CL.ne (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit 0))
    (CL.seq (CL.assign (fun (s : State) x => {s with v_i := x})
      (CL.umod (CL.get (fun s => s.a.p_k)) (CL.get (fun s => s.a.p_t.f_cap))))
      (CL.seq (CL.loop cond1 step1) rest1)) CL.skip

def place : CL.Cmd State Bool :=
  CL.seq (fun _ s => (s.a.p_t.f_keys.store s.v_i s.a.p_k).bind fun h =>
          some ({s with a := {s.a with p_t := {s.a.p_t with f_keys := h}}}, none))
    (CL.seq (fun _ s => (s.a.p_t.f_values.store s.v_i s.a.p_v).bind fun h =>
          some ({s with a := {s.a with p_t := {s.a.p_t with f_values := h}}}, none))
      (CL.seq (CL.assign (fun (s : State) x => {s with a := {s.a with p_t := {s.a.p_t with f_used := x}}})
        (CL.add (CL.get (fun s => s.a.p_t.f_used)) (CL.lit 1))) (CL.ret (CL.lit true))))

theorem place_run (s : State) (f : Nat) (ok : Good s.a.p_t)
    (stop : Stop s.a.p_t.f_keys.buf s.a.p_k s.v_i)
    (zero : s.a.p_t.f_keys.buf.data s.v_i = 0) :
    place f s = some ({s with a := {s.a with p_t := wrote s.a.p_t s.v_i s.a.p_k s.a.p_v}}, some true) := by
  obtain ⟨ks,vs,small,_⟩ := ok.2
  have lt := Nat.lt_of_lt_of_eq (stop_lt stop) ks
  have enough : s.a.p_t.f_used + 1 ≤ maxWord := by
    have := ok.1.2.2.1
    omega
  simp [place, CL.seq, CL.assign, CL.add, CL.get, CL.lit, CL.ret, Heap.store, ok.1.1.1.1,
    ok.1.2.1.1.1, ks, vs, lt, enough, wrote, changed, zero]

theorem inspected (a : Args) (p : Permit) (hv : valid a) (hk : a.p_k ≠ 0)
    (f : Nat) (hf : a.p_t.f_cap ≤ f) :
    (∃ t, inspect f (init a p) = some (t,some true) ∧ Good t.a.p_t ∧ post a t.a p true) ∨
    (∃ i, inspect f (init a p) = some ({init a p with v_i := i},none) ∧
       Missing a.p_t a.p_k ∧ (a.p_t.f_cap ≠ 0 → Stop a.p_t.f_keys.buf a.p_k i ∧
         a.p_t.f_keys.buf.data i = 0)) := by
  by_cases empty : a.p_t.f_cap = 0
  · refine Or.inr ⟨0,by simp [inspect,init,CL.branch,CL.ne,CL.get,CL.lit,CL.skip,empty],?_,by simp [empty]⟩
    simp [Missing, Maps, Entry, empty]
  obtain ⟨i,stop,run⟩ := search a p hv empty f hf
  let here := {init a p with v_i := i}
  have enter : inspect f (init a p) = rest1 f here := by
    have guard : CL.ne (CL.get (fun s : State => s.a.p_t.f_cap)) (CL.lit 0) (init a p) = some true := by
      simp [CL.ne,CL.get,CL.lit,init,empty]
    simp only [inspect,CL.branch,guard,Option.bind_some,if_true]
    rw [CL.seq_continue (t := {init a p with v_i := a.p_k % a.p_t.f_cap}), CL.seq_continue run]
    · rfl
    · simp [CL.assign,CL.umod,CL.get,init,empty]
  have readK := Heap.load_live hv.1.1.1.1.1 (stop_lt stop)
  by_cases zero : a.p_t.f_keys.buf.data i = 0
  ·
    refine Or.inr ⟨i,?_,absent hv.1 hk stop zero,fun _ => ⟨stop,zero⟩⟩
    rw [enter]
    simp [rest1,here,init,CL.branch,CL.eq,CL.get,CL.skip,readK,zero,Ne.symm hk]
  have key := stop.2.resolve_left zero
  have hi := Nat.lt_of_lt_of_eq (stop_lt stop) hv.1.2.1
  have hit : ¬ Missing a.p_t a.p_k := fun no => no _ ⟨hk,i,hi,key,rfl⟩
  have stable : ¬ NeedsGrowth a.p_t a.p_k := fun h => hit h.1
  obtain ⟨good,update⟩ := written hv.1 hk hv.2.1 hv.2.2 stop (fun h => False.elim (zero h))
  rw [overwrite key hk] at good update
  let o := {a.p_t with f_values := changed a.p_t.f_values i a.p_v}
  refine Or.inl ⟨{here with a := {a with p_t := o}},?_,good,?_⟩
  · rw [enter]
    simp [rest1,here,init,CL.seq,CL.branch,CL.eq,CL.get,CL.lit,CL.ret,readK,key,
      Heap.store,hv.1.1.2.1.1.1,hv.1.2.2.1,hi,o,changed]
  · rw [post, if_neg hk, if_neg stable, if_neg hit]
    exact ⟨rfl,update,rfl,rfl,rfl,rfl⟩
end F_table_put
namespace F_table_put

private theorem take_branch {c : CL.Expr State Bool} {yes no tail : CL.Cmd State Bool}
    {f : Nat} {s : State} (test : c s = some true) :
    CL.seq (CL.branch c yes no) tail f s = CL.seq yes tail f s := by
  simp [CL.seq,CL.branch,test]

private theorem pass {a b tail : CL.Cmd State Bool} {f : Nat} {s t : State}
    (run : a f s = some (t,none)) :
    CL.seq (CL.seq a b) tail f s = CL.seq b tail f t := by
  unfold CL.seq
  simp [run]

theorem proved : Claim := by
  intro a p hv
  by_cases hk : a.p_k = 0
  · refine ⟨0,init a p,false,?_,hv.1,?_⟩
    · simp [body,init,CL.seq,CL.branch,CL.eq,CL.get,CL.lit,CL.ret,hk]
    · simp [post,hk,init]
  let n := nextSize a.p_t.f_cap
  let f := a.p_t.f_cap + n + 2
  have enough : a.p_t.f_cap + n + 1 < f := Nat.lt_succ_self _
  refine ⟨f,?_⟩
  unfold body
  rw [CL.seq_continue (t := init a p),CL.seq_continue (t := init a p)]
  rotate_left
  · rfl
  · simp [CL.branch,CL.eq,CL.get,CL.lit,CL.skip,init,hk]
  rcases inspected a p hv hk f (by omega) with ⟨t,hit,good,update⟩ | ⟨i,run,missing,found⟩
  · unfold inspect at hit
    exact ⟨t,true,CL.seq_return hit,good,update⟩
  unfold inspect at run
  rw [CL.seq_continue run]
  let here := {init a p with v_i := i}
  by_cases limit : a.p_t.f_used ≥ a.p_t.f_cap / 2
  case neg =>
    have room : a.p_t.f_used < a.p_t.f_cap / 2 := by omega
    obtain ⟨stop,zero⟩ := found (by omega)
    obtain ⟨good,updated⟩ := written hv.1 hk hv.2.1 hv.2.2 stop (fun _ => room)
    rw [CL.seq_continue (t := here)]
    · refine ⟨_,true,place_run here f hv.1 stop zero,good,?_⟩
      rw [post,if_neg hk,if_neg (fun h => limit h.2),if_pos missing]
      refine ⟨rfl,updated,rfl,?_,rfl,rfl⟩
      simp [here,init,wrote,zero]
    · simp [here,init,CL.branch,CL.ge,CL.get,CL.udiv,CL.lit,CL.skip,limit]
  have need : NeedsGrowth a.p_t a.p_k := ⟨missing,limit⟩
  rw [take_branch]
  rotate_left
  · simp [init,CL.ge,CL.get,CL.udiv,CL.lit,limit]
  by_cases huge : a.p_t.f_cap > 1152921504606846975
  · refine ⟨here,false,?_,hv.1,?_⟩
    · simp [here,init,CL.seq,CL.branch,CL.ge,CL.gt,CL.get,CL.ret,CL.lit,CL.udiv,limit,huge]
    · rw [post,if_neg hk,if_pos need,if_pos (Or.inl huge)]
      exact ⟨rfl,rfl⟩
  obtain ⟨ka,va,_⟩ := hv.1.1
  have dbl : a.p_t.f_cap * 2 ≤ maxWord := by unfold maxWord; omega
  have plus : a.p_t.f_cap * 2 + 1 ≤ maxWord := by unfold maxWord; omega
  have large : a.p_t.f_cap < n := by unfold n nextSize; split <;> omega
  have bytes : n ≤ maxWord / 8 := by unfold n nextSize maxWord; split <;> omega
  have pos : 0 < n := by omega
  have room : a.p_t.f_used < n/2 := by
    have := hv.1.2.2.2.1
    unfold n nextSize
    split <;> omega
  let start : State := ⟨a,p,i,n,0,0,false,false⟩
  rw [pass (t := here)]
  rotate_left
  · simp [here,init,CL.branch,CL.gt,CL.get,CL.lit,CL.skip,huge]
  rw [pass (t := {here with v_n := 15})]
  rotate_left
  · rfl
  rw [pass (t := start)]
  rotate_left
  · by_cases z : a.p_t.f_cap = 0 <;>
      simp [here,start,init,CL.branch,CL.ne,CL.assign,CL.mul,CL.add,CL.get,CL.lit,CL.skip,n,nextSize,z,dbl,plus]
  cases first : p 0 with
  | false =>
    refine ⟨⟨a,p,i,n,0,0,false,false⟩,false,?_,hv.1,?_⟩
    · rw [pass (t := start)]
      · simp [start,CL.seq,CL.branch,CL.ret,CL.lit,ka.1.2.1]
      · simp [start,CL.get,first,Heap.alloc_denied ka.1.2.1 pos bytes]
    · rw [post,if_neg hk,if_pos need,if_pos (Or.inr first)]
      exact ⟨rfl,rfl⟩
  | true =>
    have allowed : ¬ (a.p_t.f_cap > 1152921504606846975 ∨ p 0 = false) := by simp [huge,first]
    let keys := {a.p_t.f_keys with issued := a.p_t.f_keys.issued+1, tmp := some (Buf.zero n)}
    let half : State := {start with a := {a with p_t := {a.p_t with f_keys := keys}}}
    rw [pass (t := half)]
    rotate_left
    · simp [half,start,keys,CL.get,first,Heap.alloc_permitted ka.1.2.1 pos bytes]
    rw [pass (t := half)]
    rotate_left
    · simp [half,start,keys,CL.branch,CL.skip]
    cases second : p 1 with
    | false =>
      let t := {a with p_t := rollback a.p_t}
      refine ⟨⟨t,p,i,n,0,0,true,false⟩,false,?_,hv.1,?_⟩
      · rw [pass (t := half)]
        · simp [half,start,keys,t,rollback,CL.seq,CL.branch,CL.ret,CL.lit,va.1.2.1,
            Heap.discard_pending ka.1.2.1]
        · simp [half,start,CL.get,second,Heap.alloc_denied va.1.2.1 pos bytes]
      · rw [post,if_neg hk,if_pos need,if_neg allowed,if_neg (by simp [second])]
        simp [t,rollback,Obj.issued,Obj.released,Nat.add_assoc]
    | true =>
      obtain ⟨h,x,y,migrate,sx,sy,ox,oy,ord,num,pairs⟩ := rehash a p i n f hv large bytes enough
      obtain ⟨z,installRun,ok,stop,zero⟩ :=
        commit a p i n h f x y hv hk missing (by omega) bytes room sx sy ox oy ord num pairs
      let m := replaced a.p_t n x y
      let s : State := ⟨{a with p_t := m},p,z,n,a.p_t.f_cap,h,true,true⟩
      obtain ⟨good,update⟩ := written ok hk hv.2.1 hv.2.2 stop (fun _ => room)
      rw [CL.seq_continue (t := s)]
      · refine ⟨_,true,place_run s f ok stop zero,good,?_⟩
        rw [post,if_neg hk,if_pos need,if_neg allowed,if_pos second]
        refine ⟨rfl,?_,rfl,?_,?_,rfl⟩
        · intro l v
          rw [update l v]
          exact or_congr Iff.rfl (and_congr Iff.rfl (pairs l v))
        · simp [s,m,wrote,replaced,install,zero]
        · simp [s,m,wrote,replaced,install,changed,Obj.issued]
          omega
      · let ready := staged a p i n 0 0 (Buf.zero n) (Buf.zero n)
        rw [CL.seq_continue (t := ready)]
        · rw [CL.seq_continue (t := ready)]
          · rw [CL.seq_continue (t := ready)]
            · exact (CL.seq_continue migrate).trans installRun
            · rfl
          · simp [ready,staged,CL.branch,CL.skip]
        · simp [ready,staged,half,keys,start,CL.get,second,Heap.alloc_permitted va.1.2.1 pos bytes]
end F_table_put
namespace F_table_destroy

theorem proved : Claim := by
  intro a p hv
  obtain ⟨ha,hb,_⟩ := hv.1.1
  obtain ⟨ks,vs,_⟩ := hv.1.2
  let drained := fun h : Heap => (⟨h.issued,h.issued,Buf.zero 0,none,false⟩ : Heap)
  let t : Args := ⟨⟨drained a.p_t.f_keys,drained a.p_t.f_values,0,0,a.p_t.cancelled⟩⟩
  refine ⟨0,init t p,true,?_,?_,?_,?_⟩
  · by_cases z : a.p_t.f_cap = 0 <;>
      simp [body, init, CL.seq, CL.ret, CL.lit, CL.assign, Heap.free, Heap.clear,
        ha.1.1, hb.1.1, ha.1.2.1, hb.1.2.1, ha.1.count, hb.1.count, ks, vs, z, t, drained]
  · exact ⟨⟨Heap.empty_ok _, Heap.empty_ok _, Nat.zero_le _, Nat.zero_le _⟩, initial⟩
  · simp [post, init, t, drained, Obj.issued, Obj.released, Maps, Entry]
  · exact ⟨rfl,rfl,rfl⟩

end F_table_destroy

namespace F_table_put

-- The failure after one successful allocation is atomic for the caller.
-- The history records that one short-lived block was allocated and freed.
theorem second_failure (a : Args) (p : Permit) (hv : valid a) (hk : a.p_k ≠ 0)
    (need : NeedsGrowth a.p_t a.p_k) (small : a.p_t.f_cap ≤ 1152921504606846975)
    (first : p 0 = true) (second : p 1 = false) :
    ∃ f t, body f (init a p) = some (t, some false) ∧ Good t.a.p_t ∧
      t.a = {a with p_t := rollback a.p_t} ∧
      t.a.p_t.f_keys = a.p_t.f_keys ∧ t.a.p_t.f_values = a.p_t.f_values ∧
      t.a.p_t.f_cap = a.p_t.f_cap ∧ t.a.p_t.f_used = a.p_t.f_used ∧
      t.a.p_t.issued = a.p_t.issued + 1 ∧ t.a.p_t.released = a.p_t.released + 1 := by
  obtain ⟨f,t,r,run,ok,result⟩ := proved a p hv
  simp only [post, if_neg hk, if_pos need, Nat.not_lt.mpr small, first, second,
    Bool.true_eq_false, Bool.false_eq_true, or_self, if_false] at result
  obtain ⟨rfl,eq,counts⟩ := result
  exact ⟨f,t,run,ok,eq,by rw [eq]; rfl,by rw [eq]; rfl,by rw [eq]; rfl,by rw [eq]; rfl,counts⟩
end F_table_put
