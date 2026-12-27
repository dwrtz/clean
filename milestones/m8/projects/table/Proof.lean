theorem needs_iff (o : Obj) (k i : Nat) (stop : Stop o k i) :
    NeedsGrowth o k ↔ i ≥ o.f_cap := by
  constructor
  · intro need
    apply Nat.le_of_not_gt
    intro small
    have lt : i < o.f_cap := by omega
    have pair := need i lt stop.1.1
    exact (stop.2 lt).elim pair.1 pair.2
  · intro bound j hj residue
    exact stop.1.2.2 j (by omega) residue

-- No two occupied positions can represent the same key.
theorem maps_unique {o : Obj} (h : Good o) {k x y : Nat}
    (hx : Maps o k x) (hy : Maps o k y) : x = y := by
  obtain ⟨nz, i, hi, ki, vi⟩ := hx
  obtain ⟨_, j, hj, kj, vj⟩ := hy
  have a := h.2.2.2.2 i hi (ki ▸ nz)
  have b := h.2.2.2.2 j hj (kj ▸ nz)
  have same : i % 64 = j % 64 := by rw [← a.1, ← b.1, ki, kj]
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · exact False.elim ((b.2 i lt same).2 (ki.trans kj.symm))
  · subst j
    exact vi.symm.trans vj
  · exact False.elim ((a.2 j gt same.symm).2 (kj.trans ki.symm))

theorem miss_at_stop {o : Obj} {k i : Nat} (ho : Good o) (stop : Stop o k i)
    (miss : i < o.f_cap → o.f_keys.buf.data i = 0) : ∀ v, ¬ Maps o k v := by
  rintro v ⟨nz, j, hj, key, _⟩
  have atJ := ho.2.2.2.2 j hj (by rwa [key])
  have residue : k % 64 = j % 64 := by rw [← key]; exact atJ.1
  rcases Nat.lt_trichotomy j i with lt|eq|gt
  · exact (stop.1.2.2 j lt residue.symm).2 key
  · subst j
    exact nz (key.symm.trans (miss hj))
  · exact (atJ.2 i gt (stop.1.1.trans residue)).1 (miss (by omega))

def advance (o : Obj) (k i : Nat) : Prop :=
  i < o.f_cap ∧ o.f_keys.buf.data i ≠ 0 ∧ o.f_keys.buf.data i ≠ k

instance (o : Obj) (k i : Nat) : Decidable (advance o k i) := by
  unfold advance
  infer_instance

theorem safe_stride {o : Obj} {k i : Nat} (ho : Good o) (h : advance o k i) :
    i + 64 ≤ maxWord := by
  have bound := ho.1.1.2.1
  have size := ho.2.1
  have hi := h.1
  unfold maxWord at *
  omega

-- A single argument for probe termination is used by insertion and retrieval.
theorem probe_total {S : Type} (o : Obj) (k : Nat)
    (state : Nat → S) (index : S → Nat) (idx : ∀ i, index (state i) = i)
    (guard : CL.Expr S Bool) (step rest : CL.Cmd S Bool) (q : S → Bool → Prop)
    (test : ∀ i, guard (state i) = some (decide (advance o k i)))
    (next : ∀ i, advance o k i → ∀ f, step f (state i) = some (state (i+64), none))
    (finish : ∀ i, Stop o k i → ∀ f, ∃ t r, rest f (state i) = some (t, some r) ∧ q t r) :
    CL.Total (CL.seq (CL.loop guard step) rest) (state (k % 64)) q := by
  apply CL.total_loop _ _ _ (fun s => ∃ i, s = state i ∧ Scanned o k i)
    (fun s => o.f_cap - index s)
  · rintro _ ⟨i,rfl,_⟩
    exact ⟨_,test i⟩
  · rintro _ ⟨i,rfl,hash,_,earlier⟩ active f _
    have take : advance o k i := by simpa [test] using active
    have bound := take.1
    refine ⟨state (i+64), next i take f, ⟨i+64,rfl,?_,?_,?_⟩,?_⟩
    · omega
    · omega
    · intro z hz same
      by_cases before : z < i
      · exact earlier z before same
      · have atI : z = i := by omega
        rw [atI]
        exact take.2
    · rw [idx,idx]
      omega
  · rintro _ ⟨i,rfl,hi⟩ done f
    have no : ¬ advance o k i := by simpa [test] using done
    apply finish i _ f
    refine ⟨hi, ?_⟩
    intro inside
    by_cases empty : o.f_keys.buf.data i = 0
    · exact Or.inl empty
    · exact Or.inr (Classical.byContradiction fun ne => no ⟨inside,empty,ne⟩)
  · refine ⟨k % 64, rfl, by omega, by omega, ?_⟩
    intro z hz same
    omega

namespace F_table_get
theorem finish (a : Args) (p : Permit) (i : Nat) (hv : valid a) (hk : a.p_k ≠ 0)
    (stop : Stop a.p_t a.p_k i) (fuel : Nat) :
    ∃ t r, rest1 fuel {init a p with v_i := i} = some (t,some r) ∧
      (Good t.a.p_t ∧ post a t.a p r) := by
  let here := {init a p with v_i := i}
  by_cases beyond : i ≥ a.p_t.f_cap
  · exact ⟨here,false, by
      simp [here, init, rest1, CL.seq, CL.branch, CL.get, CL.ge, CL.either, CL.lit, CL.ret, beyond],
      hv.1, rfl, miss_at_stop hv.1 stop (by intro inside; omega)⟩
  have inside : i < a.p_t.f_cap := by omega
  have ki := Nat.lt_of_lt_of_eq inside hv.1.2.1.symm
  have vi := Nat.lt_of_lt_of_eq inside hv.1.2.2.1.symm
  have readK := Heap.load_live hv.1.1.1.1.1 ki
  have readV := Heap.load_live hv.1.1.2.1.1.1 vi
  by_cases empty : a.p_t.f_keys.buf.data i = 0
  · exact ⟨here,false, by
      simp [here, init, rest1, CL.seq, CL.branch, CL.get, CL.ge, CL.eq, CL.either, CL.lit,
            CL.ret, beyond, readK, empty], hv.1, rfl, miss_at_stop hv.1 stop (fun _ => empty)⟩
  have avail : 0 < a.p_out.size := hv.2.2.2
  let v := a.p_t.f_values.buf.data i
  refine ⟨{here with a := {a with p_out := a.p_out.put 0 v}},true,?_, hv.1,?_⟩
  · simp [here, init, rest1, CL.seq, CL.branch, CL.get, CL.ge, CL.eq, CL.either, CL.lit,
          CL.ret, CL.store, CL.skip, beyond, readK, readV, empty, avail, v]
  · simp only [post, if_true, Buf.put_same]
    exact ⟨⟨hk,i,inside,(stop.2 inside).resolve_left empty,rfl⟩,trivial⟩
end F_table_get

-- Share the termination argument without assuming any particular suffix.
namespace F_table_get
theorem by_probe (finishOk : ∀ (a : Args) (p : Permit) (i : Nat), valid a → a.p_k ≠ 0 →
    Stop a.p_t a.p_k i → ∀ f, ∃ t r, rest1 f {init a p with v_i := i} = some (t,some r) ∧
      (Good t.a.p_t ∧ post a t.a p r)) : Claim := by
  intro a p hv
  by_cases zero : a.p_k = 0
  · refine ⟨0, init a p, false, ?_, hv.1, ?_⟩
    · simp [init, body, CL.seq, CL.branch, CL.get, CL.eq, CL.ret, CL.lit, zero]
    · simp [init, post, Maps, zero]
  unfold body
  apply CL.total_seq (t := init a p)
  · intro f
    simp [init, CL.branch, CL.get, CL.eq, CL.lit, zero, CL.skip]
  apply CL.total_seq (t := {init a p with v_i := a.p_k % 64})
  · intro f
    simp [CL.assign, CL.umod, CL.get, CL.lit, init]
  apply probe_total a.p_t a.p_k (fun i => {init a p with v_i := i}) State.v_i
    (fun _ => rfl) cond1 step1 rest1
  · intro i
    by_cases inside : i < a.p_t.f_cap
    · have read := Heap.load_live hv.1.1.1.1.1 (Nat.lt_of_lt_of_eq inside hv.1.2.1.symm)
      by_cases empty : a.p_t.f_keys.buf.data i = 0 <;>
        simp [init, cond1, advance, CL.both, CL.get, CL.ne, CL.lt, CL.lit, inside, read, empty]
    · simp [init, cond1, advance, CL.both, CL.get, CL.ne, CL.lt, CL.lit, inside]
  · intro i take f
    simp [step1, CL.assign, CL.get, CL.add, CL.lit, safe_stride hv.1 take]
  · exact fun i stop => finishOk a p i hv zero stop
end F_table_get
namespace F_table_put
theorem by_probe (finishOk : ∀ (a : Args) (p : Permit) (i : Nat), valid a → a.p_k ≠ 0 →
    Stop a.p_t a.p_k i → ∀ f, ∃ t r, rest1 f {init a p with v_i := i} = some (t,some r) ∧
      (Good t.a.p_t ∧ post a t.a p r)) : Claim := by
  intro a p hv
  by_cases zero : a.p_k = 0
  · refine ⟨0, init a p, false, ?_, hv.1, ?_⟩
    · simp [init, body, CL.seq, CL.branch, CL.get, CL.eq, CL.ret, CL.lit, zero]
    · simp [init, post, Maps, zero]
  unfold body
  apply CL.total_seq (t := init a p)
  · intro f
    simp [init, CL.branch, CL.get, CL.eq, CL.lit, zero, CL.skip]
  apply CL.total_seq (t := {init a p with v_i := a.p_k % 64})
  · intro f
    simp [CL.assign, CL.umod, CL.get, CL.lit, init]
  apply probe_total a.p_t a.p_k (fun i => {init a p with v_i := i}) State.v_i
    (fun _ => rfl) cond1 step1 rest1
  · intro i
    by_cases inside : i < a.p_t.f_cap
    · have read := Heap.load_live hv.1.1.1.1.1 (Nat.lt_of_lt_of_eq inside hv.1.2.1.symm)
      by_cases empty : a.p_t.f_keys.buf.data i = 0 <;>
        simp [init, cond1, advance, CL.both, CL.get, CL.ne, CL.lt, CL.lit, inside, read, empty]
    · simp [init, cond1, advance, CL.both, CL.get, CL.ne, CL.lt, CL.lit, inside]
  · intro i take f
    simp [step1, CL.assign, CL.get, CL.add, CL.lit, safe_stride hv.1 take]
  · exact fun i stop => finishOk a p i hv zero stop
end F_table_put
namespace F_table_get
theorem proved : Claim := by_probe finish
end F_table_get

-- A stopped probe has found either the key itself or the first empty slot.
-- No other slot can hold the key: an earlier one was scanned, and a later
-- one would require the stopping slot to be both filled and different.
private theorem map8_other (o : Obj) (k i j : Nat) (ho : Good o)
    (hk : k ≠ 0) (stop : Stop o k i) (inside : i < o.f_cap)
    (hj : j < o.f_cap) (ne : j ≠ i) : o.f_keys.buf.data j ≠ k := by
  intro found
  obtain ⟨lane, before⟩ := ho.2.2.2.2 j hj (by rw [found]; exact hk)
  rw [found] at lane before
  by_cases early : j < i
  · exact (stop.1.2.2 j early lane.symm).2 found
  · obtain ⟨occupied, different⟩ := before i (by omega) (stop.1.1.trans lane)
    exact different ((stop.2 inside).resolve_left occupied)

private theorem map8_arranged (o : Obj) (k i : Nat) (ho : Good o)
    (hk : k ≠ 0) (stop : Stop o k i) (inside : i < o.f_cap) :
    Arranged (o.f_keys.buf.put i k) o.f_cap := by
  intro j hj occupied
  by_cases here : j = i
  · subst j
    rw [Buf.put_same]
    refine ⟨stop.1.1.symm, ?_⟩
    intro z hz lane
    rw [Buf.put_other _ _ _ _ (Nat.ne_of_lt hz)]
    exact stop.1.2.2 z hz (lane.trans stop.1.1)
  · rw [Buf.put_other _ _ _ _ here] at occupied ⊢
    obtain ⟨bucket, old⟩ := ho.2.2.2.2 j hj occupied
    refine ⟨bucket, ?_⟩
    intro z hz lane
    by_cases touched : z = i
    · subst z
      rw [Buf.put_same]
      exact ⟨hk, Ne.symm (map8_other o k i j ho hk stop inside hj here)⟩
    · rw [Buf.put_other _ _ _ _ touched]
      exact old z hz lane

theorem write_correct (o : Obj) (k v i : Nat) (ho : Good o) (hk : k ≠ 0)
    (kw : k ≤ maxWord) (vw : v ≤ maxWord) (stop : Stop o k i) (inside : i < o.f_cap) :
    Good (writeAt o i k v) ∧ Updated o (writeAt o i k v) k v := by
  obtain ⟨keys, vals, cap⟩ := ho.1
  obtain ⟨ks, vs, multiple, _⟩ := ho.2
  constructor
  · exact ⟨⟨⟨keys.1, Buf.ok_put keys.2 i kw⟩, ⟨vals.1, Buf.ok_put vals.2 i vw⟩, cap⟩,
      ks, vs, multiple, map8_arranged o k i ho hk stop inside⟩
  · intro x y
    simp only [Maps, writeAt, Project.change]
    constructor
    · rintro ⟨nonzero, j, hj, key, value⟩
      by_cases here : j = i
      · subst j
        rw [Buf.put_same] at key value
        exact Or.inl ⟨key.symm, value.symm⟩
      · rw [Buf.put_other _ _ _ _ here] at key value
        have different := map8_other o k i j ho hk stop inside hj here
        exact Or.inr ⟨fun h => different (key.trans h), nonzero, j, hj, key, value⟩
    · rintro (⟨rfl, rfl⟩ | ⟨other, nonzero, j, hj, key, value⟩)
      · exact ⟨hk, i, inside, Buf.put_same _ _ _, Buf.put_same _ _ _⟩
      · have untouched : j ≠ i := by
          intro same
          subst j
          rcases stop.2 inside with empty | found
          · exact nonzero (key.symm.trans empty)
          · exact other (key.symm.trans found)
        refine ⟨nonzero, j, hj, ?_, ?_⟩
        · rw [Buf.put_other _ _ _ _ untouched, key]
        · rw [Buf.put_other _ _ _ _ untouched, value]

-- Migration copies all old slots to the same indices. The newly added
-- buckets contain zero sentinels, so they introduce no bindings.
private theorem map8_room (o : Obj) (ho : Good o) :
    o.f_cap + 64 ≤ nextSize o.f_cap := by
  have multiple := ho.2.2.2.1
  unfold nextSize
  split <;> omega

private theorem map8_good (o : Obj) (ho : Good o)
    (small : o.f_cap ≤ 1152921504606846975) : Good (grown o) := by
  obtain ⟨keys, vals, _⟩ := ho.1
  obtain ⟨ks, vs, multiple, old⟩ := ho.2
  have room := map8_room o ho
  have bytes : nextSize o.f_cap ≤ maxWord / 8 := by
    unfold nextSize maxWord
    split <;> omega
  have pos : 0 < nextSize o.f_cap := by omega
  have kc := Buf.copyPrefix_ok (Buf.zero_ok bytes) keys.2 (Nat.le_of_eq ks.symm)
  have vc := Buf.copyPrefix_ok (Buf.zero_ok bytes) vals.2 (Nat.le_of_eq vs.symm)
  refine ⟨⟨Heap.installed_ok _ kc pos, Heap.installed_ok _ vc pos, ?_⟩, rfl, rfl, ?_, ?_⟩
  · change nextSize o.f_cap ≤ maxWord
    omega
  · change nextSize o.f_cap % 64 = 0
    unfold nextSize
    split <;> omega
  · intro j bound occupied
    by_cases prior : j < o.f_cap
    · simp only [grown, migrate, Buf.copyPrefix_data, if_pos prior] at occupied ⊢
      obtain ⟨lane, before⟩ := old j prior occupied
      refine ⟨lane, ?_⟩
      intro z hz hzlane
      have inside : z < o.f_cap := by omega
      simpa only [if_pos inside] using before z hz hzlane
    · simp [grown, migrate, prior] at occupied

private theorem map8_maps (o : Obj) (ho : Good o) (x y : Nat) :
    Maps (grown o) x y ↔ Maps o x y := by
  have room := map8_room o ho
  simp only [Maps, grown, migrate, Buf.copyPrefix_data, Buf.zero_data]
  constructor
  · rintro ⟨nonzero, j, _, key, value⟩
    by_cases old : j < o.f_cap
    · rw [if_pos old] at key value
      exact ⟨nonzero, j, old, key, value⟩
    · rw [if_neg old] at key
      exact False.elim (nonzero key.symm)
  · rintro ⟨nonzero, j, hj, key, value⟩
    exact ⟨nonzero, j, by omega, by rw [if_pos hj, key], by rw [if_pos hj, value]⟩

private theorem map8_stop (o : Obj) (k i : Nat) (ho : Good o)
    (stop : Stop o k i) (outside : i ≥ o.f_cap) : Stop (grown o) k i := by
  obtain ⟨⟨lane, bound, earlier⟩, _⟩ := stop
  have room := map8_room o ho
  refine ⟨⟨lane, ?_, ?_⟩, ?_⟩
  · change i < nextSize o.f_cap + 64
    omega
  · intro z hz hzlane
    -- A previous same-bucket slot is at least 64 words before i.
    have prior : z < o.f_cap := by omega
    simpa only [grown, migrate, Buf.copyPrefix_data, if_pos prior] using earlier z hz hzlane
  · intro _
    left
    simp [grown, migrate, Nat.not_lt.mpr outside]

theorem grow_correct (o : Obj) (k v i : Nat) (ho : Good o) (hk : k ≠ 0)
    (kw : k ≤ maxWord) (vw : v ≤ maxWord) (stop : Stop o k i)
    (outside : i ≥ o.f_cap) (small : o.f_cap ≤ 1152921504606846975) :
    i < nextSize o.f_cap ∧ Good (writeAt (grown o) i k v) ∧
      Updated o (writeAt (grown o) i k v) k v := by
  have slot : i < nextSize o.f_cap := Nat.lt_of_lt_of_le stop.1.2.1 (map8_room o ho)
  obtain ⟨valid, updated⟩ := write_correct (grown o) k v i (map8_good o ho small)
    hk kw vw (map8_stop o k i ho stop outside) slot
  refine ⟨slot, valid, ?_⟩
  intro x y
  rw [updated x y, map8_maps o ho x y]

namespace F_table_put

theorem finish (a : Args) (p : Permit) (i : Nat) (hv : valid a) (hk : a.p_k ≠ 0)
    (stop : Stop a.p_t a.p_k i) (fuel : Nat) :
    ∃ t r, rest1 fuel {init a p with v_i := i} = some (t,some r) ∧
      (Good t.a.p_t ∧ post a t.a p r) := by
  obtain ⟨ha,hb,_⟩ := hv.1.1
  obtain ⟨ks,vs,_⟩ := hv.1.2
  have need := needs_iff _ _ _ stop
  by_cases outside : i ≥ a.p_t.f_cap
  case neg =>
    have inside : i < a.p_t.f_cap := by omega
    obtain ⟨good, updated⟩ := write_correct _ _ _ _ hv.1 hk hv.2.1 hv.2.2 stop inside
    let t := {a with p_t := writeAt a.p_t i a.p_k a.p_v}
    refine ⟨⟨t,p,i,0,false,false⟩,true,?_,good,?_⟩
    · simp [rest1, init, CL.seq, CL.branch, CL.ge, CL.get, CL.skip, CL.ret, CL.lit,
        outside, Heap.store, ha.1.1, hb.1.1, ks, vs, inside, t, writeAt, change]
    · rw [post, if_neg hk, if_neg (fun h => outside (need.mp h))]
      exact ⟨rfl,updated,rfl,rfl,rfl⟩
  have grow := need.mpr outside
  by_cases huge : a.p_t.f_cap > 1152921504606846975
  · refine ⟨{init a p with v_i := i},false,?_,hv.1,?_⟩
    · simp [rest1, init, CL.seq, CL.branch, CL.ge, CL.gt, CL.get, CL.ret, CL.lit,
        outside, huge]
    · rw [post, if_neg hk, if_pos grow, if_pos (Or.inl huge)]
      exact ⟨rfl,rfl⟩
  have dbl : a.p_t.f_cap * 2 ≤ maxWord := by unfold maxWord; omega
  have larger : a.p_t.f_cap < nextSize a.p_t.f_cap := by
    unfold nextSize
    split <;> omega
  have bytes : nextSize a.p_t.f_cap ≤ maxWord / 8 := by
    unfold nextSize maxWord
    split <;> omega
  have positive : 0 < nextSize a.p_t.f_cap := by omega
  cases first : p 0 with
  | false =>
    refine ⟨⟨a,p,i,nextSize a.p_t.f_cap,false,false⟩,false,?_,hv.1,?_⟩
    · by_cases z : a.p_t.f_cap = 0
      · simp [rest1, init, CL.seq, CL.branch, CL.ge, CL.gt, CL.ne, CL.get, CL.ret, CL.lit,
          CL.assign, CL.skip, Heap.alloc, first, nextSize, z, ha.1.2.1, maxWord]
        rw [← z]
      · simp [nextSize,z] at bytes positive
        simp [rest1, init, CL.seq, CL.branch, CL.ge, CL.gt, CL.ne, CL.get, CL.ret, CL.lit,
          CL.assign, CL.skip, CL.mul, Heap.alloc, first, nextSize, outside, huge, z,
          ha.1.2.1, dbl, bytes, positive]
    · rw [post, if_neg hk, if_pos grow, if_pos (Or.inr first)]
      exact ⟨rfl,rfl⟩
  | true =>
    have both : ¬ (a.p_t.f_cap > 1152921504606846975 ∨ p 0 = false) := by simp [huge, first]
    cases second : p 1 with
    | false =>
      let t := {a with p_t := rollback a.p_t}
      refine ⟨⟨t,p,i,nextSize a.p_t.f_cap,true,false⟩,false,?_,hv.1,?_⟩
      · by_cases z : a.p_t.f_cap = 0
        · simp [rest1, init, CL.seq, CL.branch, CL.ge, CL.gt, CL.ne, CL.get, CL.ret, CL.lit,
            CL.assign, CL.skip, Heap.alloc, first, second, nextSize, z, ha.1.2.1, hb.1.2.1,
            Heap.discard_pending ha.1.2.1, t, rollback, maxWord]
        · simp [nextSize,z] at bytes positive
          simp [rest1, init, CL.seq, CL.branch, CL.ge, CL.gt, CL.ne, CL.get, CL.ret, CL.lit,
            CL.assign, CL.skip, CL.mul, Heap.alloc, first, second, nextSize, outside, huge, z,
            ha.1.2.1, hb.1.2.1, Heap.discard_pending ha.1.2.1, t, rollback, dbl, bytes, positive]
      · rw [post, if_neg hk, if_pos grow, if_neg both, if_neg (by simp [second])]
        simp [t, rollback, Obj.issued, Obj.released, Nat.add_assoc]
    | true =>
      obtain ⟨slot, good, updated⟩ := grow_correct _ _ _ _ hv.1 hk hv.2.1 hv.2.2 stop
        outside (by omega)
      let t := {a with p_t := writeAt (grown a.p_t) i a.p_k a.p_v}
      refine ⟨⟨t,p,i,nextSize a.p_t.f_cap,true,true⟩,true,?_,good,?_⟩
      · by_cases z : a.p_t.f_cap = 0
        · simp [nextSize, z] at slot
          simp [rest1, init, CL.seq, CL.branch, CL.ge, CL.gt, CL.ne, CL.get, CL.ret, CL.lit,
            CL.assign, CL.skip, Heap.alloc, Heap.copy, Heap.free, Heap.install, Heap.store,
            first, second, ha.1.1, hb.1.1, ha.1.2.1, hb.1.2.1, ks, vs, t, writeAt, change,
            grown, migrate, nextSize, ha.1.count, hb.1.count, z, slot, maxWord]
        · have room := Nat.le_of_lt larger
          simp [nextSize,z] at bytes positive slot room
          simp [rest1, init, CL.seq, CL.branch, CL.ge, CL.gt, CL.ne, CL.get, CL.ret, CL.lit,
            CL.assign, CL.skip, CL.mul, Heap.alloc, Heap.copy, Heap.free, Heap.install, Heap.store,
            first, second, ha.1.1, hb.1.1, ha.1.2.1, hb.1.2.1, ks, vs, t, writeAt, change,
            grown, migrate, nextSize, ha.1.count, hb.1.count, z, slot, room, dbl, outside,
            huge, bytes, positive]
      · rw [post, if_neg hk, if_pos grow, if_neg both, if_pos second]
        refine ⟨rfl, updated, rfl, ?_, rfl⟩
        simp [t, writeAt, grown, change, migrate, Obj.issued]
        omega

end F_table_put

namespace F_table_destroy

theorem proved : Claim := by
  intro a p hv
  obtain ⟨ha,hb,_⟩ := hv.1.1
  obtain ⟨ks,vs,_⟩ := hv.1.2
  let drained := fun h : Heap => (⟨h.issued,h.issued,Buf.zero 0,none,false⟩ : Heap)
  let t : Args := ⟨⟨drained a.p_t.f_keys,drained a.p_t.f_values,0,a.p_t.cancelled⟩⟩
  refine ⟨0,init t p,true,?_,?_,?_,?_⟩
  · by_cases z : a.p_t.f_cap = 0 <;>
      simp [body, init, CL.seq, CL.ret, CL.lit, CL.assign, Heap.free, Heap.clear,
        ha.1.1, hb.1.1, ha.1.2.1, hb.1.2.1, ha.1.count, hb.1.count, ks, vs, z, t, drained]
  · exact ⟨⟨Heap.empty_ok _, Heap.empty_ok _, Nat.zero_le _⟩, initial⟩
  · simp [post, init, t, drained, Obj.issued, Obj.released, Maps]
  · exact ⟨rfl,rfl,rfl⟩

end F_table_destroy

namespace F_table_put
theorem proved : Claim := by_probe finish

-- The failure after one successful allocation is atomic for the caller.
-- The history records that one short-lived block was allocated and freed.
theorem second_failure (a : Args) (p : Permit) (hv : valid a) (hk : a.p_k ≠ 0)
    (need : NeedsGrowth a.p_t a.p_k) (small : a.p_t.f_cap ≤ 1152921504606846975)
    (first : p 0 = true) (second : p 1 = false) :
    ∃ f t, body f (init a p) = some (t, some false) ∧ Good t.a.p_t ∧
      t.a = {a with p_t := rollback a.p_t} ∧
      t.a.p_t.f_keys = a.p_t.f_keys ∧ t.a.p_t.f_values = a.p_t.f_values ∧
      t.a.p_t.f_cap = a.p_t.f_cap ∧
      t.a.p_t.issued = a.p_t.issued + 1 ∧ t.a.p_t.released = a.p_t.released + 1 := by
  obtain ⟨f,t,r,run,ok,result⟩ := proved a p hv
  simp only [post, if_neg hk, if_pos need, Nat.not_lt.mpr small, first, second,
    Bool.true_eq_false, Bool.false_eq_true, or_self, if_false] at result
  obtain ⟨rfl,eq,counts⟩ := result
  exact ⟨f,t,run,ok,eq,by rw [eq]; rfl,by rw [eq]; rfl,by rw [eq]; rfl,counts⟩
end F_table_put
