namespace Project
-- Count the occupied positions of a contiguous interval exactly.
private theorem occupied_interval (b : Buf) (start len : Nat)
    (full : ∀ e, e < len → b.data (start + e) ≠ 0) :
    count b (start + len) = count b start + len := by
  induction len with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ, count, if_neg (full n (by omega)), ih (fun e he => full e (by omega)), Nat.add_assoc]

-- A scan is one interval or a suffix followed by a disjoint prefix.
-- Every position before the last probe holds a different, occupied slot.
theorem scanned_le_count {b : Buf} {k d : Nat} (hd : d < b.size)
    (before : ∀ e, e < d → b.data (slot b.size k e) ≠ 0 ∧ b.data (slot b.size k e) ≠ k) :
    d ≤ count b b.size := by
  let r := k % b.size
  have hr : r < b.size := Nat.mod_lt _ (by omega)
  have suffix (m : Nat) (le : m ≤ d) (fits : r + m ≤ b.size) :
      count b (r + m) = count b r + m := by
    apply occupied_interval
    intro e he
    have eq : slot b.size k e = r + e := if_pos (by change r + e < b.size; omega)
    rw [← eq]
    exact (before e (by omega)).1
  by_cases fits : r + d ≤ b.size
  · have first := suffix d (Nat.le_refl d) fits
    have bound := count_mono b fits
    omega
  · let tail := b.size - r
    have last : r + tail = b.size := by omega
    have first := suffix tail (by omega) (by omega)
    rw [last] at first
    have initial : count b (0 + (d - tail)) = count b 0 + (d - tail) := by
      apply occupied_interval
      intro e he
      have eq : slot b.size k (tail + e) = 0 + e := by
        unfold slot
        change (if r + (tail + e) < b.size then r + (tail + e) else r + (tail + e) - b.size) = _
        split <;> omega
      rw [← eq]
      exact (before (tail + e) (by omega)).1
    have bound := count_mono b (by omega : 0 + (d - tail) ≤ r)
    omega

namespace F_table_get

-- One unit of fuel is used per loop guard. No other part of get consumes fuel.
private theorem exact_loop {a : Args} (hv : valid a) (p : Permit)
    {d i : Nat} (hd : d < a.p_t.f_keys.buf.size) (eq : i = slot a.p_t.f_keys.buf.size a.p_k d)
    (before : ∀ e, e < d → a.p_t.f_keys.buf.data (slot a.p_t.f_keys.buf.size a.p_k e) ≠ 0 ∧
      a.p_t.f_keys.buf.data (slot a.p_t.f_keys.buf.size a.p_k e) ≠ a.p_k)
    (last : a.p_t.f_keys.buf.data i = 0 ∨ a.p_t.f_keys.buf.data i = a.p_k)
    (fuel : Nat) :
    CL.loop cond1 step1 fuel {init a p with v_i := a.p_k % a.p_t.f_cap} =
      if d < fuel then some ({init a p with v_i := i},none) else none := by
  let b := a.p_t.f_keys.buf
  let st := fun j => {init a p with v_i := j}
  have sz : b.size = a.p_t.f_cap := hv.1.2.1
  have guard (j : Nat) (hj : j < b.size) :
      cond1 (st j) = some (decide (b.data j ≠ 0 ∧ b.data j ≠ a.p_k)) := by
    have read := Heap.load_live hv.1.1.1.1.1 hj
    by_cases z : a.p_t.f_keys.buf.data j = 0 <;>
      simp [st,b,cond1,init,CL.both,CL.ne,CL.get,CL.lit,read,z]
  have move (j : Nat) (hj : j < b.size) (f : Nat) :
      step1 f (st j) = some (st (if j+1=b.size then 0 else j+1),none) := by
    have room : j+1 ≤ maxWord := Nat.le_trans hj (sz.symm ▸ hv.1.1.2.2.1)
    rw [sz]
    by_cases wrap : j+1 = a.p_t.f_cap <;>
      simp [st,step1,CL.seq,CL.assign,CL.add,CL.branch,CL.eq,CL.get,CL.lit,CL.skip,init,
        room,wrap,hv.1.1.2.2.1]
  have run (f e : Nat) (le : e ≤ d) :
      CL.loop cond1 step1 f (st (slot b.size a.p_k e)) =
        if d-e < f then some (st i,none) else none := by
    change d < b.size at hd
    induction f generalizing e with
    | zero => simp [CL.loop]
    | succ f ih =>
      have valid : slot b.size a.p_k e < b.size := slot_lt (by omega)
      rw [CL.loop,guard _ valid]
      by_cases done : e = d
      · subst e
        change i = slot b.size a.p_k d at eq
        rw [← eq]
        rcases last with h|h <;> simp [b,h]
      · have take := before e (by omega)
        have next := ih (e+1) (by omega)
        rw [slot_next (by omega : e+1 < b.size)] at next
        have shift : d-e < f+1 ↔ d-(e+1) < f := by omega
        simp only [shift]
        simpa [b,take.1,take.2,move _ valid] using next
  have home : slot b.size a.p_k 0 = a.p_k % a.p_t.f_cap := by
    have pos : 0 < b.size := Nat.zero_lt_of_lt hd
    simp [slot, Nat.mod_lt a.p_k pos, ← sz]
  simpa only [home,Nat.sub_zero] using run fuel 0 (Nat.zero_le _)

-- The minimum successful fuel equals the exact number of probes, also on misses.
theorem lookup_bound (a : Args) (p : Permit) (hv : valid a) :
    ∃ g t r, g ≤ a.p_t.f_used + 1 ∧ Good t.a.p_t ∧ post a t.a p r ∧
      ∀ f, body f (init a p) = if g ≤ f then some (t,some r) else none := by
  obtain ⟨fuel,t,r,run,good,result⟩ := proved a p hv
  by_cases early : a.p_k = 0 ∨ a.p_t.f_cap = 0
  · refine ⟨0,t,r,Nat.zero_le _,good,result,?_⟩
    intro f
    rw [if_pos (Nat.zero_le _),← run]
    rcases early with h|h <;>
      simp [body,CL.seq,CL.branch,CL.either,CL.eq,CL.get,CL.ret,CL.lit,init,h]
  obtain ⟨hk,nz⟩ := not_or.mp early
  obtain ⟨i,⟨d,hd,eq,before⟩,last⟩ := exists_stop a.p_k (space hv.1 nz)
  have cost := scanned_le_count hd before
  rw [hv.1.2.1,hv.1.2.2.2.2.1] at cost
  let final := {init a p with v_i := i}
  have trace (f : Nat) : body f (init a p) =
      if d < f then rest1 0 final else none := by
    unfold body
    rw [CL.seq_continue (t := init a p),CL.seq_continue (t := {init a p with v_i := a.p_k % a.p_t.f_cap})]
    · have step := exact_loop hv p hd eq before last f
      by_cases go : d < f
      · rw [if_pos go] at step ⊢
        exact CL.seq_continue step
      · rw [if_neg go] at step ⊢
        exact CL.seq_fail step
    · simp [CL.assign,CL.umod,CL.get,init,nz]
    · simp [CL.branch,CL.either,CL.eq,CL.get,CL.lit,CL.skip,init,nz,hk]
  rw [trace] at run
  split at run
  · refine ⟨d+1,t,r,by omega,good,result,?_⟩
    intro f
    rw [trace,run]
    rfl
  · contradiction
end F_table_get
end Project
#print axioms Project.F_table_get.lookup_bound
