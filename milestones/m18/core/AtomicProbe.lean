namespace LF
open CM Project CL

-- A reader samples one generation. A key load at distance d observes
-- frame d. The value load on a hit gets a separate, possibly later frame.
-- Values may change arbitrarily between these loads. Once an occupied key
-- is visible it must stay at the same index in all subsequent frames.
structure Frames (f : Nat → Obj) (cap : Nat) : Prop where
  good : ∀ t, Good (f t)
  size : ∀ t, (f t).f_cap = cap
  stable : ∀ t u, t ≤ u → ∀ i, i < cap → (f t).f_keys.buf.data i ≠ 0 →
    (f u).f_keys.buf.data i = (f t).f_keys.buf.data i

def probeLoop (f : Nat → Obj) (cap k fallback : Nat) : Nat → Nat → Nat → Option (Nat × Reply)
  | 0, _, _ => none
  | fuel+1, d, i =>
    let key := (f d).f_keys.buf.data i
    if key = 0 then some (d,.get false fallback)
    else if key = k then some (d+1,.get true ((f (d+1)).f_values.buf.data i))
    else probeLoop f cap k fallback fuel (d+1) (if i+1 = cap then 0 else i+1)

def probe (f : Nat → Obj) (cap k fallback : Nat) : Option (Nat × Reply) :=
  if k = 0 ∨ cap = 0 then some (0,.get false fallback)
  else probeLoop f cap k fallback cap 0 (k % cap)

variable {f : Nat → Obj} {cap k fallback d : Nat}

-- In the changing table, each collision is observed at a different time.
def Skipped (f : Nat → Obj) (cap k d : Nat) : Prop :=
  ∀ e < d, (f e).f_keys.buf.data (slot cap k e) ≠ 0 ∧
    (f e).f_keys.buf.data (slot cap k e) ≠ k

-- Every earlier collision must be present in the same place at distance d.
theorem carry (h : Frames f cap) (bound : d ≤ cap) (passed : Skipped f cap k d) :
    ∀ e < d, (f d).f_keys.buf.data (slot cap k e) ≠ 0 ∧
      (f d).f_keys.buf.data (slot cap k e) ≠ k := by
  intro e he
  have facts := passed e he
  rw [h.stable e d (by omega) _ (slot_lt (by omega)) facts.1]
  exact facts

-- At distance cap, all cap slots would still be occupied by collisions.
-- This contradicts the spare capacity invariant in the last frame.
theorem probe_room (h : Frames f cap) (nz : cap ≠ 0) (bound : d ≤ cap)
    (passed : Skipped f cap k d) : d < cap := by
  apply Classical.byContradiction
  intro stuck
  have same : d = cap := by omega
  subst d
  have size := (h.good cap).2.1.trans (h.size cap)
  have nonempty : (f cap).f_cap ≠ 0 := by rwa [h.size]
  obtain ⟨i,⟨e,he,eq,_⟩,hit⟩ := exists_stop k (space (h.good cap) nonempty)
  rw [size] at he eq
  rw [eq] at hit
  have facts := carry h (Nat.le_refl _) passed e he
  exact hit.elim facts.1 facts.2

-- This covers key loads, the later value load and the increment before
-- wraparound. The terminal probe never has to advance past the last slot.
theorem probe_bounds (h : Frames f cap) (k : Nat) (within : d < cap) :
    slot cap k d < (f d).f_keys.buf.size ∧
    slot cap k d < (f (d+1)).f_values.buf.size ∧
    slot cap k d + 1 ≤ maxWord := by
  have keyLen := (h.good d).2.1.trans (h.size d)
  have valLen := (h.good (d+1)).2.2.1.trans (h.size (d+1))
  have index := slot_lt (k:=k) within
  have wide := (h.good d).1.2.2.1
  rw [h.size] at wide
  omega

-- Observed records the whole history of probes and the precise terminal
-- sample. A miss performs no value load. A hit performs exactly one.
inductive Observed (f : Nat → Obj) (cap k fallback : Nat) : Nat → Reply → Prop
  | early (skip : k = 0 ∨ cap = 0) : Observed f cap k fallback 0 (.get false fallback)
  | miss {d} (nz : k ≠ 0) (bound : d < cap) (prior : Skipped f cap k d)
      (vacant : (f d).f_keys.buf.data (slot cap k d) = 0) :
      Observed f cap k fallback d (.get false fallback)
  | hit {d} (nz : k ≠ 0) (bound : d < cap) (prior : Skipped f cap k d)
      (key : (f d).f_keys.buf.data (slot cap k d) = k) :
      Observed f cap k fallback (d+1) (.get true ((f (d+1)).f_values.buf.data (slot cap k d)))

theorem probe_loop (h : Frames f cap) (nz : cap ≠ 0) (hk : k ≠ 0) (fallback fuel : Nat)
    (remaining : d + fuel = cap) (prior : Skipped f cap k d) :
    ∃ t r, probeLoop f cap k fallback fuel d (slot cap k d) = some (t,r) ∧
      Observed f cap k fallback t r := by
  induction fuel generalizing d with
  | zero =>
    have := probe_room h nz (by omega) prior
    omega
  | succ fuel ih =>
    have bound : d < cap := by omega
    rw [probeLoop]
    by_cases empty : (f d).f_keys.buf.data (slot cap k d) = 0
    · exact ⟨_,_,if_pos empty,.miss hk bound prior empty⟩
    simp only [if_neg empty]
    by_cases key : (f d).f_keys.buf.data (slot cap k d) = k
    · exact ⟨_,_,if_pos key,.hit hk bound prior key⟩
    rw [if_neg key]
    have more : Skipped f cap k (d+1) := by
      intro e he
      by_cases eq : e = d
      · subst e
        exact ⟨empty,key⟩
      exact prior e (by omega)
    have room := probe_room h nz (by omega) more
    have step := ih (d:=d+1) (by omega) more
    rw [slot_next room] at step
    exact step

theorem probe_observed (h : Frames f cap) (k fallback : Nat) :
    ∃ t r, probe f cap k fallback = some (t,r) ∧ Observed f cap k fallback t r := by
  by_cases skip : k = 0 ∨ cap = 0
  · exact ⟨_,_,if_pos skip,.early skip⟩
  have nz : cap ≠ 0 := fun eq => skip (.inr eq)
  have hk : k ≠ 0 := fun eq => skip (.inl eq)
  have start : slot cap k 0 = k % cap := by
    simp [slot, Nat.mod_lt k (by omega : 0 < cap)]
  rw [probe,if_neg skip,← start]
  exact probe_loop h nz hk fallback cap (by omega) (by simp [Skipped])

theorem observed_spec {t : Nat} {r : Reply} (h : Frames f cap)
    (obs : Observed f cap k fallback t r) :
    t ≤ cap ∧ Spec (view (f t)) (.get k fallback) r (view (f t)) := by
  cases obs with
  | early skip =>
    refine ⟨Nat.zero_le _,.miss ((view_missing (h.good 0) k).mpr ?_)⟩
    rintro _ ⟨nz,i,bound,_⟩
    rw [h.size] at bound
    omega
  | miss nz bound prior vacant =>
    refine ⟨Nat.le_of_lt bound,.miss ((view_missing (h.good t) k).mpr ?_)⟩
    apply absent (h.good t) nz _ vacant
    refine ⟨?_,Or.inl vacant⟩
    have size := (h.good t).2.1.trans (h.size t)
    unfold Scanned
    rw [size]
    exact ⟨t,bound,rfl,carry h (Nat.le_of_lt bound) prior⟩
  | @hit d nz bound prior key =>
    refine ⟨bound,.hit ((view_maps (h.good (d+1)) k _).mpr ?_)⟩
    have index := slot_lt (k:=k) bound
    have preserved := h.stable d (d+1) (by omega) _ index (by rw [key]; exact nz)
    exact ⟨nz,slot cap k d,by rwa [h.size],preserved.trans key,rfl⟩

theorem probe_total (h : Frames f cap) (k fallback : Nat) :
    ∃ t r, probe f cap k fallback = some (t,r) ∧ t ≤ cap ∧
    Spec (view (f t)) (.get k fallback) r (view (f t)) := by
  obtain ⟨t,r,run,obs⟩ := probe_observed h k fallback
  exact ⟨t,r,run,observed_spec h obs⟩

theorem probe_sound {t : Nat} {r : Reply}
    (h : Frames f cap) (run : probe f cap k fallback = some (t,r)) :
    t ≤ cap ∧ Spec (view (f t)) (.get k fallback) r (view (f t)) := by
  obtain ⟨_,_,result,sound⟩ := probe_total h k fallback
  rw [run] at result
  cases result
  exact sound

end LF
