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

namespace LF
open CM Project CL

-- Extracted from select_shard, cm_get and read_slot. The caller supplies
-- the frames of the generation captured by the one SC root load. A null
-- root is represented by capacity zero. A hit samples a later value frame.
def extractedRoute (n k : Nat) : Nat := k &&& (n-1)

theorem extracted_route (n k : Nat) (valid : WidthOK n) :
    extractedRoute n k = k % n := Batch.mask_eq_mod valid k

-- A distinct exhaustion marker lets us prove the defensive return unreachable.
def extractedLoop (f : Nat → Obj) (cap k fallback : Nat) :
    Nat → Nat → Nat → Option (Nat × Reply)
  | 0, _, _ => none
  | left+1, d, i =>
    let seen := (f d).f_keys.buf.data i
    if seen = 0 then some (d,.get false fallback)
    else if seen = k then some (d+1,.get true ((f (d+1)).f_values.buf.data i))
    else extractedLoop f cap k fallback left (d+1) (if i+1 = cap then 0 else i+1)

def extracted (f : Nat → Obj) (cap k fallback : Nat) : Option (Nat × Reply) :=
  if k = 0 then some (0,.get false fallback)
  else if cap = 0 ∨ k = 0 then some (0,.get false fallback)
  else extractedLoop f cap k fallback cap 0 (k % cap)

def extractedReply (f : Nat → Obj) (cap k fallback : Nat) : Reply :=
  match extracted f cap k fallback with
  | some (_,r) => r
  | none => .get false fallback

private theorem extracted_loop_eq (f : Nat → Obj) (cap k fallback left d i : Nat) :
    extractedLoop f cap k fallback left d i = probeLoop f cap k fallback left d i := by
  induction left generalizing d i with
  | zero => rfl
  | succ _ ih => simp only [extractedLoop,probeLoop,ih]

theorem extracted_eq (f : Nat → Obj) (cap k fallback : Nat) :
    extracted f cap k fallback = probe f cap k fallback := by
  by_cases zero : k = 0 <;> simp [extracted,probe,zero,extracted_loop_eq]

theorem extracted_total {f : Nat → Obj} {cap : Nat} (h : Frames f cap) (k fallback : Nat) :
    ∃ t r, extracted f cap k fallback = some (t,r) ∧ t ≤ cap ∧
    Spec (view (f t)) (.get k fallback) r (view (f t)) := by
  rw [extracted_eq]
  exact probe_total h k fallback

theorem extracted_reply {f : Nat → Obj} {cap : Nat} (h : Frames f cap) (k fallback : Nat) :
    ∃ t ≤ cap, Spec (view (f t)) (.get k fallback) (extractedReply f cap k fallback) (view (f t)) := by
  obtain ⟨t,r,run,le,post⟩ := extracted_total h k fallback
  exact ⟨t,le,by simpa [extractedReply,run] using post⟩

end LF

namespace LF.Life
open CL Project

-- One shard. IDs are fresh ghost allocation events, never machine addresses.
-- The first live generation is current. Its older links are the rest of live.
structure Gen where
  id : Nat
  cap : Nat

def current : List Gen → Nat
  | [] => 0
  | g :: _ => g.cap

def slots : List Gen → Nat
  | [] => 0
  | g :: tail => g.cap + slots tail

-- The header and each cell occupy exactly sixteen bytes on the target ABI.
def bytes (gs : List Gen) := 16 * (gs.length + slots gs)
def maxCap := (maxWord - 16) / 16
def guardCap := (maxCap - 1) / 2

theorem growth_safe {n : Nat} (allowed : n ≤ guardCap) :
    n * 2 ≤ maxWord ∧ n * 2 + 1 ≤ maxWord ∧
    0 < nextSize n ∧ nextSize n ≤ maxCap ∧
    16 * nextSize n ≤ maxWord ∧ 16 + 16 * nextSize n ≤ maxWord := by
  unfold guardCap maxCap maxWord at *
  unfold nextSize
  split <;> omega

theorem guard_exact (n : Nat) :
    n ≤ guardCap ↔ 16 + 16 * nextSize n ≤ maxWord := by
  unfold guardCap maxCap maxWord nextSize
  split <;> omega

inductive Chain : List Gen → Prop
  | empty : Chain []
  | single {g} (positive : 0 < g.cap) (safe : g.cap ≤ maxCap) : Chain [g]
  | more {g h tail} (prior : Chain (h :: tail))
      (twice : g.cap = h.cap * 2 + 1) (safe : g.cap ≤ maxCap) : Chain (g :: h :: tail)

theorem geometric {gs} (chain : Chain gs) :
    gs = [] ∨ (0 < current gs ∧ current gs ≤ maxCap ∧
      slots gs < 2 * current gs ∧ bytes gs < 2 * (16 + 16 * current gs)) := by
  induction chain with
  | empty => exact .inl rfl
  | single pos safe =>
    right
    simp only [current,slots,bytes,List.length_cons,List.length_nil]
    omega
  | more prior twice safe ih =>
    right
    rcases ih with no|good
    · contradiction
    simp only [current,slots,bytes,List.length_cons] at good ⊢
    omega

theorem safe_blocks {gs} (chain : Chain gs) :
    ∀ g ∈ gs, 0 < g.cap ∧ 16 + 16 * g.cap ≤ maxWord := by
  suffices ∀ g ∈ gs, 0 < g.cap ∧ g.cap ≤ maxCap by
    intro g mem
    obtain ⟨pos,h⟩ := this g mem
    unfold maxCap maxWord at *
    omega
  induction chain with
  | empty => simp
  | single pos safe => simp [pos,safe]
  | more prior twice safe ih =>
    intro g mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact ⟨by omega,safe⟩
    · exact ih g old

-- The activity count records outstanding calls in the model. It is not a
-- shared counter on the C read path. The owner supplies the quiet barrier.
structure State where
  issued : Nat
  live : List Gen
  freed : List Nat
  active : Nat
  closed : Bool

def start : State := ⟨0,[],[],0,false⟩
def publish (s : State) : State :=
  {s with issued := s.issued + 1, live := ⟨s.issued,nextSize (current s.live)⟩ :: s.live}
def attempt (s : State) (allocation : Bool) : State :=
  if current s.live ≤ guardCap ∧ allocation = true then publish s else s

def reclaim (s : State) : State :=
  {s with live := s.live.take 1, freed := (s.live.drop 1).map Gen.id ++ s.freed}
def destroy (s : State) : State :=
  {s with live := [], freed := s.live.map Gen.id ++ s.freed, closed := true}

-- Growth is committed at publication after initialization and copying.
-- A denied allocation or a write without growth changes no lifetime state.
inductive Step (s : State) : State → Prop
  | enter (open_ : s.closed = false) : Step s {s with active := s.active+1}
  | leave (busy : 0 < s.active) : Step s {s with active := s.active-1}
  | unchanged (open_ : s.closed = false) : Step s s
  | grow (open_ : s.closed = false) (guard : current s.live ≤ guardCap) :
      Step s (publish s)
  | collect (open_ : s.closed = false) (quiet : s.active = 0) : Step s (reclaim s)
  | close (open_ : s.closed = false) (quiet : s.active = 0) : Step s (destroy s)

inductive Reached : State → Prop
  | initial : Reached start
  | step {s t} (prior : Reached s) (action : Step s t) : Reached t

def Accounted (s : State) :=
  s.live.map Gen.id ++ s.freed = (List.range s.issued).reverse

variable {s t : State}

theorem attempt_step (open_ : s.closed = false) (allocation : Bool) :
    Step s (attempt s allocation) := by
  unfold attempt
  split
  · rename_i h
    exact .grow open_ h.1
  · exact .unchanged open_

theorem denied (s : State) (allocation : Bool)
    (refusal : guardCap < current s.live ∨ allocation = false) :
    attempt s allocation = s := by
  unfold attempt
  rw [if_neg]
  rintro ⟨h,yes⟩
  rcases refusal with overflow|no
  · omega
  · simp [no] at yes

theorem accounted (h : Reached s) : Accounted s := by
  induction h with
  | initial => rfl
  | @step s t prior action ih =>
    cases action with
    | enter | leave | unchanged => exact ih
    | grow =>
      simp only [Accounted,publish,List.range_succ,List.map_cons,List.cons_append,
        List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append] at ih ⊢
      rw [ih]
    | collect =>
      unfold Accounted reclaim
      dsimp only
      rw [← List.append_assoc,← List.map_append,List.take_append_drop]
      exact ih
    | close => simpa [Accounted,destroy] using ih

theorem chain (h : Reached s) : Chain s.live := by
  induction h with
  | initial => exact .empty
  | @step s t prior action ih =>
    cases action with
    | enter | leave | unchanged => exact ih
    | grow _ guard =>
      obtain ⟨_,_,pos,safe,_⟩ := growth_safe guard
      simp only [publish]
      generalize s.live = gs at *
      cases gs with
      | nil => exact .single pos safe
      | cons g rest =>
        have nz : g.cap ≠ 0 := by
          have bound := geometric ih
          simp only [current] at bound
          rcases bound with no|some
          · contradiction
          · exact Nat.ne_of_gt some.1
        exact .more ih (by simp [current,nextSize,nz]) safe
    | collect =>
      simp only [reclaim]
      generalize s.live = gs at *
      cases gs with
      | nil => exact .empty
      | cons g rest =>
        rcases geometric ih with no | ⟨pos,safe,_⟩
        · contradiction
        · exact .single pos safe
    | close => exact .empty

theorem exact_id (h : Reached s) (id : Nat) :
    (s.live.map Gen.id).count id + s.freed.count id = if id < s.issued then 1 else 0 := by
  rw [← List.count_append,accounted h,List.count_reverse]
  by_cases allocated : id < s.issued
  · rw [if_pos allocated]
    have low := List.count_pos_iff.mpr (List.mem_range.mpr allocated)
    have high := List.nodup_iff_count.mp (List.nodup_range (n:=s.issued)) id
    omega
  · rw [if_neg allocated]
    exact List.count_eq_zero_of_not_mem (by simpa using allocated)

theorem balance (h : Reached s) : s.live.length + s.freed.length = s.issued := by
  simpa using congrArg List.length (accounted h)

theorem protected_step (a : Step s t) (busy : 0 < s.active) :
    t.freed = s.freed ∧ ∀ g ∈ s.live, g ∈ t.live := by
  cases a with
  | enter | leave | unchanged => exact ⟨rfl,fun _ mem => mem⟩
  | grow => exact ⟨rfl,fun _ mem => List.mem_cons_of_mem _ mem⟩
  | collect _ quiet | close _ quiet => omega

-- Every intermediate state is busy, including the state before a reader's
-- final leave. The loop may contain any number of completed resizes.
inductive Busy : State → State → Prop
  | refl (s : State) : Busy s s
  | next {s t u} (span : Busy s t) (busy : 0 < t.active) (action : Step t u) : Busy s u

theorem retained (span : Busy s t) :
    t.freed = s.freed ∧ ∀ g ∈ s.live, g ∈ t.live := by
  induction span with
  | refl => exact ⟨rfl,fun _ mem => mem⟩
  | next _ busy action ih =>
    obtain ⟨same,keep⟩ := protected_step action busy
    exact ⟨same.trans ih.1,fun g mem => keep g (ih.2 g mem)⟩

theorem collect_exact (h : Reached s) (open_ : s.closed = false) (quiet : s.active = 0) :
    Reached (reclaim s) ∧ current (reclaim s).live = current s.live ∧
    (reclaim s).live = s.live.take 1 ∧
    (reclaim s).freed.length = s.live.length - 1 + s.freed.length ∧
    reclaim (reclaim s) = reclaim s := by
  refine ⟨.step h (.collect open_ quiet),?_,rfl,?_,?_⟩
  · simp only [reclaim]
    cases s.live <;> rfl
  · simp [reclaim]
  · simp only [reclaim]
    cases s.live <;> simp

theorem retired (h : Reached s) (closed : s.closed = true) :
    s.active = 0 ∧ s.live = [] ∧ ¬ ∃ t, Step s t := by
  have done : s.active = 0 ∧ s.live = [] := by
    induction h with
    | initial => contradiction
    | step _ action ih =>
      cases action with
      | leave busy =>
        have := (ih closed).1
        omega
      | close _ quiet => exact ⟨quiet,rfl⟩
      | enter o | unchanged o | grow o _ | collect o _ =>
        simp [publish,reclaim,o] at closed
  refine ⟨done.1,done.2,?_⟩
  rintro ⟨t,a⟩
  cases a with
  | leave busy => have := done.1; omega
  | enter o | unchanged o | grow o _ | collect o _ | close o _ => simp [o] at closed

theorem close_exact (h : Reached s) (open_ : s.closed = false) (quiet : s.active = 0) :
    Reached (destroy s) ∧ (destroy s).live = [] ∧
    (destroy s).freed.length = s.issued ∧
    ∀ id < s.issued, (destroy s).freed.count id = 1 := by
  have final : Reached (destroy s) := .step h (.close open_ quiet)
  refine ⟨final,rfl,by simpa [destroy] using balance h,?_⟩
  intro id exists_
  simpa [destroy,exists_] using exact_id final id

end LF.Life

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

namespace LF
open CM Project CL

-- A cut counts shared commit steps. Each step is either a single writer
-- publication or a stutter. There is no bound on writer steps between
-- two successive loads by a reader.
structure World (n : Nat) where
  tables : Nat → Tables
  op : Nat → Option (Op × Reply)
  init : tables 0 = fun _ => Obj.empty
  step : ∀ j, Tick n (tables j) (op j) (tables (j+1))

namespace World
variable {n : Nat} (w : World n)

def state (t : Nat) := contents n (w.tables t)

theorem sound (t i : Nat) : Good (w.tables t i) := by
  induction t generalizing i with
  | zero => rw [w.init]; exact empty_good
  | succ t ih => exact ((tick_sound ih (w.step t)).1 i).1

theorem advances (i : Nat) {t u : Nat} (le : t ≤ u) :
    Advance (w.tables t i) (w.tables u i) := by
  induction le with
  | refl => exact stationary _
  | @step u _ ih =>
    exact advance_trans ih (((tick_sound (w.sound u) (w.step u)).1 i).2)

def cap (i t : Nat) := (w.tables t i).f_cap

-- A reader captured shard i's root at cut start. For each subsequent
-- observation, use the active state up to the first replacement, then
-- retain the final state of that generation forever. Capacity distinguishes
-- generations because growth is strict and no live root ever shrinks.
def stamp (i start : Nat) : Nat → Nat
  | 0 => start
  | d+1 => if w.cap i (start+d+1) = w.cap i start then start+d+1 else stamp i start d

theorem stamp_range (i start d : Nat) :
    start ≤ w.stamp i start d ∧ w.stamp i start d ≤ start+d ∧
    w.cap i (w.stamp i start d) = w.cap i start := by
  induction d with
  | zero => simp [stamp]
  | succ d ih =>
    rw [stamp]
    split
    · rename_i same
      exact ⟨by omega,by omega,same⟩
    · exact ⟨ih.1,by omega,ih.2.2⟩

theorem stamp_mono (i start : Nat) {d e : Nat} (h : d ≤ e) :
    w.stamp i start d ≤ w.stamp i start e := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step e _ ih =>
    have hi := (w.stamp_range i start e).2.1
    rw [stamp]
    split <;> omega

theorem retired_frozen (i start d : Nat) (larger : w.cap i start < w.cap i (start+d+1))
    {e : Nat} (after : d ≤ e) : w.stamp i start e = w.stamp i start d := by
  induction after with
  | refl => rfl
  | @step e le ih =>
    have h : w.cap i (start+d+1) ≤ w.cap i (start+e+1) :=
      (w.advances i (Nat.succ_le_succ (Nat.add_le_add_left le start))).larger
    rw [stamp,if_neg (by omega),ih]

theorem last_active (i start d : Nat) :
    w.stamp i start d = start+d ∨
    w.cap i start < w.cap i (w.stamp i start d + 1) := by
  induction d with
  | zero => exact .inl rfl
  | succ d ih =>
    rw [stamp]
    split
    · exact .inl rfl
    · rename_i different
      right
      rcases ih with eq|larger
      · have h : w.cap i start ≤ w.cap i (start+d+1) :=
          (w.advances i (by omega : start ≤ start+d+1)).larger
        rw [eq]; omega
      · exact larger

-- offsets are the numbers of intervening steps at each actual load.
-- Repeating the last offset pads an arbitrary finite observation.
def samples (i start : Nat) (offset : Nat → Nat) (j : Nat) :=
  w.tables (w.stamp i start (offset j)) i

def OrderedLoads (offset : Nat → Nat) : Prop := ∀ i j, i ≤ j → offset i ≤ offset j

theorem frames (i start : Nat) {offset : Nat → Nat} (ordered : OrderedLoads offset) :
    Frames (w.samples i start offset) (w.cap i start) := by
  refine ⟨fun _ => w.sound _ _,fun j => (w.stamp_range i start (offset j)).2.2,?_⟩
  intro t u le pos bound nz
  have m := w.advances i (w.stamp_mono i start (ordered t u le))
  have left := (w.stamp_range i start (offset t)).2.2
  have right := (w.stamp_range i start (offset u)).2.2
  exact m.kept (right.trans left.symm) pos (Nat.lt_of_lt_of_eq bound left.symm) nz

def read (k old start : Nat) (offset : Nat → Nat) :=
  probe (w.samples (k%n) start offset) (w.cap (k%n) start) k old

theorem bounded_read (k old start : Nat) {offset : Nat → Nat} (ordered : OrderedLoads offset) :
    ∃ d r, w.read k old start offset = some (d,r) ∧ d ≤ w.cap (k%n) start := by
  obtain ⟨d,r,run,bound,_⟩ := probe_total (w.frames (k%n) start ordered) k old
  exact ⟨d,r,run,bound⟩

theorem read_point {k old start d : Nat} {r : Reply} {offset : Nat → Nat}
    (ordered : OrderedLoads offset) (run : w.read k old start offset = some (d,r)) :
    let cut := w.stamp (k%n) start (offset d)
    start ≤ cut ∧ cut ≤ start + offset d ∧ d ≤ w.cap (k%n) start ∧
    Spec (w.state cut) (.get k old) r (w.state cut) := by
  have bounds := w.stamp_range (k%n) start (offset d)
  obtain ⟨steps,answer⟩ := probe_sound (w.frames (k%n) start ordered) run
  refine ⟨bounds.1,bounds.2.1,steps,?_⟩
  generalize eq : view (w.samples (k%n) start offset d) = z at answer
  cases answer with
  | hit found => exact .hit ((congrFun eq k).trans found)
  | miss absent => exact .miss ((congrFun eq k).trans absent)

end World
end LF

namespace LF.World
open CM Project CL

-- Witnesses are auxiliary mathematical objects. An event is tagged with
-- the number of world steps consumed *after* it. A pure read costs zero
-- world steps. Writers consume one at their publication point.
abbrev Tagged := Nat × Event
def tag (id : Nat) (e : Tagged) :=
  (localEvent id e.2).map (fun ev => (e.1,ev))
def localLog (id : Nat) (es : List Tagged) := es.filterMap (tag id)
def publicLog (es : List Tagged) := (es.map Prod.snd).filterMap visible

variable {n : Nat} {w : World n} {endAt cut : Nat} {es : List Tagged}

def Effect (m : View) (event : Event) (after : View) : Prop :=
  match pointOnly event with
  | none => m = after
  | some (op,r) => Spec m op r after

inductive Play (w : World n) : Nat → List Tagged → Prop
  | start : Play w 0 []
  | snoc {t u es} (prior : Play w t es) (ev : Event)
      (adjacent : t ≤ u ∧ u ≤ t+1) (action : Effect (w.state t) ev (w.state u)) :
      Play w u (es ++ [(u,ev)])

theorem serial (played : Play w endAt es) :
    Serial ((es.map Prod.snd).filterMap pointOnly) (w.state endAt) := by
  induction played with
  | start =>
    have h : w.state 0 = fun _ => none := by
      funext k; simp [state,contents,w.init,empty_view]
    rw [h]; exact .empty
  | @snoc t u xs prev ev lim act ih =>
    simp only [List.map_append,List.map_cons,List.map_nil,List.filterMap_append,
      List.filterMap_cons,List.filterMap_nil]
    unfold Effect at act
    cases eq : pointOnly ev with
    | none =>
      simp only [eq] at act
      simpa [act] using ih
    | some pair =>
      obtain ⟨op,r⟩ := pair
      simp only [eq] at act
      exact Serial.next ih act

theorem local_append (id : Nat) (x y : List Tagged) :
    localLog id (x ++ y) = localLog id x ++ localLog id y := List.filterMap_append

theorem public_append (x y : List Tagged) :
    publicLog (x ++ y) = publicLog x ++ publicLog y := by
  simp [publicLog]

theorem local_projection (id : Nat) (xs : List Tagged) :
    (xs.map Prod.snd).filterMap (localEvent id) = (localLog id xs).map Prod.snd := by
  induction xs with
  | nil => rfl
  | cons e tail ih =>
    simp only [List.map_cons,List.filterMap_cons,localLog,tag] at ih ⊢
    cases localEvent id e.snd <;> simp [ih,localLog,tag]

-- A delayed reader may return long after its generation was replaced.
-- Insert its hidden point retrospectively at the computed cut. Preserve
-- every visible event and the entire local trace of every other call.
theorem insert_read {a k old : Nat} {r : Reply}
    (played : Play w endAt es) (within : cut ≤ endAt)
    (early : ∀ e ∈ localLog a es, e.1 ≤ cut)
    (action : Spec (w.state cut) (.get k old) r (w.state cut)) :
    ∃ ys, Play w endAt ys ∧ publicLog ys = publicLog es ∧
      ∀ j, localLog j ys = localLog j es ++
        (if j = a then [(cut,Event.point a (.get k old) r)] else []) := by
  let point := Event.point a (.get k old) r
  have place {t xs} (trace : Play w t xs) (same : cut = t) :
      ∃ ys, Play w t ys ∧ publicLog ys = publicLog xs ∧
        ∀ j, localLog j ys = localLog j xs ++
          (if j = a then [(cut,point)] else []) := by
    subst t
    refine ⟨xs ++ [(cut,point)],trace.snoc point ⟨by omega,by omega⟩ action,?_,?_⟩
    · simp [publicLog,point,visible]
    · intro j
      rw [local_append]
      by_cases eq : j = a <;> simp [point,localLog,tag,localEvent,eq]
  induction played with
  | start => exact place .start (by omega)
  | @snoc t u xs prev ev lim act ih =>
    by_cases last : cut = u
    · exact place (prev.snoc ev lim act) last
    have before : cut ≤ t := by omega
    rw [local_append] at early
    obtain ⟨ys,play,publicEq,focus⟩ :=
      ih before (fun e mem => early e (List.mem_append_left _ mem))
    refine ⟨ys ++ [(u,ev)],play.snoc ev lim act,?_,?_⟩
    · rw [public_append,public_append,publicEq]
    · intro j
      rw [local_append,local_append,focus]
      by_cases eq : j = a
      · subst j
        have absent : localLog a [(u,ev)] = [] := by
          cases hit : localEvent a ev with
          | none => simp [localLog,tag,hit]
          | some visit =>
            have h := early (u,visit) (List.mem_append_right _ (by simp [localLog,tag,hit]))
            change u ≤ cut at h
            omega
        simp [absent]
      · simp [eq]

end LF.World

namespace LF.World
open CM Project CL

inductive Stage where
  | fresh
  | pending (start : Nat) (op : Op)
  | written (start commit : Nat) (k v : Nat) (r : Bool)
  | finished

abbrev Calls := Nat → Stage

-- A history contains only public calls and replies. In particular the
-- reader constructor supplies actual observations and their times, not
-- an assumed linearization point or a sequential map postcondition.
inductive History (w : World n) : Nat → Calls → List Event → Prop
  | empty : History w 0 (fun _ => .fresh) []
  | invoke {t calls log} (prior : History w t calls log) (a : Nat) (op : Op)
      (fresh : calls a = .fresh) (valid : op.valid) :
      History w t (CM.set calls a (.pending t op)) (log ++ [.invoke a op])
  | delay {t calls log} (prior : History w t calls log) (quiet : w.op t = none) :
      History w (t+1) calls log
  | commit {t calls log a k v start r} (prior : History w t calls log)
      (active : calls a = .pending start (.put k v))
      (written : w.op t = some (.put k v,.put r)) :
      History w (t+1) (CM.set calls a (.written start (t+1) k v r)) log
  | respond {t calls log a k v start point r} (prior : History w t calls log)
      (active : calls a = .written start point k v r) :
      History w t (CM.set calls a .finished) (log ++ [.reply a (.put r)])
  | read {t calls log a k old start root offset d r} (prior : History w t calls log)
      (active : calls a = .pending start (.get k old))
      (began : start ≤ root) (ordered : OrderedLoads offset)
      (loaded : w.read k old root offset = some (d,r))
      (within : root + offset d ≤ t) :
      History w t (CM.set calls a .finished) (log ++ [.reply a r])

def Matches (a : Nat) (es : List Tagged) : Stage → Prop
  | .fresh => es = []
  | .pending t op => es = [(t,.invoke a op)]
  | .written start pt k v r => es = [(start,.invoke a (.put k v)),(pt,.point a (.put k v) (.put r))]
  | .finished => ∃ t p q op r, es = [(t,.invoke a op),(p,.point a op r),(q,.reply a r)]

theorem legal {id : Nat} {es : List Tagged} {s : Stage} (ok : Matches id (localLog id es) s) :
    Legal id ((es.map Prod.snd).filterMap (localEvent id)) := by
  rw [local_projection]
  cases s with
  | fresh => unfold Matches at ok; rw [ok]; exact .absent
  | pending _ op => unfold Matches at ok; rw [ok]; exact .pending op
  | written _ _ _ _ _ => unfold Matches at ok; rw [ok]; exact .decided _ _
  | finished =>
    obtain ⟨t,p,q,op,r,e⟩ := ok
    rw [e]; exact .finished op r

variable {n : Nat} {w : World n} {t : Nat} {calls : Calls} {log : List Event}

theorem realize (hist : History w t calls log) :
    ∃ es, Play w t es ∧ publicLog es = log ∧
    ∀ id, Matches id (localLog id es) (calls id) := by
  induction hist with
  | empty => exact ⟨[],.start,rfl,fun _ => rfl⟩
  | @invoke t c l prior a op fresh valid ih =>
    obtain ⟨es,play,shown,f⟩ := ih
    refine ⟨es ++ [(t,.invoke a op)],play.snoc (.invoke a op) ⟨by omega,by omega⟩ rfl,?_,?_⟩
    · rw [public_append,shown]; rfl
    · intro j
      have base := f j
      rw [local_append]
      by_cases eq : j = a
      · subst j
        rw [fresh] at base
        change localLog a es = [] at base
        rw [base]
        simp [CM.set,Matches,localLog,tag,localEvent]
      · simpa [CM.set,localLog,tag,localEvent,eq] using base
  | @delay t c l prior quiet ih =>
    obtain ⟨es,play,shown,f⟩ := ih
    have ev := w.step t
    rw [quiet] at ev
    have act := (tick_sound (w.sound t) ev).2
    refine ⟨es ++ [(t+1,.silent)],play.snoc (.silent) ⟨by omega,by omega⟩ act,?_,?_⟩
    · rw [public_append,shown]; simp [publicLog,visible]
    · intro j; rw [local_append]; simpa [localLog,tag,localEvent] using f j
  | @commit t c l a k v start r prior active written ih =>
    obtain ⟨es,play,shown,f⟩ := ih
    have ev := w.step t
    rw [written] at ev
    have act := (tick_sound (w.sound t) ev).2
    refine ⟨es ++ [(t+1,.point a (.put k v) (.put r))],play.snoc (.point a (.put k v) (.put r)) ⟨by omega,by omega⟩ act,?_,?_⟩
    · rw [public_append,shown]; simp [publicLog,visible]
    · intro j
      have base := f j
      rw [local_append]
      by_cases eq : j = a
      · subst j
        rw [active] at base
        unfold Matches at base
        rw [base]
        simp [CM.set,Matches,localLog,tag,localEvent]
      · simpa [CM.set,localLog,tag,localEvent,eq] using base
  | @respond t c l a k v start pt r prior active ih =>
    obtain ⟨es,play,shown,f⟩ := ih
    refine ⟨es ++ [(t,.reply a (.put r))],play.snoc (.reply a (.put r)) ⟨by omega,by omega⟩ rfl,?_,?_⟩
    · rw [public_append,shown]; rfl
    · intro j
      have base := f j
      rw [local_append]
      by_cases eq : j = a
      · subst j
        rw [active] at base
        unfold Matches at base
        rw [base,show CM.set c a Stage.finished a = .finished by simp [CM.set]]
        exact ⟨start,pt,t,.put k v,.put r,by simp [localLog,tag,localEvent]⟩
      · simpa [CM.set,localLog,tag,localEvent,eq] using base
  | @read t c l a k old start root offset d r prior active began order loaded within ih =>
    obtain ⟨es,play,shown,f⟩ := ih
    obtain ⟨lo,hi,_,spec⟩ := w.read_point order loaded
    let cut := w.stamp (k%n) root (offset d)
    have base := f a
    rw [active] at base
    unfold Matches at base
    have early : ∀ e ∈ localLog a es, e.1 ≤ cut := by
      rw [base]
      simp only [List.mem_singleton]
      rintro e rfl
      exact Nat.le_trans began lo
    obtain ⟨ys,playing,visibleEq,focus⟩ := insert_read play (Nat.le_trans hi within) early spec
    refine ⟨ys ++ [(t,.reply a r)],playing.snoc (.reply a r) ⟨by omega,by omega⟩ rfl,?_,?_⟩
    · rw [public_append,visibleEq,shown]; rfl
    · intro j
      rw [local_append,focus]
      by_cases eq : j = a
      · subst j
        rw [base,show CM.set c a Stage.finished a = .finished by simp [CM.set]]
        exact ⟨start,cut,t,.get k old,r,by simp [localLog,tag,localEvent,cut]⟩
      · simpa [CM.set,localLog,tag,localEvent,eq] using f j

theorem linearizable (hist : History w t calls log) : Linearizable log (w.state t) := by
  obtain ⟨es,play,shown,f⟩ := realize hist
  exact ⟨es.map Prod.snd,shown,fun id => legal (f id),serial play⟩

end LF.World

namespace LF
open CM Project CL

-- Relate every abstract commit to the physical shape transition. A store
-- leaves the chain alone, a growth adds exactly one fresh generation.
theorem chain_step {n : Nat} {b c : Tables} {action : Option (Op × Reply)}
    {s : Life.State} (open_ : s.closed = false) (step : Tick n b action c)
    (i : Nat) (size : Life.current s.live = (b i).f_cap) :
    ∃ t, Life.Step s t ∧ t.closed = false ∧ t.active = s.active ∧
      Life.current t.live = (c i).f_cap := by
  cases step with
  | idle => exact ⟨s,.unchanged open_,open_,rfl,size⟩
  | @write k v ok grant obj valid pub =>
    by_cases same : i = k % n
    · subst i
      rw [show CM.set b (k%n) obj (k%n) = obj by simp [CM.set]]
      cases pub with
      | zero _ | denied _ _ | store _ _ _ => exact ⟨s,.unchanged open_,open_,rfl,size⟩
      | grow nz need limit allowed run new =>
        have guard : Life.current s.live ≤ Life.guardCap := by rw [size]; exact limit
        refine ⟨Life.publish s,.grow open_ guard,open_,rfl,?_⟩
        change nextSize (Life.current s.live) = obj.f_cap
        rw [size,new]
    · exact ⟨s,.unchanged open_,open_,rfl,by simpa [CM.set,same] using size⟩

namespace World
variable {n : Nat} {w : World n} {i root last : Nat}

-- Follow the selected shard through every intervening commit. The physical
-- chain remains reachable and the captured block (if any) is still live.
theorem during {s : Life.State} (h : Life.Reached s) (open_ : s.closed = false)
    (active : 0 < s.active) (size : Life.current s.live = w.cap i root) (le : root ≤ last) :
    ∃ t, Life.Reached t ∧ Life.Busy s t ∧ t.closed = false ∧ t.active = s.active ∧
      Life.current t.live = w.cap i last ∧ (∀ g ∈ s.live, g ∈ t.live) ∧ t.freed = s.freed := by
  induction le with
  | refl => exact ⟨s,h,.refl _,open_,rfl,size,fun _ mem => mem,rfl⟩
  | @step u _ ih =>
    obtain ⟨v,hv,busy,op,count,cap,_,_⟩ := ih
    obtain ⟨t,st,good,nochange,linked⟩ := chain_step op (w.step u) i cap
    have span := Life.Busy.next busy (show 0 < v.active by omega) st
    have keep := Life.retained span
    exact ⟨t,.step hv st,span,good,nochange.trans count,linked,keep.2,keep.1⟩

theorem live_root (w : World n) (i root : Nat) :
    ∃ s, Life.Reached s ∧ s.closed = false ∧ 0 < s.active ∧
      Life.current s.live = w.cap i root := by
  let s : Life.State := {Life.start with active := 1}
  have init : Life.Reached s := .step .initial (.enter rfl)
  have zero : Life.current s.live = w.cap i 0 := by rw [cap,w.init]; rfl
  obtain ⟨t,h,_,op,c,z,_⟩ := during init rfl (Nat.zero_lt_succ 0) zero (Nat.zero_le root)
  exact ⟨t,h,op,by rw [c]; exact Nat.zero_lt_succ 0,z⟩

def cRead (w : World n) (k old root : Nat) (offset : Nat → Nat) :=
  let i := extractedRoute n k
  extracted (w.samples i root offset) (w.cap i root) k old

theorem read_refinement (width : WidthOK n) (w : World n) (k old root : Nat)
    (offset : Nat → Nat) : w.cRead k old root offset = w.read k old root offset := by
  simp only [cRead,extracted_route n k width,extracted_eq,read]

theorem progress (width : WidthOK n) (w : World n) (k old root : Nat)
    {offset : Nat → Nat} (ordered : OrderedLoads offset) :
    ∃ d r, w.cRead k old root offset = some (d,r) ∧ d ≤ w.cap (k%n) root := by
  rw [read_refinement width]
  exact w.bounded_read k old root ordered

-- A completed read can always be added to this public prefix. The cut is
-- synthesized, including when later writes have already responded.
theorem verified {log : List Event} {calls : Calls} {a k old start d : Nat}
    {offset : Nat → Nat} {r : Reply} (width : WidthOK n)
    (hist : History w last calls log) (pending : calls a = .pending start (.get k old))
    (began : start ≤ root) (ordered : OrderedLoads offset)
    (actual : w.cRead k old root offset = some (d,r)) (finish : root + offset d ≤ last) :
    d ≤ w.cap (k%n) root ∧
    Linearizable (log ++ [.reply a r]) (w.state last) ∧
    (∀ s, Life.Reached s → s.closed = false → 0 < s.active →
      Life.current s.live = w.cap (k%n) root →
      ∃ t, Life.Reached t ∧ Life.Busy s t ∧ Life.current t.live = w.cap (k%n) last ∧
        (∀ g ∈ s.live, g ∈ t.live) ∧ t.freed = s.freed ∧
        (t.live = [] ∨ Life.bytes t.live < 2 * (16 + 16 * w.cap (k%n) last))) := by
  rw [read_refinement width] at actual
  have point := w.read_point ordered actual
  refine ⟨point.2.2.1,linearizable (History.read hist pending began ordered actual finish),?_⟩
  intro s h op busy size
  obtain ⟨t,g,span,_,_,linked,kept,freed⟩ := during h op busy size (show root ≤ last by omega)
  refine ⟨t,g,span,linked,kept,freed,?_⟩
  rw [← linked]
  exact (Life.geometric (Life.chain g)).imp_right (fun a => a.2.2.2)

end World
end LF

#print axioms LF.carry
#print axioms LF.probe_room
#print axioms LF.probe_bounds
#print axioms LF.probe_loop
#print axioms LF.probe_observed
#print axioms LF.observed_spec
#print axioms LF.probe_total
#print axioms LF.probe_sound
#print axioms LF.extracted_route
#print axioms LF.extracted_eq
#print axioms LF.extracted_total
#print axioms LF.extracted_reply
#print axioms LF.Life.growth_safe
#print axioms LF.Life.guard_exact
#print axioms LF.Life.geometric
#print axioms LF.Life.safe_blocks
#print axioms LF.Life.attempt_step
#print axioms LF.Life.denied
#print axioms LF.Life.accounted
#print axioms LF.Life.chain
#print axioms LF.Life.exact_id
#print axioms LF.Life.balance
#print axioms LF.Life.protected_step
#print axioms LF.Life.retained
#print axioms LF.Life.collect_exact
#print axioms LF.Life.retired
#print axioms LF.Life.close_exact
#print axioms LF.stationary
#print axioms LF.advance_trans
#print axioms LF.alloc_limit
#print axioms LF.publish_possible
#print axioms LF.publish_sound
#print axioms LF.tick_sound
#print axioms LF.World.sound
#print axioms LF.World.advances
#print axioms LF.World.stamp_range
#print axioms LF.World.stamp_mono
#print axioms LF.World.retired_frozen
#print axioms LF.World.last_active
#print axioms LF.World.frames
#print axioms LF.World.bounded_read
#print axioms LF.World.read_point
#print axioms LF.World.serial
#print axioms LF.World.local_append
#print axioms LF.World.public_append
#print axioms LF.World.local_projection
#print axioms LF.World.insert_read
#print axioms LF.World.legal
#print axioms LF.World.realize
#print axioms LF.World.linearizable
#print axioms LF.chain_step
#print axioms LF.World.during
#print axioms LF.World.live_root
#print axioms LF.World.read_refinement
#print axioms LF.World.progress
#print axioms LF.World.verified
