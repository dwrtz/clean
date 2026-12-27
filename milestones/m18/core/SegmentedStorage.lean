namespace Inc
open CL Project CM LF F_table_put

-- Only the first 'blocks z' entries of a directory may be read, where
-- z is the number of cells initialized so far. A short tail has no padding.
def directory (c : Nat) := 32 + 8 * blocks c
def backing (c z : Nat) := min c (1024 * blocks z)
def footprint (c z : Nat) := directory c + 16 * backing c z

theorem alloc_bounds {c : Nat} (h : c ≤ Epoch.limit) :
    ((maxWord - 32) / 16 - 1) / 2 = maxOld ∧ c + 1023 ≤ maxWord ∧
    32 ≤ directory c ∧ directory c ≤ maxWord ∧ blocks c ≤ maxWord := by
  unfold Epoch.limit maxWord at h
  unfold directory blocks maxOld maxWord
  omega

theorem address {c z i : Nat} (lt : i < z) (bound : z ≤ c) :
    block i < blocks z ∧ blocks z ≤ blocks c ∧ offset i < cells c (block i * 1024) ∧
    16 * cells c (block i * 1024) ≤ 16384 ∧ block i * 1024 + offset i = i := by
  unfold block blocks offset cells
  omega

theorem unique_address (i j : Nat) :
    (block i = block j ∧ offset i = offset j) ↔ i = j := by
  unfold block offset
  omega

-- Representation applies to either key or value words. Values outside
-- the initialized prefix are unspecified. Only address-bounded reads count.
abbrev Parts := Nat → Nat → Nat
def flatten (c : Nat) (p : Parts) : Buf := ⟨c,fun i => p (block i) (offset i)⟩
def storePart (p : Parts) (i x : Nat) : Parts :=
  CM.set p (block i) (CM.set (p (block i)) (offset i) x)

theorem store_refines (c : Nat) (p : Parts) (i x : Nat) :
    flatten c (storePart p i x) = (flatten c p).put i x := by
  unfold flatten Buf.put storePart CM.set
  congr 1
  funext j
  by_cases b : block j = block i
  · simp [b,← unique_address j i]
  · simp [b,← unique_address j i]

theorem aligned (q u : Nat) : initStart q u % 64 = 0 := by
  unfold initStart
  omega

theorem attach_step {a c : Nat} (ok : a < c) (multiple : a % 64 = 0) :
    let stop := min (a+64) c
    blocks stop = blocks a + (if offset a = 0 then 1 else 0) ∧
    (offset a = 0 → block a = blocks a ∧ block a < blocks c) ∧
    (offset a ≠ 0 → block a < blocks a) ∧
    (∀ j, a ≤ j → j < stop → block j = block a) := by
  unfold blocks offset block
  dsimp only
  refine ⟨?_,by omega,by omega,fun j lo hi => ?_⟩
  · split <;> omega
  · omega

theorem overhead {z c : Nat} (le : z ≤ c) :
    directory c + 16*z ≤ footprint c z ∧
    footprint c z < directory c + 16*z + 16384 ∧
    footprint c c = directory c + 16*c := by
  unfold footprint backing blocks
  omega

theorem part_sum (c n : Nat) :
    ((List.range n).map (fun j => cells c (j*1024))).sum = min c (1024*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append_nat,ih]
    simp only [List.map_singleton,List.sum_cons,List.sum_nil,cells]
    omega


-- At a stable cut, identify each allocation by its shard-local capacity
-- and index. The directory (none) is the last release in dispose.
abbrev Allocation := Nat × Option Nat
def dispose (c z : Nat) : List Allocation :=
  (List.range (blocks z)).map (fun j => (c,some j)) ++ [(c,none)]

theorem dispose_iff (c z t : Nat) (j : Option Nat) :
    (t,j) ∈ dispose c z ↔ t = c ∧ (∀ i, j = some i → i < blocks z) := by
  cases j <;> simp [dispose] <;> grind

theorem dispose_once (c z : Nat) : (dispose c z).Nodup := by
  unfold dispose
  apply List.nodup_append.mpr
  refine ⟨?_,by simp,?_⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    simpa [List.Nodup,Ne] using (List.nodup_range (n:=blocks z))
  · intro a ha b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    simp at hb
    simp [hb]

def releases (z : Nat → Nat) (xs : List Nat) :=
  xs.flatMap fun c => dispose c (z c)

theorem releases_once (z : Nat → Nat) {xs : List Nat} (h : xs.Nodup) :
    (releases z xs).Nodup := by
  induction xs with
  | nil => simp [releases]
  | cons c xs ih =>
    obtain ⟨ne,hd⟩ := List.nodup_cons.mp h
    refine List.nodup_append.mpr ⟨dispose_once c _,ih hd,?_⟩
    rintro ⟨t,j⟩ ha _ hb rfl
    obtain ⟨u,mem,live⟩ := List.mem_flatMap.mp hb
    have eq := ((dispose_iff _ _ _ _).mp ha).1
    have eq' := ((dispose_iff _ _ _ _).mp live).1
    exact ne (by rwa [← eq,eq'])


def initialized (s : State) : Nat :=
  match s.draft with
  | .idle => 0
  | .clearing z => z
  | .moving _ => nextSize s.root.f_cap

theorem cursor {o : Obj} {q : Nat} {d : Draft} (f : Form o.f_cap q) (ph : Phase o q d) :
    initialized ⟨o,d⟩ = min (initStart q o.f_used) (nextSize o.f_cap) := by
  have big := (unit_exact f).2.2.2
  cases ph with
  | idle lo => simp [initialized,initStart,Nat.sub_eq_zero_of_le lo]
  | clearing a b fits =>
    have h := setup f fits (Nat.le_of_lt a) b
    simp only [initialized]
    omega
  | moving a _ _ =>
    simp only [initialized,initStart,beginInit,beginCopy,span] at *
    omega

-- The attachment counter is derived from the same committed count as the
-- logical cursor. On a successful warm-up step it increases exactly when
-- the next malloc is required. No second segment can be touched.
theorem attach_refines {o : Obj} {q i k v : Nat} {d : Draft} (f : Form o.f_cap q)
    (ph : Phase o q d) (fits : o.f_cap ≤ maxOld)
    (a : beginInit q ≤ o.f_used) (b : o.f_used < beginCopy q) :
    let n := nextSize o.f_cap
    let old := initialized ⟨o,d⟩
    let z := initialized ⟨wrote o i k v,warm q o.f_used n⟩
    old = initStart q o.f_used ∧ z = initEnd q o.f_used n ∧
    blocks z = blocks old + (if offset old = 0 then 1 else 0) ∧
    ∀ j, old ≤ j → j < z → block j = block old ∧ block j < blocks z ∧
      offset j < cells n (block j * 1024) := by
  have steps := setup f fits a b
  have lt : initStart q o.f_used < nextSize o.f_cap := by omega
  have old := (cursor f ph).trans (Nat.min_eq_left (Nat.le_of_lt lt))
  have z : initialized ⟨wrote o i k v,warm q o.f_used (nextSize o.f_cap)⟩ =
      initEnd q o.f_used (nextSize o.f_cap) := by
    simp only [warm]
    split
    · rename_i eq
      exact eq.symm
    · rfl
  have st := attach_step lt (aligned q o.f_used)
  dsimp only
  rw [old,z]
  refine ⟨rfl,rfl,st.1,?_⟩
  intro j low hi
  have adr := address hi steps.2.1
  exact ⟨st.2.2.2 j low hi,adr.1,adr.2.2.1⟩

-- The first malloc can leave a temporary directory. On a segment denial
-- dispose of just that header, retaining every previously acquired part.
def attempt (c a : Nat) (dir part : Bool) : List Allocation × List Allocation :=
  let newDir : List Allocation := if a = 0 ∧ dir then [(c,none)] else []
  if a = 0 ∧ !dir then ([],[])
  else if part then (newDir ++ [(c,some (block a))],[])
  else (newDir,newDir)

theorem failure_balanced (c a : Nat) (dir part : Bool)
    (failed : (a = 0 ∧ dir = false) ∨ part = false) :
    (attempt c a dir part).1 = (attempt c a dir part).2 ∧
    (a ≠ 0 → (attempt c a dir part).2 = []) := by
  by_cases z : a = 0 <;> cases dir <;> cases part <;> simp_all [attempt]

theorem denial {o : Obj} {d : Draft} {k v : Nat} (h : Valid o d)
    (kw : k ≤ maxWord) (vw : v ≤ maxWord) (nz : k ≠ 0) (pos : o.f_cap ≠ 0)
    (fresh : o.f_keys.buf.data (locate o.f_keys.buf k) = 0)
    (a : beginInit (unitSize o.f_cap) ≤ o.f_used)
    (b : o.f_used < beginCopy (unitSize o.f_cap))
    (edge : offset (initStart (unitSize o.f_cap) o.f_used) = 0) :
    put o d k v false = (false,⟨o,d⟩) ∧
    Refines o d k v (put o d k v false) := by
  refine ⟨?_,put_refines h kw vw false⟩
  simp [put,nz,pos,fresh,a,b,edge]

def fill (s : State) (c : Nat) :=
  if c = nextSize s.root.f_cap then initialized s else c

def requested (z : Nat → Nat) (xs : List Nat) :=
  (xs.map fun c => footprint c (z c)).sum

-- Charge at most a 1/2048 fractional overhead plus 16 bytes per
-- generation against the inherited contiguous-layout reference weight.
theorem requested_bound (z : Nat → Nat) (xs : List Nat) :
    2048 * requested z xs ≤ 2049 * Epoch.bytes xs + 32768 * xs.length := by
  induction xs with
  | nil => simp [requested,Epoch.bytes]
  | cons c cs ih =>
    have one : 2048 * footprint c (z c) ≤ 2049 * Epoch.cost c + 32768 := by
      unfold footprint directory backing Epoch.cost blocks
      omega
    simp only [requested,Epoch.bytes,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

-- Include paid allocations in the uniqueness proof, but charge only
-- current, waiting and unfinished allocations to live requested bytes.
theorem physical {n : Nat} {w : World n} {m : Epoch.Meter w} {bus : Epoch.Bus}
    {i t : Nat} {b : Epoch.Book} {d : Draft} (ledger : Epoch.Ledger m bus i t b)
    (h : Valid (w.tables t i) d) :
    let c := w.cap i t
    let s : State := ⟨w.tables t i,d⟩
    let all_ := privateCaps s ++ Epoch.allCaps c b
    let live := privateCaps s ++ Epoch.live c b
    (releases (fill s) all_).Nodup ∧
    (∀ u ∈ Epoch.issued w i t, ∀ j, (u,j) ∈ releases (fill s) all_ ↔
      ∀ x, j = some x → x < blocks u) ∧
    2048 * requested (fill s) live ≤
      2049 * (2 * Epoch.cost c + 176 + Epoch.cost (nextSize c)) + 32768 * 57 := by
  dsimp only
  have te := teardown ledger h
  refine ⟨releases_once _ te.1,?_,?_⟩
  · intro u hu j
    have le := ((Epoch.identities w i t).2.2.1 u hu).2
    have big : w.cap i t < nextSize (w.cap i t) := by unfold nextSize; split <;> omega
    have full : fill ⟨w.tables t i,d⟩ u = u := if_neg (show u ≠ nextSize (w.cap i t) by omega)
    have mem := (Epoch.accounted ledger).mem_iff.mpr hu
    constructor
    · intro entry
      obtain ⟨x,_,key⟩ := List.mem_flatMap.mp entry
      obtain ⟨eq,ok⟩ := (dispose_iff _ _ _ _).mp key
      subst x
      rwa [full] at ok
    · intro ok
      apply List.mem_flatMap.mpr
      exact ⟨u,List.mem_append_right _ mem,(dispose_iff _ _ _ _).mpr ⟨rfl,by rwa [full]⟩⟩
  · have est := requested_bound (fill ⟨w.tables t i,d⟩)
        (privateCaps ⟨w.tables t i,d⟩ ++ Epoch.live (w.cap i t) b)
    have lim := (Epoch.storage ledger).2.1
    have size := te.2.2
    have extra : (privateCaps ⟨w.tables t i,d⟩).length ≤ 1 := by cases d <;> simp [privateCaps]
    rw [List.length_append] at est
    omega


-- Model the actual acquisition order, independent of the order used by
-- dispose. At offset zero, obtain a new segment, and a header only at zero.
def owned (c z : Nat) := if z = 0 then [] else dispose c z

theorem acquired {a c : Nat} (lt : a < c) (al : a % 64 = 0) :
    let stop := min (a+64) c
    let got := if offset a = 0 then (attempt c a true true).1 else []
    (owned c a ++ got).Perm (owned c stop) := by
  have pos : min (a+64) c ≠ 0 := by omega
  have step := attach_step lt al
  have count := step.1
  dsimp only
  unfold owned
  rw [if_neg pos]
  by_cases edge : offset a = 0
  · rw [if_pos edge] at count
    rw [if_pos edge]
    have index := (step.2.1 edge).1
    simp only [dispose,count,List.range_succ,List.map_append,List.map_singleton,List.append_assoc]
    by_cases first : a = 0
    · subst a
      change [(c,none),(c,some 0)].Perm [(c,some 0),(c,none)]
      exact List.Perm.swap _ _ _
    · simp only [if_neg first,attempt,first,false_and,if_false,if_true,List.nil_append,
        List.append_assoc,index]
      exact List.Perm.append_left _ (List.Perm.swap _ _ _)
  · have nonzero : a ≠ 0 := by intro z; simp [z,offset] at edge
    rw [if_neg edge] at count
    simp [edge,nonzero,dispose,count]

def charge (p : Allocation) : Nat :=
  match p.2 with
  | none => directory p.1
  | some j => 16 * cells p.1 (j*1024)

theorem charged (c z : Nat) :
    ((dispose c z).map charge).sum = footprint c z := by
  have total (n : Nat) : ((List.range n).map (fun j => 16*cells c (j*1024))).sum =
      16 * min c (1024*n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.map_append,List.sum_append_nat,ih]
      simp only [List.map_singleton,List.sum_cons,List.sum_nil,cells]
      omega
  simp only [dispose,List.map_append,List.sum_append_nat,List.map_singleton,List.sum_cons,
    List.sum_nil,List.map_map,Function.comp_def,charge]
  rw [total]
  unfold footprint backing
  omega

theorem total_charge (z : Nat → Nat) (xs : List Nat) :
    ((releases z xs).map charge).sum = requested z xs := by
  induction xs with
  | nil => simp [releases,requested]
  | cons c cs ih =>
    change (((dispose c (z c)) ++ releases z cs).map charge).sum = _
    rw [List.map_append,List.sum_append_nat,charged,ih]
    simp [requested]

theorem pending_release {s : State} (h : Valid s.root s.draft) :
    releases (fill s) (privateCaps s) = owned (nextSize s.root.f_cap) (initialized s) := by
  obtain ⟨o,d⟩ := s
  rcases h.phase with ⟨_,empty⟩ | ⟨q,f,ph⟩
  · simp only at empty
    subst d
    rfl
  · simp only at f ph
    cases ph with
    | idle => rfl
    | clearing a _ _ =>
      have pos : initStart q o.f_used ≠ 0 := by unfold initStart; omega
      simp [owned,releases,privateCaps,initialized,fill,pos]
    | moving =>
      have pos : nextSize o.f_cap ≠ 0 := by unfold nextSize; split <;> omega
      simp [owned,releases,privateCaps,initialized,fill,pos]

end Inc
