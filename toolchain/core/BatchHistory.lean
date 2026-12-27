namespace Batch
open CM Project

-- Independent caller buffers use disjoint logical addresses. A call ID is
-- fresh for each batch, even when a thread reuses its physical storage.
structure Input where
  size : Nat → Nat
  ops : Nat → Op
  fits : ∀ b, size b ≤ 64
  valid : ∀ id, (ops id).valid

def addr (b i : Nat) := 64*b + i % 64
def routeOf (n : Nat) (d : Input) (b i : Nat) := index n (d.ops (addr b i))
def slots (d : Input) (b : Nat) := List.range (d.size b)
def groups (n : Nat) (d : Input) (b : Nat) := plan n (routeOf n d b) (slots d b)

inductive Kind where
  | start | run | finish
  deriving DecidableEq, Repr

structure Block where
  batch : Nat
  kind : Kind
  ids : List Nat

-- Every run block owns exactly one lock. No scheduler step cuts a block.
-- Invocations and replies use original slot order, including on a miss.
def script (n : Nat) (d : Input) (b : Nat) : List Block :=
  [⟨b,.start,slots d b⟩] ++
    (groups n d b).map (fun g => ⟨b,.run,g⟩) ++ [⟨b,.finish,slots d b⟩]

def Admitted (n : Nat) (d : Input) (sched : List Block) :=
  ∀ b, sched.filter (fun a => a.batch == b) <+: script n d b

def Complete (n : Nat) (d : Input) (sched : List Block) (b : Nat) :=
  sched.filter (fun a => a.batch == b) = script n d b

abbrev Letter := Kind × Nat
def lines (a : Block) : List Letter := a.ids.map fun i => (a.kind,addr a.batch i)
def expand (sched : List Block) := sched.flatMap lines
def focus (id : Nat) (es : List Letter) :=
  (es.filter (fun x => x.2 == id)).map Prod.fst

variable {n : Nat} {d : Input} {b i : Nat} {sched : List Block}

theorem addr_ok (inside : i < d.size b) : addr b i = 64*b + i := by
  have := d.fits b
  simp [addr,Nat.mod_eq_of_lt (show i < 64 by omega)]

theorem addr_batch (b i : Nat) : addr b i / 64 = b := by unfold addr; omega
theorem addr_slot (b i : Nat) : addr b i % 64 = i % 64 := by unfold addr; omega

theorem perm (width : 0 < n) (d : Input) (b : Nat) :
    (groups n d b).flatten.Perm (slots d b) :=
  plan_perm (fun _ _ => routed width _)

theorem stable (width : 0 < n) (d : Input) (b j : Nat) :
    bucket (routeOf n d b) (groups n d b).flatten j =
    bucket (routeOf n d b) (slots d b) j :=
  plan_stable (fun _ _ => routed width _) _

theorem script_ok (n : Nat) (d : Input) (b : Nat) : Admitted n d (script n d b) := by
  intro c
  by_cases same : b = c
  · subst c
    rw [List.filter_eq_self.mpr]
    · exact List.prefix_refl _
    · simp [script]; grind
  · rw [List.filter_eq_nil_iff.mpr]
    · exact List.nil_prefix
    · simp [script,same]; grind

theorem block_ok (ad : Admitted n d sched) {a : Block} (mem : a ∈ sched) :
    (∀ i ∈ a.ids, i < d.size a.batch) ∧
    (a.kind = .run → a.ids ≠ [] ∧
      ∃ j, j < n ∧ ∀ i ∈ a.ids, routeOf n d a.batch i = j) := by
  have h := (ad a.batch).mem (List.mem_filter.mpr ⟨mem,by simp⟩)
  simp only [script,List.mem_append,List.mem_singleton,List.mem_map] at h
  generalize a.batch = b at *
  rcases h with (openCall|⟨g,inPlan,step⟩)|closeCall
  · rw [openCall]; simp [slots]
  · obtain ⟨ne,j,lt,eq,all⟩ := plan_member inPlan
    rw [← step]
    exact ⟨fun i hi => List.mem_range.mp (mem_bucket.mp (eq ▸ hi)).1,fun _ => ⟨ne,j,lt,all⟩⟩
  · rw [closeCall]; simp [slots]

private theorem focus_append (id : Nat) (x y : List Letter) :
    focus id (x ++ y) = focus id x ++ focus id y := by simp [focus]

private theorem project (id : Nat) (xs : List Block) :
    focus id (expand xs) =
      focus id (expand (xs.filter (fun a => a.batch == id/64))) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.filter_cons]
    split
    · simp only [expand,List.flatMap_cons,focus_append] at ih ⊢
      rw [ih]
    next ne =>
      have empty : focus id (lines a) = [] := by
        unfold focus
        rw [List.filter_eq_nil_iff.mpr]
        · rfl
        intro k mem eq
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
        have same : addr a.batch i = id := beq_iff_eq.mp eq
        exact ne (beq_iff_eq.mpr (by rw [← same,addr_batch]))
      change focus id (lines a ++ expand xs) = _
      rw [focus_append,empty,List.nil_append,ih]

private theorem focused {xs : List Nat} (id : Nat) (k : Kind) (b : Nat)
    (same : id / 64 = b) (ord : xs.Perm (slots d b)) :
    focus id (lines ⟨b,k,xs⟩) =
      if id % 64 < d.size b then [k] else [] := by
  have unique := ord.nodup_iff.mpr (List.nodup_range)
  have single (i : Nat) (hi : i ∈ xs) : (addr b i == id) = (i == id % 64) := by
    rw [addr_ok (d := d) (b := b) (List.mem_range.mp (ord.mem_iff.mp hi))]
    apply Bool.eq_iff_iff.mpr; simp; omega
  have eq : xs.filter (fun i => addr b i == id) = xs.filter (fun i => i == id % 64) :=
    List.filter_congr (fun i hi => single i hi)
  simp only [focus,lines,List.filter_map,Function.comp_def,List.map_map]
  rw [eq,List.map_const',← List.count_eq_length_filter,unique.count]
  simp only [ord.mem_iff,slots,List.mem_range]
  split <;> rfl

private theorem runs (b : Nat) (gs : List (List Nat)) :
    expand (gs.map (fun g => Block.mk b .run g)) = lines ⟨b,.run,gs.flatten⟩ := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [expand,lines] at ih ⊢; exact ih

theorem full_focus (width : 0 < n) (d : Input) (id : Nat) :
    focus id (expand (script n d (id / 64))) =
      if id % 64 < d.size (id / 64) then [.start,.run,.finish] else [] := by
  unfold script
  rw [show ∀ x y, expand (x ++ y) = expand x ++ expand y from
    fun _ _ => List.flatMap_append, show ∀ x y, expand (x ++ y) = expand x ++ expand y from
    fun _ _ => List.flatMap_append,runs]
  rw [focus_append,focus_append]
  simp only [show ∀ a, expand [a] = lines a from fun a => by simp [expand]]
  rw [focused (d:=d) id _ _ rfl (List.Perm.refl _),focused id _ _ rfl (perm width d _),
      focused (d:=d) id _ _ rfl (List.Perm.refl _)]
  split <;> rfl

theorem focus_prefix (width : 0 < n) (ad : Admitted n d sched) (id : Nat) :
    focus id (expand sched) <+: [.start,.run,.finish] := by
  rw [project]
  obtain ⟨tail,h⟩ := ad (id/64)
  have full := full_focus width d id
  rw [← h,show ∀ x y, expand (x ++ y) = expand x ++ expand y from
    fun _ _ => List.flatMap_append,focus_append] at full
  split at full
  · exact ⟨_,full⟩
  · rw [(List.append_eq_nil_iff.mp full).1]; exact List.nil_prefix

theorem complete_slot (width : 0 < n) (done : Complete n d sched b) (hi : i < d.size b) :
    focus (addr b i) (expand sched) = [.start,.run,.finish] := by
  have full := full_focus width d (addr b i)
  have bound := d.fits b
  rw [addr_batch,addr_slot,if_pos (by omega)] at full
  rw [project,addr_batch,done,full]

end Batch
