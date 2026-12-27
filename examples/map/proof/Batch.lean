namespace Batch

-- Each number is a request slot. Traversing a bucket in input order also
-- preserves program order among all operations on the same key.
def bucket (route : Nat → Nat) (input : List Nat) (i : Nat) : List Nat :=
  input.filter (fun a => route a == i)

def touched (n : Nat) (route : Nat → Nat) (input : List Nat) : List Nat :=
  (List.range n).filter (fun i => !(bucket route input i).isEmpty)

def plan (n : Nat) (route : Nat → Nat) (input : List Nat) : List (List Nat) :=
  (touched n route input).map (bucket route input)

variable {n : Nat} {route : Nat → Nat} {input : List Nat}

theorem mem_bucket {i a : Nat} : a ∈ bucket route input i ↔ a ∈ input ∧ route a = i := by
  simp [bucket]

theorem mem_touched {i : Nat} :
    i ∈ touched n route input ↔ i < n ∧ bucket route input i ≠ [] := by
  simp [touched]

theorem plan_member {g : List Nat} (h : g ∈ plan n route input) :
    g ≠ [] ∧ ∃ i, i < n ∧ g = bucket route input i ∧ ∀ a ∈ g, route a = i := by
  obtain ⟨i,member,rfl⟩ := List.mem_map.mp h
  obtain ⟨lt,nonempty⟩ := mem_touched.mp member
  exact ⟨nonempty,i,lt,rfl,fun _ h => (mem_bucket.mp h).2⟩

theorem plan_sorted (n : Nat) (route : Nat → Nat) (input : List Nat) :
    (plan n route input).Pairwise (fun g h => ∀ a ∈ g, ∀ b ∈ h, route a < route b) := by
  apply List.Pairwise.map _ _ (List.pairwise_lt_range.filter _)
  intro i j lt a ha b hb
  rw [(mem_bucket.mp ha).2,(mem_bucket.mp hb).2]
  exact lt

private theorem bucket_id (route : Nat → Nat) (input : List Nat) (i : Nat) :
    bucket route (bucket route input i) i = bucket route input i :=
  List.filter_eq_self.mpr fun _ h => beq_iff_eq.mpr (mem_bucket.mp h).2

private theorem bucket_other {i j : Nat} (ne : j ≠ i) :
    bucket route (bucket route input j) i = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro a h eq
  exact ne ((mem_bucket.mp h).2.symm.trans (beq_iff_eq.mp eq))

private theorem select_one (ids : List Nat) (uniq : ids.Nodup) (i : Nat) :
    bucket route ((ids.map (bucket route input)).flatten) i =
    if i ∈ ids then bucket route input i else [] := by
  induction ids with
  | nil => simp [bucket]
  | cons j js ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp uniq
    rw [List.map_cons,List.flatten_cons]
    have concat (l r) : bucket route (l ++ r) i =
        bucket route l i ++ bucket route r i := List.filter_append _ _
    rw [concat,ih tail]
    by_cases h : j = i
    · subst j
      simp [bucket_id,fresh]
    · simp [bucket_other h,Ne.symm h]

theorem plan_stable (bound : ∀ a ∈ input, route a < n) (i : Nat) :
    bucket route (plan n route input).flatten i = bucket route input i := by
  have uniq : (touched n route input).Nodup := List.nodup_range.filter _
  rw [plan,select_one _ uniq]
  split
  · rfl
  next absent =>
    symm
    apply List.filter_eq_nil_iff.mpr
    intro a present eq
    have same := beq_iff_eq.mp eq
    have member : a ∈ bucket route input i := mem_bucket.mpr ⟨present,same⟩
    exact absent (mem_touched.mpr ⟨same ▸ bound _ present,fun empty =>
      List.not_mem_nil (empty ▸ member)⟩)

theorem plan_perm (bound : ∀ a ∈ input, route a < n) :
    (plan n route input).flatten.Perm input := by
  apply List.perm_iff_count.mpr
  intro a
  have count (xs : List Nat) : (bucket route xs (route a)).count a = xs.count a :=
    List.count_filter (by simp)
  rw [← count,plan_stable bound,count]

private theorem group_count (gs : List (List Nat)) (hne : ∀ g ∈ gs, g ≠ []) :
    gs.length ≤ gs.flatten.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have pos := List.length_pos_iff.mpr (hne g (by simp))
    have le := ih (fun a h => hne a (by simp [h]))
    simp only [List.length_cons,List.flatten_cons,List.length_append]
    omega

theorem plan_length (bound : ∀ a ∈ input, route a < n) :
    (plan n route input).length ≤ n ∧ (plan n route input).length ≤ input.length := by
  constructor
  · rw [plan,List.length_map,touched]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  · exact Nat.le_trans (group_count _ (fun _ h => (plan_member h).1))
      (Nat.le_of_eq (plan_perm bound).length_eq)

end Batch
namespace Batch

variable {n count : Nat} {route : Nat → Nat} {input : List Nat}

-- The direct loop has no grouping workspace. It uses the first request's
-- lock for all requests when either count or shard count is one.
theorem fast_lock (bound : ∀ a, a < count → route a < n) (one : count = 1 ∨ n = 1)
    {a : Nat} (ha : a < count) : route a = route 0 ∧ route 0 < n := by
  have := bound a ha
  have := bound 0 (by omega)
  rcases one with h|h
  · have eq : a = 0 := by omega
    exact ⟨congrArg route eq,by omega⟩
  · omega

theorem fast_path (bound : ∀ a ∈ input, route a < n) (present : input ≠ [])
    (one : input.length = 1 ∨ n = 1) : plan n route input = [input] := by
  have ⟨width,size⟩ := plan_length bound
  have perm := (plan_perm bound).length_eq
  cases h : plan n route input with
  | nil =>
    rw [h] at perm
    exact False.elim (present (List.length_eq_zero_iff.mp perm.symm))
  | cons g gs =>
    rw [h,List.length_cons] at width size
    have rest : gs = [] := List.length_eq_zero_iff.mp (by omega)
    subst gs
    obtain ⟨_,i,_,_,same⟩ := plan_member (g := g) (by rw [h]; simp)
    have identity : bucket route g i = g :=
      List.filter_eq_self.mpr fun a ha => beq_iff_eq.mpr (same a ha)
    have stable := plan_stable bound i
    rw [h,List.flatten_cons,List.flatten_nil,List.append_nil,identity] at stable
    have len : g.length = input.length := by simpa [h] using perm
    have sub : bucket route input i = input := by
      apply List.Sublist.eq_of_length
      · exact List.filter_sublist
      · rw [← stable]; exact len
    rw [stable,sub]

-- The C array next is uninitialized until its slot is pushed. The model
-- returns none for a read before initialization or an invalid array index.
-- Heads outside [0,n) are never read in an accepted execution.
structure Links where
  head : Nat → Nat
  next : Nat → Option Nat

def fresh : Links := ⟨fun _ => 64,fun _ => none⟩

def push (n count : Nat) (route : Nat → Nat) (acc : Option Links) (a : Nat) :
    Option Links := do
  let old ← acc
  guard (a < count ∧ a < 64 ∧ route a < n ∧ route a < 256)
  let i := route a
  guard (old.head i < 256)
  return ⟨fun j => if j = i then a else old.head j,
          fun b => if b = a then some (old.head i) else old.next b⟩

def build (n count : Nat) (route : Nat → Nat) (input : List Nat) : Option Links :=
  input.reverse.foldl (push n count route) (some fresh)

-- A valid chain has one sentinel end and a bounded, initialized read at
-- every earlier step. The list records exactly the indices traversed.
inductive Chain (count : Nat) (next : Nat → Option Nat) : Nat → List Nat → Prop where
  | stop : Chain count next 64 []
  | node {a b : Nat} {rest : List Nat} (slot : a < count) (small : a < 64)
      (read : next a = some b) (tail : Chain count next b rest) :
      Chain count next a (a :: rest)

private theorem Chain.frame {next : Nat → Option Nat} {i a x : Nat}
    (h : Chain count next i input) (free : a ∉ input) :
    Chain count (fun j => if j = a then some x else next j) i input := by
  induction h with
  | stop => exact .stop
  | @node j k rest valid small read _ ih =>
    have ne : j ≠ a := by intro eq; apply free; simp [eq]
    exact .node valid small (by simpa [ne] using read) (ih fun dup => free (List.mem_cons_of_mem j dup))

private theorem Chain.byte {next : Nat → Option Nat} {i : Nat}
    (h : Chain count next i input) : i < 256 := by
  cases h with
  | stop => decide
  | node => omega

theorem chains (width : n ≤ 256) (admit : count ≤ 64) (uniq : input.Nodup)
    (inside : ∀ a ∈ input, a < count) (bound : ∀ a ∈ input, route a < n) :
    ∃ b, build n count route input = some b ∧
      ∀ i, i < n → Chain count b.next (b.head i) (bucket route input i) := by
  induction input with
  | nil => exact ⟨fresh,rfl,fun _ _ => .stop⟩
  | cons a tail ih =>
    obtain ⟨free,distinct⟩ := List.nodup_cons.mp uniq
    obtain ⟨old,built,valid⟩ := ih distinct
      (fun x mem => inside x (by simp [mem])) (fun x mem => bound x (by simp [mem]))
    have good := inside a (by simp)
    have group := bound a (by simp)
    have small : a < 64 := by omega
    have idx : route a < 256 := by omega
    have fits := (valid _ group).byte
    let b : Links := ⟨fun j => if j = route a then a else old.head j,
                      fun x => if x = a then some (old.head (route a)) else old.next x⟩
    refine ⟨b,?_,?_⟩
    · have step : build n count route (a :: tail) =
          push n count route (build n count route tail) a := by
        simp [build,List.foldl_append]
      rw [step,built]
      simp [push,good,small,group,idx,fits,b]
      rfl
    · intro i hi
      have prev : Chain count b.next (old.head i) (bucket route tail i) :=
        (valid i hi).frame (a := a) (x := old.head (route a))
          (fun h => free (mem_bucket.mp h).1)
      by_cases eq : route a = i
      · subst i
        have head : b.head (route a) = a := by simp [b]
        have read : b.next a = some (old.head (route a)) := by simp [b]
        rw [head]
        simpa [bucket] using Chain.node good small read prev
      · have head : b.head i = old.head i := by simp [b,Ne.symm eq]
        rw [head]
        simpa [bucket,eq] using prev

-- Following at most count links precludes looping even if a programmer
-- changes the list construction. For the actual algorithm this bound
-- suffices, including a full 64-element chain.
def walk (count : Nat) (next : Nat → Option Nat) : Nat → Nat → Option (List Nat)
  | 0, i => if i = 64 then some [] else none
  | f+1, i =>
    if i = 64 then some []
    else if i < count ∧ i < 64 then do
      let j ← next i
      let rest ← walk count next f j
      return i :: rest
    else none

theorem Chain.walk_exact {next : Nat → Option Nat} {i : Nat}
    (h : Chain count next i input) (fuel : Nat) :
    walk count next fuel i = if input.length ≤ fuel then some input else none := by
  induction h generalizing fuel with
  | stop => cases fuel <;> simp [walk]
  | @node a b rest slot small read _ ih =>
    have ne : a ≠ 64 := by omega
    cases fuel with
    | zero => simp [walk,ne]
    | succ f =>
      simp [walk,ne,slot,small,read,ih]
      split <;> simp

def visit (n count : Nat) (b : Links) : Option (List (List Nat)) :=
  ((List.range n).filter (fun i => b.head i != 64)).mapM
    (fun i => walk count b.next count (b.head i))

private theorem Chain.nonempty {next : Nat → Option Nat} {i : Nat}
    (h : Chain count next i input) : (i != 64) = !input.isEmpty := by
  cases h with
  | stop => rfl
  | node _ small => simp [show _ ≠ 64 from Nat.ne_of_lt small]

private theorem map_checked {f : Nat → Option (List Nat)} {g : Nat → List Nat}
    {ids : List Nat} (h : ∀ i ∈ ids, f i = some (g i)) :
    ids.mapM f = some (ids.map g) := by
  induction ids with
  | nil => rfl
  | cons i is ih =>
    rw [List.mapM_cons,h i (by simp),ih (fun j hj => h j (by simp [hj]))]
    rfl

theorem readback {b : Links} (len : input.length ≤ count)
    (ok : ∀ i, i < n → Chain count b.next (b.head i) (bucket route input i)) :
    visit n count b = some (plan n route input) := by
  have same : (List.range n).filter (fun i => b.head i != 64) = touched n route input :=
    List.filter_congr fun i hi => (ok i (List.mem_range.mp hi)).nonempty
  rw [visit,same,plan]
  apply map_checked
  intro i hi
  have fit : (bucket route input i).length ≤ count := Nat.le_trans (List.length_filter_le _ _) len
  exact ((ok i (mem_touched.mp hi).1).walk_exact count).trans (if_pos fit)

-- For empty input the C function bypasses the map entirely. For a single
-- request or shard the grouping workspace is never accessed.
def native (n count : Nat) (route : Nat → Nat) : Option (List (List Nat)) :=
  if count = 0 then some []
  else if count > 64 then none
  else if count = 1 ∨ n = 1 then some [List.range count]
  else if n ≤ 256 then (build n count route (List.range count)).bind (visit n count)
  else none

theorem oversize (large : 64 < count) : native n count route = none := by
  simp [native,large,show count ≠ 0 by omega]

theorem native_plan (width : n ≤ 256) (admit : count ≤ 64)
    (bound : ∀ a, a < count → route a < n) :
    native n count route = some (plan n route (List.range count)) := by
  have slots : ∀ a ∈ List.range count, a < count := fun _ h => List.mem_range.mp h
  have valid : ∀ a ∈ List.range count, route a < n := fun a h => bound a (slots a h)
  unfold native
  split
  next zero =>
    have len := (plan_length valid).2
    rw [List.length_range,zero] at len
    rw [zero,List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)]
  next nonempty =>
    rw [if_neg (by omega : ¬ count > 64)]
    split
    next one =>
      apply congrArg some
      exact (fast_path valid (by simpa using nonempty) (by simpa using one)).symm
    next slow =>
      obtain ⟨b,ok,cert⟩ := chains width admit List.nodup_range slots valid
      rw [ok,Option.bind_some]
      exact readback (by simp) cert


-- The set of acquired locks is represented by a duplicate-free list. Empty
-- buckets take no locks. A repeated key still contributes only one lock.
theorem lock_count (n : Nat) (route : Nat → Nat) (input : List Nat) :
    (plan n route input).length = (touched n route input).length ∧
    (touched n route input).Nodup ∧
    ∀ i, i ∈ touched n route input ↔ i < n ∧ ∃ a ∈ input, route a = i := by
  refine ⟨List.length_map _,List.nodup_range.filter _,fun i => ?_⟩
  rw [mem_touched]
  constructor
  · rintro ⟨lt,nonempty⟩
    have : ∃ a, a ∈ bucket route input i := by
      cases eq : bucket route input i with
      | nil => contradiction
      | cons a xs => exact ⟨a,by simp⟩
    obtain ⟨a,mem⟩ := this
    exact ⟨lt,a,mem_bucket.mp mem⟩
  · rintro ⟨lt,a,mem,same⟩
    have h : a ∈ bucket route input i := mem_bucket.mpr ⟨mem,same⟩
    exact ⟨lt,fun empty => List.not_mem_nil (empty ▸ h)⟩

-- The released API admits only the nine powers of two through 256. Lean's
-- kernel checks this finite classification. The key remains arbitrary.
theorem mask_eq_mod (valid : CM.WidthOK n) (k : Nat) : k &&& (n-1) = k % n := by
  have classify : ∀ i : Fin 257, 0 < i.val → i.val &&& (i.val-1) = 0 →
      ∃ j : Fin 9, i.val = 2 ^ j.val := by decide +kernel
  obtain ⟨pos,le,bits⟩ := valid
  obtain ⟨j,power⟩ := classify ⟨n,by omega⟩ pos bits
  change n = 2 ^ j.val at power
  rw [power]
  exact Nat.and_two_pow_sub_one_eq_mod k _

theorem masked_plan (valid : CM.WidthOK n) (admit : count ≤ 64) (key : Nat → Nat) :
    native n count (fun a => key a &&& (n-1)) =
      some (plan n (fun a => key a % n) (List.range count)) := by
  have same : (fun a => key a &&& (n-1)) = (fun a => key a % n) := by
    funext a
    exact mask_eq_mod valid _
  rw [same]
  exact native_plan valid.2.1 admit (fun _ _ => Nat.mod_lt _ valid.1)

end Batch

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

namespace Batch
open CM Project

-- At a group boundary the logical table family is the entire shared state.
-- The result vector is private. Initially it may contain arbitrary values.
abbrev Results := Nat → Reply
def writes (es : List Letter) : List Nat :=
  (es.filter (fun x => decide (x.1 = .run))).map Prod.snd

def eventAt (d : Input) (out : Results) (id : Nat) : Kind → Event
  | .start => .invoke id (d.ops id)
  | .run => .point id (d.ops id) (out id)
  | .finish => .reply id (out id)

def events (d : Input) (out : Results) (es : List Letter) : List Event :=
  es.map fun x => eventAt d out x.2 x.1

theorem local_events (d : Input) (out : Results) (es : List Letter) (id : Nat) :
    (events d out es).filterMap (localEvent id) = (focus id es).map (eventAt d out id) := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    rcases a with ⟨k,i⟩
    by_cases same : i = id
    · subst i
      cases k <;> simp [events,eventAt,localEvent,focus] at ih ⊢ <;> exact ih
    · cases k <;> simp [events,eventAt,localEvent,focus,same,Ne.symm same] at ih ⊢ <;> exact ih

theorem points (d : Input) (out : Results) (es : List Letter) :
    (events d out es).filterMap pointOnly = (writes es).map (fun id => (d.ops id, out id)) := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    rcases a with ⟨k,i⟩
    cases k <;> simp [events,eventAt,pointOnly,writes] at ih ⊢ <;> exact ih

theorem count_writes (es : List Letter) (id : Nat) :
    (writes es).count id = (focus id es).count .run := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    rcases a with ⟨k,j⟩
    by_cases same : j = id
    · subst j
      cases k <;> simp [writes,focus,List.count_cons] at ih ⊢ <;> exact ih
    · cases k <;> simp [writes,focus,List.count_cons,same] at ih ⊢ <;> exact ih

variable {n : Nat} {d : Input} {sched : List Block}

theorem once (width : 0 < n) (ad : Admitted n d sched) :
    (writes (expand sched)).Nodup := by
  apply List.nodup_iff_count.mpr
  intro id
  rw [count_writes]
  obtain ⟨tail,all⟩ := focus_prefix width ad id
  have e := congrArg (List.count Kind.run) all
  rw [List.count_append] at e
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e)

theorem legal (width : 0 < n) (ad : Admitted n d sched) (out : Results) (id : Nat) :
    Legal id ((events d out (expand sched)).filterMap (localEvent id)) := by
  rw [local_events]
  have p := List.prefix_iff_eq_take.mp (focus_prefix width ad id)
  generalize (focus id (expand sched)).length = l at p
  rw [p]
  match l with
  | 0 => exact .absent
  | 1 => exact .pending _
  | 2 => exact .decided _ _
  | m+3 => rw [List.take_of_length_le (by simp)]; exact .finished _ _

theorem returned {b i : Nat} (width : 0 < n) (done : Complete n d sched b)
    (hi : i < d.size b) (out : Results) :
    let id := addr b i
    (writes (expand sched)).count id = 1 ∧
    (events d out (expand sched)).filterMap (localEvent id) =
      [.invoke id (d.ops id),.point id (d.ops id) (out id),.reply id (out id)] := by
  dsimp only
  rw [count_writes,local_events,complete_slot width done hi]
  exact ⟨rfl,rfl⟩

-- The only data transition evaluates an extracted M9 worker. It changes
-- one shard and scatters one reply directly into the original slot.
inductive Run (n : Nat) (d : Input) (p : Nat → Permit) (seed : Results) :
    List Nat → Tables → Results → Prop where
  | start : Run n d p seed [] (fun _ => Obj.empty) seed
  | step {ids : List Nat} {s : Tables} {out : Results} (id : Nat) (r : Reply) (o : Obj)
      (prior : Run n d p seed ids s out)
      (body : Exec (s (index n (d.ops id))) (d.ops id) (p id) r o) :
      Run n d p seed (ids ++ [id]) (CM.set s (index n (d.ops id)) o) (CM.set out id r)

variable {p : Nat → Permit} {seed out : Results} {ids : List Nat} {s : Tables}

theorem good (hist : Run n d p seed ids s out) (i : Nat) : Good (s i) := by
  induction hist generalizing i with
  | start => exact empty_good
  | step id r o prior body ih =>
    unfold CM.set
    split
    · exact (refines (ih _) (d.valid id) body).1
    · exact ih _

theorem extend (hist : Run n d p seed ids s out) (rest : List Nat) :
    ∃ t answers, Run n d p seed (ids ++ rest) t answers := by
  induction rest generalizing ids s out with
  | nil => exact ⟨_,_,by simpa using hist⟩
  | cons id rest ih =>
    obtain ⟨r,o,body⟩ := exists_exec (good hist (index n (d.ops id))) (d.valid id) (p id)
    simpa using ih (hist.step id r o body)

theorem executable (n : Nat) (d : Input) (p : Nat → Permit) (seed : Results) (ids : List Nat) :
    ∃ s out, Run n d p seed ids s out := extend .start ids

theorem untouched (hist : Run n d p seed ids s out) {j : Nat} (skip : j ∉ ids) :
    out j = seed j := by
  induction hist with
  | start => rfl
  | step id r o prior body ih =>
    simp only [List.mem_append,List.mem_singleton,not_or] at skip
    simp [CM.set,skip.2,ih skip.1]
private theorem global_effect {b : Tables} {op : Op} {r : Reply} {o : Obj}
    (action : Spec (view (b (index n op))) op r (view o)) :
    Spec (contents n b) op r (contents n (CM.set b (index n op) o)) := by
  have readOnly (same : view o = view (b (index n op))) :
      contents n (CM.set b (index n op) o) = contents n b := by
    funext x
    unfold contents CM.set
    split
    next h => rw [same,h]
    next => rfl
  generalize h : view o = m at action
  cases action with
  | hit seen => rw [readOnly h]; exact .hit seen
  | miss seen => rw [readOnly h]; exact .miss seen
  | failed => rw [readOnly h]; exact .failed
  | @write k v nz =>
    have update : contents n (CM.set b (index n (.put k v)) o) =
        fun x => if x = k then some v else contents n b x := by
      funext x
      by_cases same : x % n = k % n
      · simp only [contents,CM.set,index,Op.key,same,if_true,h]
      · have ne : x ≠ k := by intro eq; exact same (congrArg (· % n) eq)
        simp [contents,CM.set,index,Op.key,same,ne]
    rw [update]
    exact .write nz

-- Later writes cannot change an earlier reply. Therefore even the final
-- result vector explains every earlier point, including repeated keys.
theorem serial (hist : Run n d p seed ids s out) (uniq : ids.Nodup) :
    Serial (ids.map (fun id => (d.ops id,out id))) (contents n s) := by
  induction hist with
  | start => exact .empty
  | @step ids s out id r o earlier body ih =>
    obtain ⟨before,_,sep⟩ := List.nodup_append.mp uniq
    have agree : ids.map (fun j => (d.ops j,CM.set out id r j)) =
        ids.map (fun j => (d.ops j,out j)) :=
      List.map_congr_left (fun j hj => by simp [CM.set,sep j hj id (by simp)])
    rw [List.map_append,agree,List.map_singleton]
    simp only [CM.set,if_true]
    exact .next (ih before) (global_effect (refines (good earlier _) (d.valid id) body).2)

theorem linear (width : 0 < n) (ad : Admitted n d sched)
    (hist : Run n d p seed (writes (expand sched)) s out) :
    Linearizable ((events d out (expand sched)).filterMap visible) (contents n s) := by
  refine ⟨_,rfl,legal width ad out,?_⟩
  rw [points]
  exact serial hist (once width ad)

end Batch

namespace Batch
open CM Project

variable {n : Nat} {d : Input} {p : Nat → Permit} {seed out : Results}
  {ids : List Nat} {s : Tables} {sched : List Block}

-- This property is about the result at its original buffer location. In
-- particular an earlier get cannot be replaced by the last get of the key.
theorem slot_run (hist : Run n d p seed ids s out) {id : Nat} (mem : id ∈ ids) :
    ∃ old new, Good old ∧ Good new ∧ Exec old (d.ops id) (p id) (out id) new ∧
      Spec (view old) (d.ops id) (out id) (view new) := by
  induction hist with
  | start => contradiction
  | step j r o prior body ih =>
    by_cases same : id = j
    · subst j
      have h := good prior (index n (d.ops id))
      obtain ⟨ok,post⟩ := refines h (d.valid id) body
      simp only [CM.set,if_true]
      exact ⟨_,o,h,ok,body,post⟩
    · simp only [CM.set,if_neg same]
      exact ih (by simpa [same] using mem)

theorem write_denied (hist : Run n d p seed ids s out) {id k v : Nat} (mem : id ∈ ids)
    (op : d.ops id = .put k v) (denied : out id = .put false) :
    ∃ old new, Good old ∧ Exec old (.put k v) (p id) (.put false) new ∧
      (k = 0 ∨ (NeedsGrowth old k ∧
        (old.f_cap > 1152921504606846975 ∨ p id 0 = false ∨ p id 1 = false))) ∧
      (new = old ∨ new = rollback old) := by
  obtain ⟨old,new,h,_,e,_⟩ := slot_run hist mem
  have valid := d.valid id
  rw [op,denied] at e
  rw [op] at valid
  exact ⟨old,new,h,e,put_failure h valid e⟩

-- The count of completed slots includes individual denials, since a failed
-- insert still produced a reply. No request causes a batch-wide early exit.
theorem all_results (width : 0 < n) (hist : Run n d p seed (writes (expand sched)) s out)
    {b i : Nat} (done : Complete n d sched b) (inside : i < d.size b) :
    let id := addr b i
    (writes (expand sched)).count id = 1 ∧
      ∃ old new, Good old ∧ Good new ∧ Exec old (d.ops id) (p id) (out id) new ∧
        Spec (view old) (d.ops id) (out id) (view new) := by
  have one := (returned width done inside out).1
  refine ⟨one,slot_run hist ?_⟩
  exact List.count_pos_iff.mp (by rw [one]; decide)

def Quiescent (n : Nat) (d : Input) (sched : List Block) : Prop :=
  ∀ a ∈ sched, Complete n d sched a.batch

-- No client can access a retired handle. The external owner must stop
-- admissions and wait for all calls before invoking this final transition.
def closeState (s : Tables) : State := ⟨s,fun _ => .idle⟩
def Retire (n : Nat) (d : Input) (sched : List Block) (s after : Tables) : Prop :=
  Quiescent n d sched ∧ Close n (closeState s) after

theorem retirement (hist : Run n d p seed (writes (expand sched)) s out) :
    (Quiescent n d sched → ∃ after, Retire n d sched s after) ∧
    ∀ after, Retire n d sched s after → DrainedMap n (closeState s) after := by
  have h : Safe n (closeState s) :=
    ⟨good hist,fun _ => True.intro,fun _ _ _ impossible => False.elim impossible⟩
  refine ⟨?_,fun _ retired => drains h retired.2⟩
  intro done
  obtain ⟨after,closed⟩ := can_close h (fun _ => True.intro)
  exact ⟨after,done,closed⟩

-- Group assembly, scheduler, extracted workers and returned slots in one claim.
def Certificate : Prop :=
  ∀ (n : Nat) (d : Input), WidthOK n →
    (∀ b, native n (d.size b) (fun i => (d.ops (addr b i)).key &&& (n-1)) = some (groups n d b) ∧
      (groups n d b).flatten.Perm (slots d b) ∧
      (∀ j, bucket (routeOf n d b) (groups n d b).flatten j =
        bucket (routeOf n d b) (slots d b) j) ∧
      (groups n d b).length = (touched n (routeOf n d b) (slots d b)).length ∧
      (groups n d b).length ≤ n ∧ (groups n d b).length ≤ d.size b) ∧
    ∀ (sched : List Block) (p : Nat → Permit) (seed : Results), Admitted n d sched →
      let ids := writes (expand sched)
      ids.Nodup ∧ (∃ s out, Run n d p seed ids s out) ∧
      ∀ s out, Run n d p seed ids s out →
        (∀ i, Good (s i)) ∧
        Linearizable ((events d out (expand sched)).filterMap visible) (contents n s) ∧
        (∀ j, j ∉ ids → out j = seed j) ∧
        (∀ b i, Complete n d sched b → i < d.size b →
          let id := addr b i
          ids.count id = 1 ∧
            ∃ old new, Good old ∧ Good new ∧ Exec old (d.ops id) (p id) (out id) new ∧
              Spec (view old) (d.ops id) (out id) (view new)) ∧
        (Quiescent n d sched → ∃ after, Retire n d sched s after) ∧
        ∀ after, Retire n d sched s after → DrainedMap n (closeState s) after

theorem verified : Certificate := by
  intro n d width
  refine ⟨?_,?_⟩
  · intro b
    have lens := plan_length (n:=n) (input:=slots d b) (route:=routeOf n d b)
      (fun i _ => routed width.1 _)
    exact ⟨masked_plan width (d.fits b) (fun i => (d.ops (addr b i)).key),perm width.1 d b,
      stable width.1 d b,(lock_count _ _ _).1,lens.1,by simpa [slots] using lens.2⟩
  · intro sched p seed ad
    refine ⟨once width.1 ad,executable _ _ _ _ _,?_⟩
    intro s out hist
    exact ⟨good hist,linear width.1 ad hist,fun _ miss => untouched hist miss,
      fun _ _ done inside => all_results width.1 hist done inside,retirement hist⟩

end Batch

namespace Batch
open CM Project

-- Fix the allocation choices for each logical request. Delays or reordering
-- of actions on *different* shards do not affect any result buffer.
def target (n : Nat) (d : Input) (i : Nat) := index n (d.ops i)

inductive Cross (n : Nat) (d : Input) : List Nat → List Nat → Prop where
  | unchanged (xs) : Cross n d xs xs
  | adjacent (xs : List Nat) (i j : Nat) (different : target n d i ≠ target n d j) :
      Cross n d ((xs ++ [i]) ++ [j]) ((xs ++ [j]) ++ [i])
  | snoc {xs ys} (earlier : Cross n d xs ys) (i : Nat) :
      Cross n d (xs ++ [i]) (ys ++ [i])
  | trans {xs ys zs} (a : Cross n d xs ys) (b : Cross n d ys zs) :
      Cross n d xs zs

variable {n : Nat} {d : Input} {p : Nat → Permit} {seed out : Results}
  {ids rest : List Nat} {s : Tables}

private theorem peel {j : Nat} (hist : Run n d p seed (ids ++ [j]) s out) :
    ∃ before replies r o, Run n d p seed ids before replies ∧
      Exec (before (target n d j)) (d.ops j) (p j) r o ∧
      s = CM.set before (target n d j) o ∧ out = CM.set replies j r := by
  generalize eq : ids ++ [j] = xs at hist
  cases hist with
  | start => simp at eq
  | @step more st vals k r o prior body =>
    obtain ⟨same,last⟩ := List.append_inj eq (by simpa using congrArg List.length eq)
    have := List.singleton_inj.mp last
    subst k
    subst more
    exact ⟨st,vals,r,o,prior,body,rfl,rfl⟩

private theorem swap_set {α : Type} (a : Nat → α) {i j : Nat} (x y : α) (ne : i ≠ j) :
    CM.set (CM.set a i x) j y = CM.set (CM.set a j y) i x := by
  funext k
  by_cases same : k = i
  · simp [CM.set,same,ne]
  · simp [CM.set,same]

theorem reorder (cross : Cross n d ids rest) (hist : Run n d p seed ids s out) :
    Run n d p seed rest s out := by
  induction cross generalizing s out with
  | unchanged => exact hist
  | trans _ _ ih1 ih2 => exact ih2 (ih1 hist)
  | snoc _ j ih =>
    obtain ⟨_,_,r,o,prev,body,rfl,rfl⟩ := peel hist
    exact (ih prev).step j r o body
  | adjacent xs i j diff =>
    obtain ⟨_,_,w,b,mid,right,rfl,rfl⟩ := peel hist
    obtain ⟨t,out,r,a,prior,left,rfl,rfl⟩ := peel mid
    have ne : i ≠ j := by intro eq; exact diff (congrArg (target n d) eq)
    rw [swap_set _ _ _ diff,swap_set _ _ _ ne]
    have right' : Exec (t (target n d j)) (d.ops j) (p j) w b := by
      simpa only [CM.set,if_neg (Ne.symm diff)] using right
    have second := prior.step j w b right'
    apply second.step i r a
    change Exec (CM.set t (target n d j) b (target n d i)) _ _ _ _
    simpa only [CM.set,if_neg diff] using left

theorem interleaved {sched : List Block} (width : 0 < n) (ad : Admitted n d sched)
    (cross : Cross n d ids (writes (expand sched))) (hist : Run n d p seed ids s out) :
    Linearizable ((events d out (expand sched)).filterMap visible) (contents n s) :=
  linear width ad (reorder cross hist)
end Batch

#print axioms Batch.mem_bucket
#print axioms Batch.mem_touched
#print axioms Batch.plan_member
#print axioms Batch.plan_sorted
#print axioms Batch.plan_stable
#print axioms Batch.plan_perm
#print axioms Batch.plan_length
#print axioms Batch.fast_lock
#print axioms Batch.fast_path
#print axioms Batch.chains
#print axioms Batch.Chain.walk_exact
#print axioms Batch.readback
#print axioms Batch.oversize
#print axioms Batch.native_plan
#print axioms Batch.lock_count
#print axioms Batch.mask_eq_mod
#print axioms Batch.masked_plan
#print axioms Batch.addr_ok
#print axioms Batch.addr_batch
#print axioms Batch.addr_slot
#print axioms Batch.perm
#print axioms Batch.stable
#print axioms Batch.script_ok
#print axioms Batch.block_ok
#print axioms Batch.full_focus
#print axioms Batch.focus_prefix
#print axioms Batch.complete_slot
#print axioms Batch.local_events
#print axioms Batch.points
#print axioms Batch.count_writes
#print axioms Batch.once
#print axioms Batch.legal
#print axioms Batch.returned
#print axioms Batch.good
#print axioms Batch.extend
#print axioms Batch.executable
#print axioms Batch.untouched
#print axioms Batch.serial
#print axioms Batch.linear
#print axioms Batch.slot_run
#print axioms Batch.write_denied
#print axioms Batch.all_results
#print axioms Batch.retirement
#print axioms Batch.verified
#print axioms Batch.reorder
#print axioms Batch.interleaved
