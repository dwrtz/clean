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
