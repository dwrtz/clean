-- Append to the M11 serial oracle (tests/Witness.lean before its audits).
-- Histories and proposed orders enter as integer data. No search code runs
-- here. In particular this checker does not import the Python grouping code.
namespace CM.BatchWitness
open CM.Witness

structure Call where
  start : Nat
  stop : Nat
  items : Log

abbrev Tag := Nat × Nat

-- Build a group's commands by scanning the submitted requests in their
-- original order. Each result stays paired with its request throughout.
def shard (width : Nat) (c : Call) (i : Nat) : Log :=
  c.items.filter (fun pair => index width pair.1 == i)

def tags (width : Nat) (calls : List Call) : List Tag :=
  calls.zipIdx.flatMap fun (c,j) =>
    ((List.range width).filter fun i => !(shard width c i).isEmpty).map (fun i => (j,i))

structure Group where
  tag : Tag
  start : Nat
  stop : Nat
  items : Log

def selectGroup (width : Nat) (calls : List Call) (id : Tag) : Option Group := do
  let c ← calls[id.1]?
  return ⟨id,c.start,c.stop,shard width c id.2⟩

-- An earlier group must start before a later group ends. Two groups from
-- one batch are required to appear in strictly increasing shard order.
abbrev Earlier (a b : Group) : Prop :=
  a.start < b.stop ∧ (a.tag.1 = b.tag.1 → a.tag.2 < b.tag.2)

def checkOrder (width : Nat) (calls : List Call) (order : List Tag) : Option View :=
  if order.Perm (tags width calls) ∧ order.Nodup then
    match order.mapM (selectGroup width calls) with
    | none => none
    | some groups =>
      if groups.Pairwise Earlier ∧
          (groups.flatMap Group.items).Perm (calls.flatMap Call.items) then
        play (fun _ => none) (groups.flatMap Group.items)
      else none
  else none

-- The serial explanation runs on an initially empty map. It contains
-- every observed operation exactly once, with all replies unchanged.
theorem certified {width : Nat} {calls : List Call} {order : List Tag} {m : View}
    (accepted : checkOrder width calls order = some m) :
    order.Perm (tags width calls) ∧ order.Nodup ∧
    ∃ groups : List Group, order.mapM (selectGroup width calls) = some groups ∧
      groups.Pairwise Earlier ∧
      (groups.flatMap Group.items).Perm (calls.flatMap Call.items) ∧
      Serial (groups.flatMap Group.items) m := by
  unfold checkOrder at accepted
  split at accepted
  next perm =>
    split at accepted
    next => contradiction
    next groups picked =>
      split at accepted
      next ok =>
        exact ⟨perm.1,perm.2,groups,picked,ok.1,ok.2,
               by simpa using serial Serial.empty accepted⟩
      next => contradiction
  next => contradiction

-- A structural explanation for history 3. If whole batches were atomic,
-- no state at a batch boundary could have value 1311 on key 1 while
-- key 2 is absent. The only writer of that value also inserts key 2.
private def writer : Log :=
  [(.put 2 1310,.put true),(.put 1 1311,.put true),(.get 2 1312,.get true 1310),
   (.put 5 1313,.put true),(.get 1 1314,.get true 1311)]

private def reader : Log :=
  [(.get 1 1300,.get true 1311),(.put 5 1301,.put true),(.get 1 1302,.get true 1311),
   (.get 2 1303,.get false 1303),(.get 5 1304,.get true 1301)]

private abbrev Plain (l : Log) := ∀ p ∈ l, p.1 ≠ Op.put 1 1311

abbrev splitObserved (calls : List Call) : Prop :=
  reader ∈ calls.map Call.items ∧
  ∀ l ∈ calls.map Call.items, l = writer ∨ Plain l

def splitCheck (calls : List Call) : Bool :=
  decide (reader ∈ calls.map Call.items ∧ ∀ l ∈ calls.map Call.items, l = writer ∨ Plain l)

private inductive Walk : View → Log → View → Prop where
  | nil (m : View) : Walk m [] m
  | cons {m n t : View} {op r l} (s : Spec m op r n) (w : Walk n l t) :
      Walk m ((op,r)::l) t

private theorem push {m n t : View} {l : Log} {op r}
    (w : Walk m l n) (step : Spec n op r t) : Walk m (l ++ [(op,r)]) t := by
  induction w with
  | nil => exact .cons step (.nil _)
  | cons s _ ih => exact .cons s (ih step)

private theorem forward {l : Log} {m : View} (s : Serial l m) :
    Walk (fun _ => none) l m := by
  induction s with
  | empty => exact .nil _
  | next _ step ih => exact push ih step

private theorem split_walk {m t : View} {l r : Log} (w : Walk m (l ++ r) t) :
    ∃ n, Walk m l n ∧ Walk n r t := by
  induction l generalizing m with
  | nil => exact ⟨_,.nil _,w⟩
  | cons hd tl ih =>
    cases w with
    | cons s tail =>
      obtain ⟨_,a,b⟩ := ih tail
      exact ⟨_,.cons s a,b⟩

private def Paired (m : View) := m 1 = some 1311 → m 2 ≠ none

private theorem plain_safe {m t : View} {l : Log}
    (w : Walk m l t) (ok : Paired m) (p : Plain l) : Paired t := by
  induction w with
  | nil => exact ok
  | @cons m n t op r l s _ ih =>
    apply ih _ (fun q mem => p q (List.mem_cons_of_mem _ mem))
    have ne := p (op,r) (by simp)
    cases s with
    | @write k v nz =>
      intro seen absent
      by_cases same : k = 1
      · subst k
        simp at seen
        exact ne (by rw [seen])
      apply ok (by simpa [Ne.symm same] using seen)
      by_cases two : k = 2
      · simp [two] at absent
      · simpa [Ne.symm two] using absent
    | _ => exact ok

private theorem writer_safe {m t : View} (w : Walk m writer t) : Paired t := by
  cases w with
  | cons a rest =>
    cases a
    cases rest with
    | cons b tail =>
      cases b
      exact plain_safe tail (by simp [Paired]) (by decide)

private theorem reader_impossible {m t : View} (w : Walk m reader t)
    (ok : Paired m) : False := by
  cases w with
  | cons a rest =>
    cases a with
    | hit seen =>
      cases rest with
      | cons b more =>
        cases b
        cases more with
        | cons c last =>
          cases c
          cases last with
          | cons d _ =>
            cases d with
            | miss absent => exact ok seen (by simpa using absent)

private theorem no_order {m t : View} {ls : List Log} (w : Walk m ls.flatten t)
    (ok : Paired m) (seen : reader ∈ ls) (allowed : ∀ l ∈ ls, l = writer ∨ Plain l) :
    False := by
  induction ls generalizing m with
  | nil => simp at seen
  | cons h tl ih =>
    obtain ⟨n,head,tail⟩ := split_walk (l := h) (r := tl.flatten) w
    rcases List.mem_cons.mp seen with eq|mem
    · subst h; exact reader_impossible head ok
    apply ih tail _ mem (fun l h' => allowed l (List.mem_cons_of_mem _ h'))
    rcases allowed h (by simp) with eq|plain
    · rw [eq] at head; exact writer_safe head
    · exact plain_safe head ok plain

theorem non_atomic {calls : List Call} (witness : splitCheck calls = true)
    {order : List Call} (perm : order.Perm calls) (m : View) :
    ¬ Serial (order.flatMap Call.items) m := by
  have h : splitObserved calls := of_decide_eq_true witness
  intro s
  exact no_order (ls := order.map Call.items) (forward s) (by simp [Paired])
    ((perm.map Call.items).mem_iff.mpr h.1) (fun _ mem => h.2 _ ((perm.map Call.items).mem_iff.mp mem))

def decodeItem (input : Array Nat) (j : Nat) : Option (Op × Reply) := do
  let put ← input[j]?
  let k ← input[j+1]?
  let value ← input[j+2]?
  let ok ← input[j+3]?
  let out ← input[j+4]?
  guard (put ≤ 1 ∧ ok ≤ 1 ∧ k ≤ CL.maxWord ∧ value ≤ CL.maxWord ∧ out ≤ CL.maxWord)
  if put == 1 then
    guard (out = value)
    return (.put k value,.put (ok == 1))
  else
    return (.get k value,.get (ok == 1) out)

def decodeCall (input : Array Nat) (j : Nat) : Option Call := do
  let i := 2 + 27*j
  let start ← input[i]?
  let stop ← input[i+1]?
  guard (start < stop)
  if j = 6 then
    guard (start = 12 ∧ stop = 13)
  else if j%2 = 1 then
    let prior ← input[i-26]?
    guard (prior < start)
  let data ← (List.range (if j = 6 then 3 else 5)).mapM
    (fun k => decodeItem input (i+2+k*5))
  return ⟨start,stop,data⟩

def decodeTag (input : Array Nat) (j : Nat) : Option Tag := do
  let a ← input[181+2*j]?
  let i ← input[182+2*j]?
  return (a,i)

def decodeTrace (input : Array Nat) : Option (Nat × List Call × List Tag) := do
  -- Seed and width, six 27-word calls, one 17-word final batch, then pairs.
  guard (181 ≤ input.size ∧ (input.size - 181)%2 = 0)
  let seed ← input[0]?
  let width ← input[1]?
  guard (seed < 128 ∧ width = 2 ^ (seed%4))
  let calls ← (List.range 7).mapM (decodeCall input)
  if seed = 3 then guard (splitCheck calls)
  guard ((calls.flatMap (fun c => [c.start,c.stop])).Perm (List.range 14))
  let order ← (List.range ((input.size-181)/2)).mapM (decodeTag input)
  return (width,calls,order)

def verify (input : Array Nat) : Option View := do
  let (width,calls,order) ← decodeTrace input
  checkOrder width calls order

end CM.BatchWitness

#print axioms CM.Witness.sound
#print axioms CM.Witness.serial
#print axioms CM.BatchWitness.certified
#print axioms CM.BatchWitness.non_atomic

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let result := do
      let fields ← (line.trim.splitOn " ").mapM String.toNat?
      CM.BatchWitness.verify fields.toArray
    IO.println (if result.isSome then "MATCH" else "REJECT")
