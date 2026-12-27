namespace Dispatch
open CM Project

-- Per-owner ordinals distinguish requests even if keys, values and timestamps
-- coincide. "seen" counts arrivals and "head" counts slots already issued.
structure Stream where
  born : Nat → Nat
  op : Nat → Op
  valid : ∀ i, (op i).valid

structure Slice where
  bid : Nat
  first : Nat
  len : Nat

def ordinals (s : Slice) := (List.range s.len).map (fun i => s.first + i)

def amount (p : Policy) (a : Stream) (seen head now : Nat) (closing : Bool) :=
  (decidePoll p (seen - head) (a.born head) now closing).take

-- A zero-take poll is a stuttering step. It cannot advance the cursor,
-- create a call, or modify the birth timestamp at the head.
inductive Trace (p : Policy) (a : Stream) : Nat → Nat → List Slice → Prop
  | start : Trace p a 0 0 []
  | arrive {seen head xs more} (prev : Trace p a seen head xs) (grown : seen ≤ more) :
      Trace p a more head xs
  | send {seen head xs now closing bid}
      (prev : Trace p a seen head xs)
      (fresh : ∀ s ∈ xs, s.bid ≠ bid)
      (time : now ≤ maxTime)
      (arrived : ∀ j, j < seen → a.born j ≤ now)
      (pos : 0 < amount p a seen head now closing) :
      Trace p a seen (head + amount p a seen head now closing)
        (xs ++ [⟨bid,head,amount p a seen head now closing⟩])

variable {p : Policy} {a : Stream} {seen head : Nat} {xs : List Slice}

theorem partition (t : Trace p a seen head xs) :
    head ≤ seen ∧ xs.flatMap ordinals = List.range head ∧
    ∀ s ∈ xs, 0 < s.len ∧ s.len ≤ 64 ∧ s.first + s.len ≤ head := by
  induction t with
  | start => simp
  | arrive _ grown ih => exact ⟨Nat.le_trans ih.1 grown,ih.2⟩
  | @send seen head xs now closing bid _ _ _ _ pos ih =>
    have b : amount p a seen head now closing ≤ seen - head ∧
        amount p a seen head now closing ≤ 64 := take_le _ _ _ _ _
    have h := ih.1
    refine ⟨by omega,?_,?_⟩
    · rw [List.flatMap_append,ih.2.1,List.range_add]
      simp [ordinals]
    · intro s mem
      rcases List.mem_append.mp mem with old|last
      · obtain ⟨one,fit,done⟩ := ih.2.2 s old
        exact ⟨one,fit,by omega⟩
      · have e := List.mem_singleton.mp last
        subst s
        exact ⟨pos,b.2,Nat.le_refl _⟩

theorem prefix_once (t : Trace p a seen head xs) (j : Nat) :
    (xs.flatMap ordinals).count j = if j < head then 1 else 0 := by
  rw [(partition t).2.1]
  by_cases h : j < head
  · rw [if_pos h]
    have lo := List.count_pos_iff.mpr (List.mem_range.mpr h)
    have hi := List.nodup_iff_count.mp (List.nodup_range (n:=head)) j
    omega
  · rw [if_neg h]
    exact List.count_eq_zero_of_not_mem (by simpa using h)

theorem locate (t : Trace p a seen head xs) {j : Nat} (done : j < head) :
    ∃ s ∈ xs, ∃ i < s.len, j = s.first + i := by
  have m := List.mem_range.mpr done
  rw [← (partition t).2.1] at m
  obtain ⟨s,hs,hi⟩ := List.mem_flatMap.mp m
  obtain ⟨i,mem,eq⟩ := List.mem_map.mp hi
  exact ⟨s,hs,i,List.mem_range.mp mem,eq.symm⟩

private theorem fresh_id (items : List Slice) : ∃ b, ∀ s ∈ items, s.bid ≠ b := by
  suffices ∃ b, ∀ s ∈ items, s.bid < b by
    obtain ⟨b,h⟩ := this
    exact ⟨b,fun s hs => Nat.ne_of_lt (h s hs)⟩
  induction items with
  | nil => exact ⟨0,by simp⟩
  | cons s tail ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨b+s.bid+1,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with same|old
    · subst z; omega
    · have := h z old; omega

-- Stop admissions. At a fixed observation time all pending arrivals are
-- ready. The bound counts successful calls, independent of their durations.
theorem finish {head : Nat} {xs : List Slice} (t : Trace p a seen head xs) (v : Valid p) (now : Nat)
    (time : now ≤ maxTime) (arrived : ∀ j, j < seen → a.born j ≤ now) :
    ∃ extra, Trace p a seen seen (xs ++ extra) ∧ extra.length ≤ seen - head := by
  have h := (partition t).1
  by_cases same : head = seen
  · subst head
    exact ⟨[],by simpa using t,by simp⟩
  have short := drain_progress v (ready:=seen-head) (by omega) (arrived head (by omega)) time
  let len := amount p a seen head now true
  have shrink : seen - head - len < seen - head := short.2.1
  obtain ⟨b,fresh⟩ := fresh_id xs
  have step := Trace.send (closing:=true) t fresh time arrived (show 0 < len by omega)
  obtain ⟨rest,final,small⟩ := finish step v now time arrived
  change rest.length ≤ seen - (head + len) at small
  refine ⟨⟨b,head,len⟩ :: rest,by simpa [len] using final,?_⟩
  rw [List.length_cons]
  omega
termination_by seen - head
decreasing_by
  change seen - (head + len) < seen - head
  omega

-- Other owners may populate unrelated batch IDs in the shared input.
def Linked (a : Stream) (xs : List Slice) (d : Batch.Input) : Prop :=
  ∀ s ∈ xs, d.size s.bid = s.len ∧
    ∀ i < s.len, d.ops (Batch.addr s.bid i) = a.op (s.first + i)

theorem link_exists (t : Trace p a seen head xs) : ∃ d, Linked a xs d := by
  induction t with
  | start => exact ⟨⟨fun _ => 0,a.op,fun _ => by simp,a.valid⟩,by simp [Linked]⟩
  | arrive _ _ ih => exact ih
  | @send seen head xs now closing bid _ fresh _ _ _ ih =>
    obtain ⟨d,old⟩ := ih
    let k := amount p a seen head now closing
    have fit : k ≤ 64 := (take_le p (seen-head) (a.born head) now closing).2
    let next : Batch.Input :=
      { size := fun b => if b = bid then k else d.size b
        ops := fun id => if id / 64 = bid then a.op (head + id % 64) else d.ops id
        fits := by intro b; split; exact fit; exact d.fits b
        valid := by intro id; split; apply a.valid; apply d.valid }
    refine ⟨next,?_⟩
    intro s mem
    rcases List.mem_append.mp mem with prev|last
    · have diff := fresh s prev
      simp only [next,Batch.addr_batch,if_neg diff]
      exact old s prev
    · have e := List.mem_singleton.mp last
      subst s
      refine ⟨by simp [next,k],?_⟩
      intro i hi
      have bound : i < k := hi
      simp [next,Batch.addr_batch,Batch.addr_slot,Nat.mod_eq_of_lt (show i < 64 by omega)]

end Dispatch
