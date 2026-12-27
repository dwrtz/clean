namespace Dispatch
open CM Project Batch

variable {p : Policy} {a : Stream} {seen head n : Nat} {xs : List Slice}
  {d : Input} {sched : List Block} {permits : Nat → Permit}
  {seed out : Results} {tables : Tables}

-- A constructive schedule witnesses that the bridge to M12 is inhabited.
-- Soundness below permits arbitrary admitted interleavings with other calls.
def sequential (n : Nat) (d : Input) (xs : List Slice) :=
  xs.flatMap fun s => script n d s.bid

private theorem filter_script (n : Nat) (d : Input) (b k : Nat) :
    (script n d b).filter (fun z => z.batch == k) =
    if b = k then script n d b else [] := by
  split
  · apply List.filter_eq_self.mpr
    simp [script]; grind
  · apply List.filter_eq_nil_iff.mpr
    simp [script]; grind

theorem sequential_projection (t : Trace p a seen head xs) (n : Nat) (d : Input) (k : Nat) :
    let items := (sequential n d xs).filter (fun z => z.batch == k)
    ((∃ s ∈ xs, s.bid = k) → items = script n d k) ∧
    ((∀ s ∈ xs, s.bid ≠ k) → items = []) := by
  induction t with
  | start => simp [sequential]
  | arrive _ _ ih => exact ih
  | @send seen head xs now closing bid _ fresh _ _ _ ih =>
    simp only [sequential,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.filter_append,filter_script] at ih ⊢
    by_cases same : bid = k
    · subst k
      rw [if_pos rfl,ih.2 fresh]
      rw [List.nil_append]
      refine ⟨fun _ => rfl,?_⟩
      intro absent
      exact (absent ⟨bid,head,amount p a seen head now closing⟩ (by simp) rfl).elim
    · rw [if_neg same,List.append_nil]
      constructor
      · rintro ⟨s,m,e⟩
        rcases List.mem_append.mp m with old|last
        · exact ih.1 ⟨s,old,e⟩
        · rw [List.mem_singleton.mp last] at e
          exact (same e).elim
      · intro absent
        exact ih.2 (fun s hs => absent s (List.mem_append_left _ hs))

theorem realizable (t : Trace p a seen head xs) (n : Nat) :
    ∃ d, Linked a xs d ∧ Admitted n d (sequential n d xs) ∧
    ∀ s ∈ xs, Complete n d (sequential n d xs) s.bid := by
  obtain ⟨d,ok⟩ := link_exists t
  refine ⟨d,ok,?_,fun s mem => (sequential_projection t n d s.bid).1 ⟨s,mem,rfl⟩⟩
  intro k
  have h := sequential_projection t n d k
  by_cases present : ∃ s ∈ xs, s.bid = k
  · rw [h.1 present]; exact List.prefix_refl _
  · rw [h.2 (fun s hs same => present ⟨s,hs,same⟩)]; exact List.nil_prefix

def ResultsMatch (a : Stream) (head : Nat) (xs : List Slice)
    (sched : List Block) (permits : Nat → Permit) (out : Results) : Prop :=
  ∀ j < head, ∃ s ∈ xs, ∃ i < s.len, j = s.first + i ∧
    let id := addr s.bid i
    (writes (expand sched)).count id = 1 ∧
    ∃ old new, Good old ∧ Good new ∧ Exec old (a.op j) (permits id) (out id) new ∧
      Spec (view old) (a.op j) (out id) (view new)

theorem replies (t : Trace p a seen head xs) (wire : Linked a xs d)
    (width : 0 < n) (done : ∀ s ∈ xs, Complete n d sched s.bid)
    (hist : Run n d permits seed (writes (expand sched)) tables out) :
    ResultsMatch a head xs sched permits out := by
  intro j applied
  obtain ⟨s,mem,i,inside,eq⟩ := locate t applied
  obtain ⟨size,op⟩ := wire s mem
  have item := all_results width hist (done s mem) (i:=i) (by rwa [size])
  dsimp only at item
  rw [op i inside,← eq] at item
  exact ⟨s,mem,i,inside,eq,item⟩

theorem verified (t : Trace p a seen head xs) (width : WidthOK n)
    (wire : Linked a xs d) (ad : Admitted n d sched)
    (done : ∀ s ∈ xs, Complete n d sched s.bid)
    (permits : Nat → Permit) (seed : Results) :
    let ids := writes (expand sched)
    head ≤ seen ∧ xs.flatMap ordinals = List.range head ∧
    (∃ s out, Run n d permits seed ids s out) ∧
    ∀ s out, Run n d permits seed ids s out →
      Linearizable ((events d out (expand sched)).filterMap visible) (contents n s) ∧
      ResultsMatch a head xs sched permits out ∧
      (∀ j, j ∉ ids → out j = seed j) ∧
      (Quiescent n d sched → ∃ after, Retire n d sched s after ∧ DrainedMap n (closeState s) after) := by
  obtain ⟨_,runs,sound⟩ := (Batch.verified n d width).2 sched permits seed ad
  refine ⟨(partition t).1,(partition t).2.1,runs,?_⟩
  intro s answers hist
  obtain ⟨_,linearized,unchanged,_,can,drained⟩ := sound s answers hist
  refine ⟨linearized,replies t wire width.1 done hist,unchanged,?_⟩
  intro quiet
  obtain ⟨after,retired⟩ := can quiet
  exact ⟨after,retired,drained after retired⟩

-- A finite, closed input can be completely issued and served. This is an
-- existence result under successful polling, not a fairness assumption.
theorem closed_service (t : Trace p a seen head xs) (valid : Valid p)
    (now : Nat) (time : now ≤ maxTime) (arrived : ∀ i, i < seen → a.born i ≤ now)
    (width : WidthOK n) (permits : Nat → Permit) (seed : Results) :
    ∃ extra d s out, let all := xs ++ extra
      let order := sequential n d all
      Trace p a seen seen all ∧ extra.length ≤ seen - head ∧
      Linked a all d ∧ Admitted n d order ∧
      Run n d permits seed (writes (expand order)) s out ∧
      Linearizable ((events d out (expand order)).filterMap visible) (contents n s) ∧
      ResultsMatch a seen all order permits out := by
  obtain ⟨extra,stopped,bound⟩ := finish t valid now time arrived
  obtain ⟨d,wire,ad,done⟩ := realizable stopped n
  obtain ⟨_,_,⟨s,out,hist⟩,sound⟩ := verified stopped width wire ad done permits seed
  have ok := sound s out hist
  exact ⟨extra,d,s,out,stopped,bound,wire,ad,hist,ok.1,ok.2.1⟩

end Dispatch
