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
