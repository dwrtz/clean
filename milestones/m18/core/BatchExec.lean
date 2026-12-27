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
