namespace CM
open CL Project

variable {n : Nat} {s t : State} {e : Event} {es : List Event}

theorem routed (pos : 0 < n) (op : Op) : index n op < n :=
  Nat.mod_lt _ pos

private theorem lift_view {b : Tables} {op : Op} {r : Reply} {o : Obj}
    (action : Spec (view (b (index n op))) op r (view o)) :
    Spec (contents n b) op r (contents n (set b (index n op) o)) := by
  have readOnly (same : view o = view (b (index n op))) :
      contents n (set b (index n op) o) = contents n b := by
    funext x
    unfold contents set
    split
    next h => rw [same,h]
    next => rfl
  generalize h : view o = m at action
  cases action with
  | hit seen => rw [readOnly h]; exact .hit seen
  | miss seen => rw [readOnly h]; exact .miss seen
  | failed => rw [readOnly h]; exact .failed
  | @write k v nz =>
    have update : contents n (set b (index n (.put k v)) o) =
        fun x => if x = k then some v else contents n b x := by
      funext x
      by_cases same : x % n = k % n
      · simp only [contents,set,index,Op.key,same,if_true,h]
      · have ne : x ≠ k := by intro eq; exact same (congrArg (· % n) eq)
        simp [contents,set,index,Op.key,same,ne]
    rw [update]
    exact .write nz

private theorem changed (h : Safe n s) (a : Nat) (q : Phase) (b : Tables)
    (valid : q.ok) (good : ∀ i, Good (b i))
    (held : ∀ i, Phase.holds n i q → Phase.holds n i (s.phase a) ∨ Free n s i) :
    Safe n ⟨b,set s.phase a q⟩ := by
  refine ⟨good,?_,?_⟩
  · intro j
    by_cases same : j = a <;> simp [set,same,valid,h.valid]
  · intro i j k hj hk
    simp only [set] at hj hk
    by_cases u : j = a
    · subst j
      by_cases v : k = a
      · exact v.symm
      rw [if_neg v] at hk
      rw [if_pos rfl] at hj
      rcases held i hj with old|free
      · exact h.unique i a k old hk
      · exact False.elim (free k hk)
    rw [if_neg u] at hj
    by_cases v : k = a
    · subst k
      rw [if_pos rfl] at hk
      rcases held i hk with old|free
      · exact h.unique i j a hj old
      · exact False.elim (free j hj)
    rw [if_neg v] at hk
    exact h.unique i j k hj hk

theorem start_safe (n : Nat) : Safe n initial :=
  ⟨fun _ => empty_good,fun _ => True.intro,fun _ _ _ h => False.elim h⟩

theorem preservation (h : Safe n s) (step : Step n s e t) : Safe n t := by
  cases step with
  | invoke a op fresh valid =>
    exact changed h a (.waiting op) _ valid h.good (fun _ impossible => False.elim impossible)
  | acquire a op wait free =>
    have ok := h.valid a
    rw [wait] at ok
    apply changed h a (.locked op) _ ok h.good
    intro i hi
    exact .inr (by rw [← show index n op = i from hi]; exact free)
  | applyOp a op p r o lock ran =>
    have ok := h.valid a
    rw [lock] at ok
    apply changed h a (.applied op r) _ ok
    · intro i
      unfold set
      split
      · exact (refines (h.good _) ok ran).1
      · exact h.good _
    · exact fun _ held => .inl (by rw [lock]; exact held)
  | unlock a op r done =>
    have ok := h.valid a
    rw [done] at ok
    exact changed h a (.ready op r) _ ok h.good (fun _ impossible => False.elim impossible)
  | respond a op r ready =>
    have ok := h.valid a
    rw [ready] at ok
    exact changed h a (.returned op r) _ ok h.good (fun _ impossible => False.elim impossible)

theorem safe (hist : History n es s) : Safe n s := by
  induction hist with
  | start => exact start_safe _
  | next _ step ih => exact preservation ih step

theorem serialized (hist : History n es s) :
    Serial (es.filterMap pointOnly) (contents n s.tables) := by
  induction hist with
  | start => exact .empty
  | next before step ih =>
    rw [List.filterMap_append]
    cases step with
    | applyOp a op p r o lock ran =>
      have h := safe before
      have ok := h.valid a
      rw [lock] at ok
      exact .next ih (lift_view (refines (h.good _) ok ran).2)
    | _ => simpa [pointOnly,State.move] using ih

theorem per_call (hist : History n es s) (id : Nat) :
    es.filterMap (localEvent id) = (s.phase id).events id := by
  induction hist with
  | start => rfl
  | next _ step ih =>
    rw [List.filterMap_append,ih]
    cases step with
    | invoke a op fresh _ =>
      by_cases h : id = a <;> simp [State.move,set,localEvent,h,fresh,Phase.events]
    | acquire a op wait _ =>
      by_cases h : id = a <;> simp [State.move,set,localEvent,h,wait,Phase.events]
    | applyOp a op p r o lock _ =>
      by_cases h : id = a <;> simp [set,localEvent,h,lock,Phase.events]
    | unlock a op r done =>
      by_cases h : id = a <;> simp [State.move,set,localEvent,h,done,Phase.events]
    | respond a op r ready =>
      by_cases h : id = a <;> simp [State.move,set,localEvent,h,ready,Phase.events]

theorem linearizable (hist : History n es s) :
    Linearizable (es.filterMap visible) (contents n s.tables) := by
  refine ⟨es,rfl,?_,serialized hist⟩
  intro id
  rw [per_call hist]
  cases s.phase id <;> constructor

end CM
