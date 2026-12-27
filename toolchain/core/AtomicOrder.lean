namespace LF.World
open CM Project CL

-- Witnesses are auxiliary mathematical objects. An event is tagged with
-- the number of world steps consumed *after* it. A pure read costs zero
-- world steps. Writers consume one at their publication point.
abbrev Tagged := Nat × Event
def tag (id : Nat) (e : Tagged) :=
  (localEvent id e.2).map (fun ev => (e.1,ev))
def localLog (id : Nat) (es : List Tagged) := es.filterMap (tag id)
def publicLog (es : List Tagged) := (es.map Prod.snd).filterMap visible

variable {n : Nat} {w : World n} {endAt cut : Nat} {es : List Tagged}

def Effect (m : View) (event : Event) (after : View) : Prop :=
  match pointOnly event with
  | none => m = after
  | some (op,r) => Spec m op r after

inductive Play (w : World n) : Nat → List Tagged → Prop
  | start : Play w 0 []
  | snoc {t u es} (prior : Play w t es) (ev : Event)
      (adjacent : t ≤ u ∧ u ≤ t+1) (action : Effect (w.state t) ev (w.state u)) :
      Play w u (es ++ [(u,ev)])

theorem serial (played : Play w endAt es) :
    Serial ((es.map Prod.snd).filterMap pointOnly) (w.state endAt) := by
  induction played with
  | start =>
    have h : w.state 0 = fun _ => none := by
      funext k; simp [state,contents,w.init,empty_view]
    rw [h]; exact .empty
  | @snoc t u xs prev ev lim act ih =>
    simp only [List.map_append,List.map_cons,List.map_nil,List.filterMap_append,
      List.filterMap_cons,List.filterMap_nil]
    unfold Effect at act
    cases eq : pointOnly ev with
    | none =>
      simp only [eq] at act
      simpa [act] using ih
    | some pair =>
      obtain ⟨op,r⟩ := pair
      simp only [eq] at act
      exact Serial.next ih act

theorem local_append (id : Nat) (x y : List Tagged) :
    localLog id (x ++ y) = localLog id x ++ localLog id y := List.filterMap_append

theorem public_append (x y : List Tagged) :
    publicLog (x ++ y) = publicLog x ++ publicLog y := by
  simp [publicLog]

theorem local_projection (id : Nat) (xs : List Tagged) :
    (xs.map Prod.snd).filterMap (localEvent id) = (localLog id xs).map Prod.snd := by
  induction xs with
  | nil => rfl
  | cons e tail ih =>
    simp only [List.map_cons,List.filterMap_cons,localLog,tag] at ih ⊢
    cases localEvent id e.snd <;> simp [ih,localLog,tag]

-- A delayed reader may return long after its generation was replaced.
-- Insert its hidden point retrospectively at the computed cut. Preserve
-- every visible event and the entire local trace of every other call.
theorem insert_read {a k old : Nat} {r : Reply}
    (played : Play w endAt es) (within : cut ≤ endAt)
    (early : ∀ e ∈ localLog a es, e.1 ≤ cut)
    (action : Spec (w.state cut) (.get k old) r (w.state cut)) :
    ∃ ys, Play w endAt ys ∧ publicLog ys = publicLog es ∧
      ∀ j, localLog j ys = localLog j es ++
        (if j = a then [(cut,Event.point a (.get k old) r)] else []) := by
  let point := Event.point a (.get k old) r
  have place {t xs} (trace : Play w t xs) (same : cut = t) :
      ∃ ys, Play w t ys ∧ publicLog ys = publicLog xs ∧
        ∀ j, localLog j ys = localLog j xs ++
          (if j = a then [(cut,point)] else []) := by
    subst t
    refine ⟨xs ++ [(cut,point)],trace.snoc point ⟨by omega,by omega⟩ action,?_,?_⟩
    · simp [publicLog,point,visible]
    · intro j
      rw [local_append]
      by_cases eq : j = a <;> simp [point,localLog,tag,localEvent,eq]
  induction played with
  | start => exact place .start (by omega)
  | @snoc t u xs prev ev lim act ih =>
    by_cases last : cut = u
    · exact place (prev.snoc ev lim act) last
    have before : cut ≤ t := by omega
    rw [local_append] at early
    obtain ⟨ys,play,publicEq,focus⟩ :=
      ih before (fun e mem => early e (List.mem_append_left _ mem))
    refine ⟨ys ++ [(u,ev)],play.snoc ev lim act,?_,?_⟩
    · rw [public_append,public_append,publicEq]
    · intro j
      rw [local_append,local_append,focus]
      by_cases eq : j = a
      · subst j
        have absent : localLog a [(u,ev)] = [] := by
          cases hit : localEvent a ev with
          | none => simp [localLog,tag,hit]
          | some visit =>
            have h := early (u,visit) (List.mem_append_right _ (by simp [localLog,tag,hit]))
            change u ≤ cut at h
            omega
        simp [absent]
      · simp [eq]

end LF.World
