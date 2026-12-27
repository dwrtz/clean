namespace CM
open CL Project

inductive Op where
  | get (k old : Nat)
  | put (k v : Nat)
  deriving DecidableEq, Repr

def Op.key : Op → Nat
  | .get k _ => k
  | .put k _ => k

def Op.valid : Op → Prop
  | .get k old => k ≤ maxWord ∧ old ≤ maxWord
  | .put k v => k ≤ maxWord ∧ v ≤ maxWord

inductive Reply where
  | get (found : Bool) (value : Nat)
  | put (ok : Bool)
  deriving DecidableEq, Repr

abbrev View := Nat → Option Nat

-- This logical snapshot has no role in native execution.
def readPrefix (o : Obj) (k : Nat) : Nat → Option Nat
  | 0 => none
  | n+1 =>
    if k ≠ 0 ∧ o.f_keys.buf.data n = k then some (o.f_values.buf.data n)
    else readPrefix o k n

def view (o : Obj) : View := fun k => readPrefix o k o.f_cap

inductive Spec : View → Op → Reply → View → Prop where
  | hit {m : View} {k old v : Nat} (seen : m k = some v) :
      Spec m (.get k old) (.get true v) m
  | miss {m : View} {k old : Nat} (seen : m k = none) :
      Spec m (.get k old) (.get false old) m
  | write {m : View} {k v : Nat} (nz : k ≠ 0) :
      Spec m (.put k v) (.put true) (fun x => if x = k then some v else m x)
  | failed {m : View} {k v : Nat} :
      Spec m (.put k v) (.put false) m

def getArgs (o : Obj) (k old : Nat) : F_table_get.Args :=
  ⟨o,k,⟨1,fun _ => old⟩⟩

-- Every successful evaluation of the generated C body is eligible.
-- No postcondition or shard invariant is assumed by these constructors.
inductive Exec : Obj → Op → Permit → Reply → Obj → Prop where
  | get {o : Obj} {k old : Nat} {p : Permit} {f : Nat} {u : F_table_get.State} {r : Bool}
      (run : F_table_get.body f (F_table_get.init (getArgs o k old) p) = some (u,some r)) :
      Exec o (.get k old) p (.get r (u.a.p_out.data 0)) u.a.p_t
  | put {o : Obj} {k v : Nat} {p : Permit} {f : Nat} {u : F_table_put.State} {r : Bool}
      (run : F_table_put.body f (F_table_put.init ⟨o,k,v⟩ p) = some (u,some r)) :
      Exec o (.put k v) p (.put r) u.a.p_t

def Destroy (o t : Obj) : Prop :=
  ∃ f u, F_table_destroy.body f (F_table_destroy.init ⟨o⟩ (fun _ => true)) =
    some (u,some true) ∧ u.a.p_t = t

theorem empty_good : Good Obj.empty := good_empty

theorem empty_view : view Obj.empty = fun _ => none := rfl

-- The sequential certificate gives one successful fuel budget. Stability
-- lifts its postcondition to every successful run, including nested loops.
private def Stable {S : Type} (c : CL.Cmd S Bool) : Prop :=
  ∀ {f g : Nat} {s : S} {z : S × Option Bool}, f ≤ g → c f s = some z → c g s = some z

section
variable {S : Type} {a b : CL.Cmd S Bool} {c : CL.Expr S Bool}

private theorem stableSeq (ha : Stable a) (hb : Stable b) : Stable (seq a b) := by
  intro f g s z fg run
  cases h : a f s with
  | none => simp [seq,h] at run
  | some pair =>
    have h' := ha fg h
    obtain ⟨t,r⟩ := pair
    cases r with
    | none =>
      simp only [seq,h,Option.bind_eq_bind,Option.bind] at run
      simpa [seq,h'] using hb fg run
    | some => simp [seq,h] at run; simp [seq,h']; exact run

private theorem stableBranch (ha : Stable a) (hb : Stable b) : Stable (branch c a b) := by
  intro f g s z fg run
  cases h : c s with
  | none => simp [branch,h] at run
  | some x =>
    cases x <;> simp [branch,h] at run ⊢
    · exact hb fg run
    · exact ha fg run

private theorem stableLoop (ha : Stable a) : Stable (loop c a) := by
  intro f g s z fg run
  induction f generalizing g s with
  | zero => simp [loop] at run
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      have le := Nat.le_of_succ_le_succ fg
      cases test : c s with
      | none => simp [loop,test] at run
      | some x =>
        cases x with
        | false => simp [loop,test] at run ⊢; exact run
        | true =>
          cases h : a f s with
          | none => simp [loop,test,h] at run
          | some pair =>
            have h' := ha le h
            obtain ⟨t,r⟩ := pair
            cases r <;> simp [loop,test,h,h'] at run ⊢
            · exact ih le run
            · exact run

private theorem postOfRun {s : S} {P : S → Bool → Prop} {f : Nat} {t : S} {r : Bool}
    (st : Stable a) (total : Total a s P) (run : a f s = some (t,some r)) : P t r := by
  obtain ⟨g,u,b',exec,post⟩ := total
  have eq := (st (Nat.le_max_left f g) run).symm.trans (st (Nat.le_max_right f g) exec)
  cases eq
  exact post
end

private theorem put_stable : Stable F_table_put.body := by
  repeat' first | apply stableSeq | apply stableBranch | apply stableLoop | exact fun _ h => h

private theorem get_stable : Stable F_table_get.body := by
  repeat' first | apply stableSeq | apply stableBranch | apply stableLoop | exact fun _ h => h

private theorem destroy_stable : Stable F_table_destroy.body := by
  repeat' first | apply stableSeq | exact fun _ h => h

private theorem valid_get {o : Obj} {k old : Nat} (h : Good o) (valid : (Op.get k old).valid) :
    F_table_get.valid (getArgs o k old) :=
  ⟨h,valid.1,⟨by change 1 ≤ maxWord / 8; decide,fun _ _ => valid.2⟩,by change 0 < 1; decide⟩

theorem exists_exec {o : Obj} {op : Op} (h : Good o) (valid : op.valid) (p : Permit) :
    ∃ r t, Exec o op p r t := by
  cases op with
  | get k old =>
    obtain ⟨f,u,r,run,_⟩ := checked_table_get _ p (valid_get h valid)
    exact ⟨_,_,.get run⟩
  | put k v =>
    obtain ⟨f,u,r,run,_⟩ := checked_table_put ⟨o,k,v⟩ p ⟨h,valid⟩
    exact ⟨_,_,.put run⟩

theorem exists_destroy {o : Obj} (h : Good o) : ∃ t, Destroy o t := by
  obtain ⟨f,u,r,run,_,post,_⟩ := checked_table_destroy ⟨o⟩ (fun _ => true) ⟨h,trivial⟩
  exact ⟨_,f,u,by rw [run,post.1],rfl⟩

theorem destroyed {o t : Obj} (h : Good o) (e : Destroy o t) :
    Good t ∧ Drained t ∧ t.issued = o.issued ∧ t.released = o.issued := by
  obtain ⟨f,u,run,rfl⟩ := e
  obtain ⟨ok,post,drained⟩ :=
    postOfRun (a := F_table_destroy.body) destroy_stable (checked_table_destroy ⟨o⟩ (fun _ => true) ⟨h,trivial⟩) run
  exact ⟨ok,drained,post.2.2.2.1,post.2.2.2.2.1⟩

private theorem prefix_maps {o : Obj} {k v n : Nat} (h : Good o) (limit : n ≤ o.f_cap) :
    readPrefix o k n = some v ↔ Entry o.f_keys.buf o.f_values.buf n k v := by
  induction n with
  | zero => simp [readPrefix,Entry]
  | succ n ih =>
    have step := ih (by omega)
    rw [readPrefix]
    split
    next present =>
      obtain ⟨nz,key⟩ := present
      constructor
      · intro value
        exact ⟨nz,n,Nat.lt_succ_self _,key,Option.some.inj value⟩
      · rintro ⟨_,i,lt,ki,vi⟩
        have a : Maps o k (o.f_values.buf.data n) := ⟨nz,n,limit,key,rfl⟩
        have b : Maps o k v := ⟨nz,i,Nat.lt_of_lt_of_le lt limit,ki,vi⟩
        exact congrArg some (maps_unique h a b)
    next absent =>
      rw [step]
      constructor
      · rintro ⟨nz,i,lt,ki,vi⟩
        exact ⟨nz,i,by omega,ki,vi⟩
      · rintro ⟨nz,i,lt,ki,vi⟩
        have ne : i ≠ n := by rintro rfl; exact absent ⟨nz,ki⟩
        exact ⟨nz,i,by omega,ki,vi⟩

theorem view_maps {o : Obj} (h : Good o) (k v : Nat) : view o k = some v ↔ Maps o k v :=
  prefix_maps h (Nat.le_refl _)

theorem view_missing {o : Obj} (h : Good o) (k : Nat) : view o k = none ↔ Missing o k := by
  constructor
  · intro missing v seen
    have e := (view_maps h k v).mpr seen
    simp [missing] at e
  · intro missing
    cases seen : view o k with
    | none => rfl
    | some v => exact False.elim (missing v ((view_maps h k v).mp seen))

private theorem updated_view {o t : Obj} {k v : Nat} (h : Good o) (ok : Good t)
    (changeMap : Updated o t k v) :
    view t = fun x => if x = k then some v else view o x := by
  funext x
  by_cases same : x = k
  · subst x
    rw [if_pos rfl]
    exact (view_maps ok _ _).mpr ((changeMap k v).mpr (.inl ⟨rfl,rfl⟩))
  · rw [if_neg same]
    cases seen : view o x with
    | none =>
      apply (view_missing ok x).mpr
      intro y member
      rcases (changeMap x y).mp member with new | old
      · exact same new.1
      · exact (view_missing h x).mp seen y old.2
    | some y =>
      exact (view_maps ok x y).mpr ((changeMap x y).mpr (.inr ⟨same,(view_maps h x y).mp seen⟩))

private theorem put_result {o : Obj} {k v : Nat} {p : Permit} {r : Bool}
    {t : F_table_put.Args} (post : F_table_put.post ⟨o,k,v⟩ t p r) :
    (r = true ∧ k ≠ 0 ∧ Updated o t.p_t k v) ∨
    (r = false ∧ (k = 0 ∨ (NeedsGrowth o k ∧
      (o.f_cap > 1152921504606846975 ∨ p 0 = false ∨ p 1 = false))) ∧
        (t.p_t = o ∨ t.p_t = rollback o)) := by
  unfold F_table_put.post at post
  split at post
  next zero => exact .inr ⟨post.1,.inl zero,.inl (congrArg F_table_put.Args.p_t post.2)⟩
  next nz =>
    split at post
    next need =>
      split at post
      next denied =>
        have fail : o.f_cap > 1152921504606846975 ∨ p 0 = false ∨ p 1 = false :=
          denied.elim Or.inl (fun no => .inr (.inl no))
        exact .inr ⟨post.1,.inr ⟨need,fail⟩,.inl (congrArg F_table_put.Args.p_t post.2)⟩
      next =>
        split at post
        next => exact .inl ⟨post.1,nz,post.2.1⟩
        next no =>
          have denied : p 1 = false := Bool.eq_false_iff.mpr no
          exact .inr ⟨post.1,.inr ⟨need,.inr (.inr denied)⟩,.inr (congrArg F_table_put.Args.p_t post.2.1)⟩
    next => exact .inl ⟨post.1,nz,post.2.1⟩

theorem put_failure {o t : Obj} {k v : Nat} {p : Permit} (h : Good o)
    (valid : (Op.put k v).valid) (e : Exec o (.put k v) p (.put false) t) :
    (k = 0 ∨ (NeedsGrowth o k ∧ (o.f_cap > 1152921504606846975 ∨ p 0 = false ∨ p 1 = false))) ∧
      (t = o ∨ t = rollback o) := by
  cases e with
  | put run =>
    obtain ⟨_,post⟩ := postOfRun (a := F_table_put.body) put_stable
      (checked_table_put ⟨o,k,v⟩ p ⟨h,valid⟩) run
    rcases put_result post with yes | no
    · exact Bool.noConfusion yes.1
    · exact no.2

private theorem rollback_view (o : Obj) : view (rollback o) = view o := by
  funext k
  unfold view
  have equal (n : Nat) : readPrefix (rollback o) k n = readPrefix o k n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [readPrefix,readPrefix,ih]
      rfl
  exact equal _

theorem refines {o t : Obj} {op : Op} {p : Permit} {r : Reply} (h : Good o)
    (valid : op.valid) (e : Exec o op p r t) : Good t ∧ Spec (view o) op r (view t) := by
  cases e with
  | @get k old _ _ u r run =>
    obtain ⟨ok,post⟩ := postOfRun (a := F_table_get.body) get_stable
      (checked_table_get _ p (valid_get h valid)) run
    refine ⟨ok,?_⟩
    unfold F_table_get.post at post
    split at post
    next hit =>
      have same : u.a.p_t = o := congrArg F_table_get.Args.p_t post.2
      rw [hit,same]
      exact .hit ((view_maps h _ _).mpr post.1)
    next miss =>
      have same : u.a.p_t = o := congrArg F_table_get.Args.p_t post.1
      have out : u.a.p_out.data 0 = old := congrArg (fun a : F_table_get.Args => a.p_out.data 0) post.1
      rw [Bool.eq_false_iff.mpr miss,same,out]
      exact .miss ((view_missing h _).mpr post.2)
  | @put k v _ _ u r run =>
    obtain ⟨ok,post⟩ := postOfRun (a := F_table_put.body) put_stable
      (checked_table_put ⟨o,k,v⟩ p ⟨h,valid⟩) run
    refine ⟨ok,?_⟩
    rcases put_result post with yes | no
    · rw [yes.1,updated_view h ok yes.2.2]
      exact .write yes.2.1
    · have unchanged : view u.a.p_t = view o := by
        rcases no.2.2 with same | cancel
        · rw [same]
        · rw [cancel,rollback_view]
      rw [no.1,unchanged]
      exact .failed

end CM

namespace CM
open CL Project

abbrev Tables := Nat → Obj
def index (n : Nat) (op : Op) := op.key % n
def contents (n : Nat) (b : Tables) : View := fun k => view (b (k % n)) k
def set {α : Type} (b : Nat → α) (i : Nat) (x : α) := fun j => if j = i then x else b j

-- A call identifier is fresh for each invocation, even on a reused thread.
inductive Phase where
  | idle
  | waiting (op : Op)
  | locked (op : Op)
  | applied (op : Op) (reply : Reply)
  | ready (op : Op) (reply : Reply)
  | returned (op : Op) (reply : Reply)
  deriving DecidableEq

def Phase.holds (n i : Nat) : Phase → Prop
  | .locked op | .applied op _ => index n op = i
  | _ => False

def Phase.ok : Phase → Prop
  | .idle => True
  | .waiting op | .locked op | .applied op _ | .ready op _ | .returned op _ => op.valid

def Phase.inactive : Phase → Prop
  | .idle | .returned _ _ => True
  | _ => False

structure State where
  tables : Tables
  phase : Nat → Phase

def initial : State := ⟨fun _ => Obj.empty,fun _ => .idle⟩
def State.move (s : State) (a : Nat) (p : Phase) : State := {s with phase := set s.phase a p}
def State.quiet (s : State) := ∀ a, (s.phase a).inactive

def Free (n : Nat) (s : State) (i : Nat) : Prop :=
  ∀ a, ¬ Phase.holds n i (s.phase a)

-- Only invocations and responses are observable. Include a distinct hidden
-- linearization event, with its own call identifier, for each actual commit.
inductive Event where
  | invoke (a : Nat) (op : Op)
  | point (a : Nat) (op : Op) (r : Reply)
  | reply (a : Nat) (r : Reply)
  | silent
  deriving DecidableEq, Repr

def visible : Event → Option Event
  | .invoke a op => some (.invoke a op)
  | .reply a r => some (.reply a r)
  | _ => none

def pointOnly : Event → Option (Op × Reply)
  | .point _ op r => some (op,r)
  | _ => none

def localEvent (a : Nat) (e : Event) : Option Event :=
  match e with
  | .invoke b _ | .point b _ _ | .reply b _ => if a = b then some e else none
  | .silent => none

-- Independent reference definition. A witness adds hidden sequential operations
-- without changing the public trace. Per-ID lists pin each operation to its
-- own invocation/response interval, including the exact arguments and reply.
inductive Legal (a : Nat) : List Event → Prop where
  | absent : Legal a []
  | pending (op) : Legal a [.invoke a op]
  | decided (op r) : Legal a [.invoke a op,.point a op r]
  | finished (op r) : Legal a [.invoke a op,.point a op r,.reply a r]

inductive Serial : List (Op × Reply) → View → Prop where
  | empty : Serial [] (fun _ => none)
  | next {log m op r t} (prior : Serial log m) (action : Spec m op r t) :
      Serial (log ++ [(op,r)]) t

def Linearizable (observed : List Event) (answer : View) : Prop :=
  ∃ witness : List Event, witness.filterMap visible = observed ∧
    (∀ a, Legal a (witness.filterMap (localEvent a))) ∧
    Serial (witness.filterMap pointOnly) answer

def Phase.events (a : Nat) : Phase → List Event
  | .idle => []
  | .waiting op | .locked op => [.invoke a op]
  | .applied op r | .ready op r => [.invoke a op,.point a op r]
  | .returned op r => [.invoke a op,.point a op r,.reply a r]

-- Acquisition and release are distinct steps. A response may be delayed
-- past another operation on the same key after unlock.
inductive Step (n : Nat) : State → Event → State → Prop where
  | invoke {s : State} (a : Nat) (op : Op)
      (fresh : s.phase a = .idle) (valid : op.valid) :
      Step n s (.invoke a op) (s.move a (.waiting op))
  | acquire {s : State} (a : Nat) (op : Op)
      (wait : s.phase a = .waiting op) (free : Free n s (index n op)) :
      Step n s .silent (s.move a (.locked op))
  | applyOp {s : State} (a : Nat) (op : Op) (p : Permit) (r : Reply) (o : Obj)
      (lock : s.phase a = .locked op)
      (ran : Exec (s.tables (index n op)) op p r o) :
      Step n s (.point a op r)
        ⟨set s.tables (index n op) o,set s.phase a (.applied op r)⟩
  | unlock {s : State} (a : Nat) (op : Op) (r : Reply)
      (done : s.phase a = .applied op r) :
      Step n s .silent (s.move a (.ready op r))
  | respond {s : State} (a : Nat) (op : Op) (r : Reply)
      (ready : s.phase a = .ready op r) :
      Step n s (.reply a r) (s.move a (.returned op r))

inductive History (n : Nat) : List Event → State → Prop where
  | start : History n [] initial
  | next {es s e t} (before : History n es s) (step : Step n s e t) :
      History n (es ++ [e]) t

structure Safe (n : Nat) (s : State) : Prop where
  good : ∀ i, Good (s.tables i)
  valid : ∀ a, (s.phase a).ok
  unique : ∀ i a b, Phase.holds n i (s.phase a) → Phase.holds n i (s.phase b) → a = b

end CM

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

namespace CM
open Project

variable {n : Nat} {s t : State} {es : List Event}

-- A point in any prefix must be emitted by the sole owner of that shard.
-- This is proved from the step rules and reachable states.
theorem owner {a : Nat} {op : Op} {r : Reply} (hist : History n es s)
    (act : Step n s (.point a op r) t) :
    s.phase a = .locked op ∧ t.phase a = .applied op r ∧
    (∀ b, Phase.holds n (index n op) (s.phase b) → b = a) ∧
    (∀ i, i ≠ index n op → t.tables i = s.tables i) := by
  cases act with
  | applyOp _ _ _ _ _ lock _ =>
    refine ⟨lock,by simp [set],?_,fun i ne => by simp [set,ne]⟩
    exact fun b held => (safe hist).unique _ b a held (by rw [lock]; exact rfl)

-- Even while other operations interleave, nothing can change a protected
-- table except the owner's own point. Includes the interval before release.
theorem protected_table {i a : Nat} {e : Event} (hist : History n es s)
    (held : Phase.holds n i (s.phase a)) (step : Step n s e t)
    (other : ∀ op r, e ≠ .point a op r) : t.tables i = s.tables i := by
  cases step with
  | applyOp b op p r o lock run =>
    have ne : i ≠ index n op := by
      intro eq
      have same := (safe hist).unique i b a (by rw [lock]; exact eq.symm) held
      exact other op r (by rw [same])
    simp [set,ne]
  | _ => rfl

private theorem swap {α : Type} (b : Nat → α) (i j : Nat) (x y : α) (ne : i ≠ j) :
    set (set b i x) j y = set (set b j y) i x := by
  funext k
  by_cases eq : k = i
  · simp [eq,set,ne]
  · simp [eq,set]

def commit (n : Nat) (s : State) (a : Nat) (op : Op) (r : Reply) (o : Obj) : State :=
  ⟨set s.tables (index n op) o,set s.phase a (.applied op r)⟩

-- Once two distinct owners hold locks both orders can execute, even if
-- one or both extracted operations grow, fail allocation or roll back.
theorem commute {a b : Nat} {x y : Op} (hist : History n es s) (diff : a ≠ b)
    (ax : s.phase a = .locked x) (byy : s.phase b = .locked y) (p q : Permit) :
    index n x ≠ index n y ∧ ∃ r w u v z,
      Step n s (.point a x r) u ∧ Step n s (.point b y w) v ∧
      Step n u (.point b y w) z ∧ Step n v (.point a x r) z ∧
      Exec (s.tables (index n x)) x p r (u.tables (index n x)) ∧
      Exec (s.tables (index n y)) y q w (v.tables (index n y)) := by
  have h := safe hist
  have ne : index n x ≠ index n y := by
    intro eq
    exact diff (h.unique (index n x) a b (by rw [ax]; exact rfl) (by rw [byy]; exact eq.symm))
  have vx := h.valid a
  have vy := h.valid b
  rw [ax] at vx
  rw [byy] at vy
  obtain ⟨r,o,rx⟩ := exists_exec (h.good (index n x)) vx p
  obtain ⟨w,d,ry⟩ := exists_exec (h.good (index n y)) vy q
  let u := commit n s a x r o
  let v := commit n s b y w d
  have same : commit n u b y w d = commit n v a x r o := by
    simp only [u,v,commit]
    rw [swap _ _ _ _ _ ne,swap _ _ _ _ _ diff]
  refine ⟨ne,r,w,u,v,commit n u b y w d,.applyOp a x p r o ax rx,.applyOp b y q w d byy ry,?_,?_,?_,?_⟩
  · exact .applyOp b y q w d (by simp [u,commit,set,diff.symm,byy])
      (by simpa [u,commit,set,ne.symm] using ry)
  · rw [same]
    exact .applyOp a x p r o (by simp [v,commit,set,diff,ax])
      (by simpa [v,commit,set,ne] using rx)
  · simpa [u,commit,set] using rx
  · simpa [v,commit,set] using ry

-- Demonstrate actual overlap for any two operations routed to different
-- shards. This rules out a model that serializes all acquisitions globally.
theorem overlap (n : Nat) (x y : Op) (vx : x.valid) (vy : y.valid)
    (diff : index n x ≠ index n y) :
    ∃ s, History n [.invoke 0 x,.invoke 1 y,.silent,.silent] s ∧
      s.phase 0 = .locked x ∧ s.phase 1 = .locked y := by
  let s := (initial.move 0 (.waiting x)).move 1 (.waiting y)
  have h : History n [.invoke 0 x,.invoke 1 y] s :=
    .next (.next .start (.invoke 0 x rfl vx)) (.invoke 1 y rfl vy)
  have free : Free n s (index n x) := by
    intro a
    simp only [s,State.move,initial,set]
    repeat' first | split | exact fun h => False.elim h | exact diff
  have u := h.next (.acquire 0 x rfl free)
  have other : Free n (s.move 0 (.locked x)) (index n y) := by
    intro a
    simp only [s,State.move,initial,set]
    repeat' first | split | exact fun h => False.elim h | exact diff
  exact ⟨_,u.next (.acquire 1 y rfl other),rfl,rfl⟩

-- For an observed failed write, only allocation accounting can change.
theorem failed_point {id k v : Nat} (hist : History n es s)
    (step : Step n s (.point id (.put k v) (.put false)) t) :
    (k = 0 ∨ NeedsGrowth (s.tables (k % n)) k) ∧
    (t.tables (k % n) = s.tables (k % n) ∨ t.tables (k % n) = rollback (s.tables (k % n))) ∧
    (∀ j, j ≠ k % n → t.tables j = s.tables j) ∧ contents n t.tables = contents n s.tables := by
  have other := (owner hist step).2.2.2
  cases step with
  | applyOp _ _ p _ o lock run =>
    have h := safe hist
    have ok := h.valid id
    rw [lock] at ok
    obtain ⟨reason,unchanged⟩ := put_failure (h.good _) ok run
    refine ⟨reason.imp_right And.left,?_,other,?_⟩
    · simpa [set,index,Op.key] using unchanged
    · have eq : view o = view (s.tables (k % n)) := by
        have spec := (refines (op := .put k v) (h.good _) ok run).2
        generalize hv : view o = m at spec
        cases spec
        rfl
      funext x
      simp only [contents,set,index,Op.key]
      split
      next same => rw [eq,same]
      next => rfl

end CM

namespace CM
open Project

variable {n : Nat} {s t : State} {e : Event} {es : List Event}

def Event.internal : Event → Prop
  | .invoke _ _ => False
  | _ => True

theorem progress (h : Safe n s) (busy : ¬ s.quiet) (p : Permit) :
    ∃ e t, Step n s e t ∧ e.internal ∧
      (∀ a op r, e = .point a op r →
        Exec (s.tables (index n op)) op p r (t.tables (index n op))) := by
  by_cases any : ∃ i a, Phase.holds n i (s.phase a)
  · obtain ⟨i,a,held⟩ := any
    have valid := h.valid a
    cases eq : s.phase a with
    | locked op =>
      rw [eq] at valid
      obtain ⟨r,o,run⟩ := exists_exec (h.good (index n op)) valid p
      refine ⟨_,_,.applyOp a op p r o eq run,True.intro,?_⟩
      intro j x y same
      cases same
      simpa [set] using run
    | applied op r => exact ⟨_,_,.unlock a op r eq,True.intro,by intros; contradiction⟩
    | _ => simp [eq,Phase.holds] at held
  · obtain ⟨a,active⟩ := Classical.not_forall.mp busy
    cases eq : s.phase a with
    | waiting op => exact ⟨_,_,.acquire a op eq (fun b held => any ⟨_,b,held⟩),True.intro,by intros; contradiction⟩
    | ready op r => exact ⟨_,_,.respond a op r eq,True.intro,by intros; contradiction⟩
    | locked op => exact False.elim (any ⟨index n op,a,by rw [eq]; exact rfl⟩)
    | applied op r => exact False.elim (any ⟨index n op,a,by rw [eq]; exact rfl⟩)
    | _ => simp [eq,Phase.inactive] at active

-- Four remaining transitions after invoking a call. Bound depends on the
-- finite support of call IDs, not on the size of the key or worker domains.
def Phase.cost : Phase → Nat
  | .waiting _ => 4
  | .locked _ => 3
  | .applied _ _ => 2
  | .ready _ _ => 1
  | _ => 0

def work (q : Nat → Phase) : Nat → Nat
  | 0 => 0
  | b+1 => work q b + (q b).cost

def Bounded (s : State) (b : Nat) := ∀ i, b ≤ i → s.phase i = .idle

theorem finite_ids (hist : History n es s) : ∃ b, Bounded s b := by
  induction hist with
  | start => exact ⟨0,fun _ _ => rfl⟩
  | next _ step ih =>
    obtain ⟨b,support⟩ := ih
    cases step with
    | invoke a | acquire a | applyOp a | unlock a | respond a =>
      refine ⟨max b (a+1),fun i hi => ?_⟩
      simpa [State.move,set,show i ≠ a by omega] using support i (by omega)

private theorem one_less (q : Nat → Phase) (a : Nat) (p : Phase)
    (less : (q a).cost = p.cost + 1) (b : Nat) :
    work q b = work (set q a p) b + if a < b then 1 else 0 := by
  induction b with
  | zero => simp [work]
  | succ b ih =>
    rw [work,work,ih]
    by_cases eq : b = a
    · subst b
      simp [set,less,Nat.add_assoc]
    · simp only [set, if_neg eq]
      split <;> split <;> omega

theorem decreases {b : Nat} (bound : Bounded s b) (step : Step n s e t) (internal : e.internal) :
    Bounded t b ∧ work s.phase b = work t.phase b + 1 := by
  have update (a : Nat) (p : Phase) (less : (s.phase a).cost = p.cost + 1) :
      (∀ i, b ≤ i → set s.phase a p i = .idle) ∧
      work s.phase b = work (set s.phase a p) b + 1 := by
    have small : a < b := by
      apply Nat.lt_of_not_ge
      intro ge
      rw [bound a ge] at less
      simp [Phase.cost] at less
    exact ⟨fun i hi => by simp [set,show i ≠ a by omega,bound i hi],
      by simpa [small] using one_less _ _ _ less b⟩
  cases step with
  | invoke => exact False.elim internal
  | acquire a op wait _ => exact update a (.locked op) (by rw [wait]; rfl)
  | applyOp a op _ r _ lock _ => exact update a (.applied op r) (by rw [lock]; rfl)
  | unlock a op r done => exact update a (.ready op r) (by rw [done]; rfl)
  | respond a op r ready => exact update a (.returned op r) (by rw [ready]; rfl)

-- Once admissions stop, all pending operations can finish. A suffix contains
-- no new invocations. Arbitrarily many new calls are allowed before that.
theorem drain_bound {b k : Nat} (hist : History n es s) (bound : Bounded s b)
    (fuel : work s.phase b ≤ k) :
    ∃ suffix t, History n (es ++ suffix) t ∧ t.quiet ∧
      (∀ e ∈ suffix, Event.internal e) ∧ suffix.length ≤ k := by
  induction k generalizing es s with
  | zero =>
    by_cases quiet : s.quiet
    · exact ⟨[],s,by simpa using hist,quiet,by simp,by simp⟩
    obtain ⟨_,_,step,i,_⟩ := progress (safe hist) quiet (fun _ => false)
    have := (decreases bound step i).2
    omega
  | succ k ih =>
    by_cases quiet : s.quiet
    · exact ⟨[],s,by simpa using hist,quiet,by simp,by simp⟩
    obtain ⟨e,t,step,i,_⟩ := progress (safe hist) quiet (fun _ => true)
    obtain ⟨support,cost⟩ := decreases bound step i
    obtain ⟨tail,u,last,done,inner,len⟩ := ih (hist.next step) support (by omega)
    refine ⟨e::tail,u,by simpa using last,done,?_,by simp [len]⟩
    intro x hx
    rcases List.mem_cons.mp hx with eq|mem
    · exact eq.symm ▸ i
    · exact inner x mem

theorem drain (hist : History n es s) :
    ∃ suffix t, History n (es ++ suffix) t ∧ t.quiet ∧ (∀ e ∈ suffix, Event.internal e) := by
  obtain ⟨b,h⟩ := finite_ids hist
  obtain ⟨suffix,t,hist',quiet,all,_⟩ := drain_bound hist h (Nat.le_refl _)
  exact ⟨suffix,t,hist',quiet,all⟩
end CM

namespace CM
open CL Project

-- Width validation and allocation size use the target layout asserted in C.
def WidthOK (n : Nat) : Prop := 0 < n ∧ n ≤ 256 ∧ (n &&& (n - 1)) = 0

theorem size_safe {n : Nat} (valid : WidthOK n) :
    0 < 64 + n*128 ∧ 64 + n*128 ≤ maxWord ∧ (64 + n*128) % 64 = 0 ∧
    ∀ i, i < n → 64 + i*128 + 128 ≤ 64 + n*128 := by
  obtain ⟨lo,hi,_⟩ := valid
  unfold maxWord
  refine ⟨by omega,by omega,by omega,?_⟩
  intro i lt
  omega

structure Startup where
  allocd : Bool
  freed : Bool
  initialized : List Nat
  unwound : List Nat
  published : Option State

-- The initialized prefix stops on the first denied mutex initialization.
def prefixLen (p : Permit) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let i := prefixLen p n
    if i = n ∧ p n = true then n+1 else i

def unwind : Nat → List Nat
  | 0 => []
  | n+1 => n :: unwind n

theorem unwind_order (n : Nat) : unwind n = (List.range n).reverse := by
  induction n with
  | zero => rfl
  | succ n ih => simp [unwind,ih,List.range_succ]

def create (n : Nat) (alloc : Bool) (p : Permit) : Startup :=
  if 0 < n ∧ n ≤ 256 ∧ (n &&& (n - 1)) = 0 ∧ alloc = true then
    let i := prefixLen p n
    if i = n then ⟨true,false,List.range i,[],some initial⟩
    else ⟨true,true,List.range i,unwind i,none⟩
  else ⟨false,false,[],[],none⟩

theorem initialized_prefix (n : Nat) (p : Permit) :
    prefixLen p n ≤ n ∧ (∀ i, i < prefixLen p n → p i = true) ∧
    (prefixLen p n < n → p (prefixLen p n) = false) := by
  induction n with
  | zero => simp [prefixLen]
  | succ n ih =>
    obtain ⟨le,ok,no⟩ := ih
    rw [prefixLen]
    split
    next yes =>
      refine ⟨Nat.le_refl _,?_,by omega⟩
      intro i lt
      by_cases eq : i = n
      · exact eq.symm ▸ yes.2
      · exact ok _ (by omega)
    next stop =>
      refine ⟨by omega,ok,?_⟩
      intro _
      by_cases eq : prefixLen p n = n
      · rw [eq]
        exact Bool.eq_false_iff.mpr fun permit => stop ⟨eq,permit⟩
      · exact no (by omega)

theorem startup_safe (n : Nat) (alloc : Bool) (permit : Permit) :
    let a := create n alloc permit
    (a.published = some initial ∧ WidthOK n ∧ alloc = true ∧
      (∀ i, i < n → permit i = true) ∧ a.initialized = List.range n ∧
      a.unwound = [] ∧ a.allocd = true ∧ a.freed = false) ∨
    (a.published = none ∧ a.freed = a.allocd ∧ a.unwound = a.initialized.reverse) := by
  unfold create
  dsimp only
  split
  next yes =>
    obtain ⟨lo,hi,bits,mem⟩ := yes
    split
    next all =>
      refine .inl ⟨rfl,⟨lo,hi,bits⟩,mem,?_,congrArg List.range all,rfl,rfl,rfl⟩
      rw [← all]
      exact (initialized_prefix n permit).2.1
    next => exact .inr ⟨rfl,rfl,unwind_order _⟩
  next => exact .inr ⟨rfl,rfl,rfl⟩

theorem startup_success {n : Nat} {p : Permit} (valid : WidthOK n)
    (all : ∀ i, i < n → p i = true) : (create n true p).published = some initial := by
  obtain ⟨le,_,no⟩ := initialized_prefix n p
  have eq : prefixLen p n = n := Nat.le_antisymm le (Nat.le_of_not_lt fun lt =>
    Bool.noConfusion ((no lt).symm.trans (all _ lt)))
  simp [create,valid.1,valid.2.1,valid.2.2,eq]

theorem startup_denied {n j : Nat} {p : Permit} (valid : WidthOK n) (inside : j < n)
    (earlier : ∀ i, i < j → p i = true) (no : p j = false) :
    create n true p = ⟨true,true,List.range j,(List.range j).reverse,none⟩ := by
  obtain ⟨le,ok,fail⟩ := initialized_prefix n p
  have eq : prefixLen p n = j := by
    rcases Nat.lt_trichotomy (prefixLen p n) j with lt | same | gt
    · exact Bool.noConfusion ((fail (by omega)).symm.trans (earlier _ lt))
    · exact same
    · exact Bool.noConfusion (no.symm.trans (ok _ gt))
  simp [create,valid.1,valid.2.1,valid.2.2,eq,Nat.ne_of_lt inside,unwind_order]

theorem startup_skipped (n : Nat) (alloc : Bool) (p : Permit) (skip : ¬ WidthOK n ∨ alloc = false) :
    create n alloc p = ⟨false,false,[],[],none⟩ := by
  unfold create
  apply if_neg
  rintro ⟨lo,hi,bits,yes⟩
  rcases skip with bad | no
  · exact bad ⟨lo,hi,bits⟩
  · exact Bool.noConfusion (no.symm.trans yes)

-- Teardown records a mutex destruction as some i and the final release
-- of the enclosing allocation as none. Each shard is drained first.
inductive Tear : Nat → Tables → Tables → List (Option Nat) → Prop where
  | done (tables : Tables) : Tear 0 tables tables [none]
  | next {i : Nat} {before after : Tables} {t : Obj} {rest : List (Option Nat)}
      (destroy : Destroy (before i) t) (tail : Tear i (set before i t) after rest) :
      Tear (i+1) before after (some i :: rest)

def Close (n : Nat) (s : State) (after : Tables) : Prop :=
  s.quiet ∧ ∃ log, Tear n s.tables after log

private theorem can_tear (n : Nat) (b : Tables) (valid : ∀ i, i < n → Good (b i)) :
    ∃ after log, Tear n b after log := by
  induction n generalizing b with
  | zero => exact ⟨_,_,.done _⟩
  | succ n ih =>
    obtain ⟨t,exec⟩ := exists_destroy (valid n (Nat.lt_succ_self _))
    have rest (i : Nat) (small : i < n) : Good (set b n t i) := by
      simpa [set,Nat.ne_of_lt small] using valid i (by omega)
    obtain ⟨after,log,run⟩ := ih _ rest
    exact ⟨after,_,.next exec run⟩

theorem can_close {n : Nat} {s : State} (h : Safe n s) (quiet : s.quiet) :
    ∃ after, Close n s after := by
  obtain ⟨after,log,run⟩ := can_tear n s.tables (fun i _ => h.good i)
  exact ⟨after,quiet,log,run⟩

theorem tear_order {n : Nat} {before after : Tables} {log : List (Option Nat)}
    (run : Tear n before after log) :
    log = (List.range n).reverse.map some ++ [none] := by
  induction run with
  | done => rfl
  | next _ _ ih => simp [List.range_succ,ih]

private theorem tear_frame {n : Nat} {before after : Tables} {log : List (Option Nat)}
    (run : Tear n before after log) : ∀ i, n ≤ i → after i = before i := by
  induction run with
  | done => exact fun _ _ => rfl
  | @next n _ _ _ _ _ _ ih =>
    intro i large
    rw [ih i (by omega)]
    exact if_neg (show i ≠ n by omega)

theorem tear_destroy {n : Nat} {before after : Tables} {log : List (Option Nat)}
    (run : Tear n before after log) : ∀ i, i < n → Destroy (before i) (after i) := by
  induction run with
  | done => intro i lt; omega
  | @next n b _ t _ exec tail ih =>
    intro i lt
    by_cases same : i = n
    · subst i
      rw [tear_frame tail n (Nat.le_refl _)]
      simpa [set] using exec
    · simpa [set,same] using ih i (by omega)

theorem close_safe {n : Nat} {s : State} {after : Tables} (h : Safe n s) (e : Close n s after) :
    s.quiet ∧ ∀ i, i < n → Drained (after i) ∧
      (after i).issued = (s.tables i).issued ∧ (after i).released = (s.tables i).issued := by
  obtain ⟨quiet,_,run⟩ := e
  exact ⟨quiet,fun i lt => (destroyed (h.good i) (tear_destroy run i lt)).2⟩

theorem close_locks {n : Nat} {s : State} {after : Tables} (e : Close n s after) :
    (∀ i, Free n s i) ∧ Tear n s.tables after ((List.range n).reverse.map some ++ [none]) := by
  obtain ⟨quiet,_,run⟩ := e
  refine ⟨?_,by rw [← tear_order run]; exact run⟩
  intro i a
  have idle := quiet a
  cases phase : s.phase a <;> simp [phase,Phase.inactive,Phase.holds] at idle ⊢

theorem released_once {n : Nat} {before after : Tables} {log : List (Option Nat)}
    (run : Tear n before after log) :
    log.Nodup ∧ none ∈ log ∧ (∀ i, some i ∈ log ↔ i < n) := by
  induction run with
  | done => simp
  | @next n _ _ _ _ _ _ ih =>
    obtain ⟨nd,freed,locks⟩ := ih
    refine ⟨List.nodup_cons.mpr ⟨?_,nd⟩,List.mem_cons_of_mem _ freed,?_⟩
    · simp [locks]
    · intro i
      simp [locks]
      omega

end CM

namespace CM
open Project

def DrainedMap (n : Nat) (s : State) (after : Tables) : Prop :=
  s.quiet ∧ (∀ i, Free n s i) ∧
  (∀ i, i < n → Drained (after i) ∧
    (after i).issued = (s.tables i).issued ∧ (after i).released = (s.tables i).issued) ∧
  (∀ log, Tear n s.tables after log →
    log.Nodup ∧ none ∈ log ∧ (∀ i, some i ∈ log ↔ i < n))

-- A valid open followed by any finite prefix. No bounds on the number of
-- callers, invocations, overlapping operations, resizes or allocation denials.
def MapGuarantee (n : Nat) : Prop :=
  ∀ es s, History n es s →
    Safe n s ∧ Linearizable (es.filterMap visible) (contents n s.tables) ∧
    (∀ a, es.filterMap (localEvent a) = (s.phase a).events a) ∧
    (∀ a op r t, Step n s (.point a op r) t →
      index n op < n ∧ s.phase a = .locked op ∧ t.phase a = .applied op r ∧
      (∀ b, Phase.holds n (index n op) (s.phase b) → b = a) ∧
      (∀ i, i ≠ index n op → t.tables i = s.tables i)) ∧
    (¬ s.quiet → ∀ p : Permit, ∃ e t, Step n s e t ∧ e.internal ∧
      (∀ b, Bounded s b → work s.phase b = work t.phase b + 1) ∧
      (∀ a op r, e = .point a op r →
        Exec (s.tables (index n op)) op p r (t.tables (index n op)))) ∧
    (∀ after, Close n s after → DrainedMap n s after) ∧
    ∃ suffix t after, History n (es ++ suffix) t ∧ (∀ e ∈ suffix, Event.internal e) ∧
      Linearizable ((es ++ suffix).filterMap visible) (contents n t.tables) ∧
      Close n t after ∧ DrainedMap n t after

def Certificate : Prop :=
  ∀ n alloc permit, let a := create n alloc permit
    (a.published = none ∧ a.freed = a.allocd ∧ a.unwound = a.initialized.reverse) ∨
    (a.published = some initial ∧ WidthOK n ∧ alloc = true ∧
      (∀ i, i < n → permit i = true) ∧ a.initialized = List.range n ∧
      a.unwound = [] ∧ a.allocd = true ∧ a.freed = false ∧ MapGuarantee n)

theorem drains {n : Nat} {s : State} {after : Tables} (h : Safe n s) (e : Close n s after) :
    DrainedMap n s after :=
  ⟨e.1,(close_locks e).1,(close_safe h e).2,fun _ run => released_once run⟩

theorem guarantee {n : Nat} (width : WidthOK n) : MapGuarantee n := by
  intro es s hist
  have h := safe hist
  refine ⟨h,linearizable hist,per_call hist,fun _ op _ _ step => ⟨routed width.1 op,owner hist step⟩,
    ?_,fun _ close => drains h close,?_⟩
  · intro active p
    obtain ⟨e,t,step,internal,permit⟩ := progress h active p
    exact ⟨e,t,step,internal,fun _ bound => (decreases bound step internal).2,permit⟩
  · obtain ⟨tail,t,last,quiet,inner⟩ := drain hist
    obtain ⟨after,close⟩ := can_close (safe last) quiet
    exact ⟨tail,t,after,last,inner,linearizable last,close,drains (safe last) close⟩

theorem verified : Certificate := by
  intro n alloc permit
  rcases startup_safe n alloc permit with ⟨openOK,width,yes,all,locks,u,a,f⟩|failed
  · exact .inr ⟨openOK,width,yes,all,locks,u,a,f,guarantee width⟩
  · exact .inl failed

end CM

#print axioms CM.empty_good
#print axioms CM.empty_view
#print axioms CM.view_maps
#print axioms CM.view_missing
#print axioms CM.exists_exec
#print axioms CM.refines
#print axioms CM.put_failure
#print axioms CM.exists_destroy
#print axioms CM.destroyed
#print axioms CM.routed
#print axioms CM.start_safe
#print axioms CM.preservation
#print axioms CM.safe
#print axioms CM.serialized
#print axioms CM.per_call
#print axioms CM.linearizable
#print axioms CM.owner
#print axioms CM.protected_table
#print axioms CM.commute
#print axioms CM.overlap
#print axioms CM.failed_point
#print axioms CM.progress
#print axioms CM.finite_ids
#print axioms CM.decreases
#print axioms CM.drain_bound
#print axioms CM.drain
#print axioms CM.size_safe
#print axioms CM.unwind_order
#print axioms CM.initialized_prefix
#print axioms CM.startup_safe
#print axioms CM.startup_success
#print axioms CM.startup_denied
#print axioms CM.startup_skipped
#print axioms CM.can_close
#print axioms CM.tear_order
#print axioms CM.tear_destroy
#print axioms CM.close_safe
#print axioms CM.close_locks
#print axioms CM.released_once
#print axioms CM.drains
#print axioms CM.guarantee
#print axioms CM.verified
