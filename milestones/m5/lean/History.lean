
namespace RingProof

inductive Op where
  | reserve (k : Nat) (grant : Bool)
  | write (xs : List Word) (grant : Bool)
  | read (n : Nat)
  | append (off n : Nat) (grant : Bool)
  | destroy

-- For write and append the source is a logical snapshot. A successful
-- reservation preserves every live word even when it replaces the buffer.
def putSpec (s : Ring) (xs : List Word) (g : Bool) : Reply :=
  let r := reserveSpec s (s.len+xs.length) g
  if r.ok then yes (store r.after xs) else no s

def post (s : Ring) : Op → Reply
  | .reserve k g => reserveSpec s k g
  | .write xs g => putSpec s xs g
  | .append off n g =>
    if off+n ≤ s.len then putSpec s ((s.xs.drop off).take n) g else no s
  | .read n =>
    if n > s.len then no s
    else if n = 0 then yes s
    else ⟨rest s n ((s.head+n)%s.cap),true,s.xs.take n⟩
  | .destroy => yes (blank s.pool.issued)

-- Gather from the new owner after reserve. Stores use the physical
-- representation established by store_words. Internal scalar reads and
-- writes are disjoint by append_disjoint, permitting snapshot semantics.
def put (p : Code) (s : Ring) (n : Nat) (g : Bool)
    (load : Ring → Option (List Word)) : Option Reply :=
  if n > limit - s.len then some (no s)
  else match reserve p s (s.len+n) g with
    | none => none
    | some r =>
      if r.ok then (load r.after).map (fun xs => yes (store r.after xs))
      else some (no s)

def execute (p : Code) (s : Ring) : Op → Option Reply
  | .reserve k g => reserve p s k g
  | .write xs g =>
    if xs.length = 0 then some (yes s) else
      put p s xs.length g (fun t => Vec.copy 1 xs (t.cap - t.len))
  | .append off n g =>
    if off > s.len ∨ n > s.len - off then some (no s)
    else put p s n g (fun t => gather p t off n false)
  | .read n =>
    if n > s.len then some (no s)
    else if n = 0 then some (yes s)
    else (gather p s 0 n (bulk p n)).map (fun xs =>
      ⟨rest s n (idx p.mask (s.head+n) s.cap),true,xs⟩)
  | .destroy => (Vec.retire s.ptr 1 s.pool).map (fun pool => yes ⟨Vec.init (Vec.policy 0) pool,0⟩)

theorem no_ok {s : Ring} (w : Well s) : Sound s (no s) := ⟨w,fun _ => rfl⟩

theorem put_ok (inv : Vec.HasCopyInvariant) (p : Code) (free : p.release = true)
    (s : Ring) (w : Well s) (xs : List Word) (n : Nat) (g : Bool)
    (len : xs.length = n) (load : Ring → Option (List Word))
    (ready : ∀ t : Ring, Well t → t.len = s.len → t.xs = s.xs → s.len+n ≤ t.cap →
      load t = some xs) :
    put p s n g load = some (putSpec s xs g) ∧ Sound s (putSpec s xs g) := by
  have bound := w.fits
  have space := w.own.space
  simp only [put,putSpec,len]
  by_cases large : n > limit - s.len
  · rw [if_pos large]
    have fail : reserveSpec s (s.len+n) g = no s := by
      rw [reserveSpec, if_neg (by omega), if_neg (by omega)]
    rw [fail]
    exact ⟨rfl,no_ok w⟩
  rw [if_neg large,reserve_ok inv p free s w]
  have facts := reserve_post s w (s.len+n) g
  generalize reserveSpec s (s.len+n) g = r at *
  obtain ⟨⟨ok,_⟩,contents,length,room⟩ := facts
  cases flag : r.ok with
  | false => simp only [flag,Bool.false_eq_true,↓reduceIte]; exact ⟨trivial,no_ok w⟩
  | true =>
    have enough := room flag
    have get := ready r.after ok length contents enough
    simp only [flag,↓reduceIte,get,Option.map_some]
    exact ⟨trivial,store_ok _ ok _ (by omega),by simp [yes]⟩

structure API (p : Code) : Prop where
  step : ∀ s, Well s → ∀ op, execute p s op = some (post s op) ∧ Sound s (post s op)

theorem certify (p : Code) (free : p.release = true) (inv : Vec.HasCopyInvariant) : API p := by
  constructor
  intro s w op
  have space := w.own.space
  have shape := w.own.initialized
  cases op with
  | reserve k g => exact ⟨reserve_ok inv p free s w k g,(reserve_post s w k g).1⟩
  | destroy =>
    rw [execute,Vec.release_current _ w.own]
    exact ⟨rfl,blank_ok _,by simp [post,yes]⟩
  | write xs g =>
    rw [execute,post]
    split
    next zero =>
      have e : xs = [] := List.eq_nil_of_length_eq_zero zero
      have same : store s [] = s := by simp [store]
      simp [e,putSpec,reserveSpec,space,yes,same,Sound,w]
    next positive =>
      apply put_ok inv p free s w xs xs.length g rfl
      intro t wt length _ room
      have b := wt.own.bytes
      exact Vec.copy_ok inv xs _ (by omega) (by omega)
  | append off n g =>
    rw [execute,post]
    by_cases range : off+n ≤ s.len
    · rw [if_neg (by omega),if_pos range]
      have k : ((s.xs.drop off).take n).length = n := by
        rw [List.length_take,List.length_drop]
        omega
      apply put_ok inv p free s w _ n g k
      intro t wt length contents _
      rw [gather_ok inv p t wt off n false (by omega),contents]
    rw [if_pos (by omega),if_neg range]
    exact ⟨rfl,no_ok w⟩
  | read n =>
    rw [execute,post]
    by_cases big : n > s.len
    · rw [if_pos big,if_pos big]
      exact ⟨rfl,no_ok w⟩
    rw [if_neg big,if_neg big]
    by_cases zero : n = 0
    · rw [if_pos zero,if_pos zero]
      exact ⟨rfl,w,by simp [yes]⟩
    have h := (nonzero w (by omega)).1
    rw [if_neg zero,if_neg zero,gather_ok inv p s w 0 n _ (by omega),
        List.drop_zero,idx_eq _ _ _ h]
    exact ⟨rfl,rest_ok _ w n _ (Nat.mod_lt _ (by omega)),by simp⟩

theorem failure_preserves (p : Code) (api : API p) (s : Ring) (w : Well s)
    (op : Op) (r : Reply) (exec : execute p s op = some r) (fail : r.ok = false) :
    r.after = s ∧ r.out = [] := by
  rcases api.step s w op with ⟨step,_,same⟩
  have eq := Option.some.inj (exec.symm.trans step)
  have noChange := eq.trans (same (eq ▸ fail))
  rw [noChange]
  exact ⟨rfl,rfl⟩

def history (p : Code) : Ring → List Op → Option Ring
  | s, [] => some s
  | s, op :: ops => (execute p s op).bind (fun r => history p r.after ops)

def fifo : Ring → List Op → Ring
  | s, [] => s
  | s, op :: ops => fifo (post s op).after ops

theorem histories (p : Code) (api : API p) (s : Ring) (w : Well s) (ops : List Op) :
    history p s ops = some (fifo s ops) ∧ Well (fifo s ops) := by
  induction ops generalizing s with
  | nil => exact ⟨rfl,w⟩
  | cons op ops ih =>
    obtain ⟨step,valid,_⟩ := api.step s w op
    rw [history,step,fifo]
    exact ih _ valid

def lifetime (p : Code) (ops : List Op) :=
  (history p (blank 0) ops).bind (fun t => (execute p t .destroy).map Reply.after)

theorem no_leak (p : Code) (api : API p) (ops : List Op) :
    lifetime p ops = some (blank (fifo (blank 0) ops).pool.issued) := by
  obtain ⟨run,valid⟩ := histories p api _ (blank_ok 0) ops
  simp only [lifetime,run,Option.bind_some, (api.step _ valid .destroy).1]
  rfl

-- A valid wrapped owner with two live elements and one allocation.
def wrapped : Ring := ⟨⟨some 0,2,4,[7,9],Vec.singleton 0⟩,3⟩
theorem wrapped_ok : Well wrapped := by
  refine ⟨?_,by change 4 ≤ limit; decide,Or.inr ⟨⟨2,rfl⟩,by decide,by decide⟩⟩
  constructor <;> simp [wrapped,Vec.maxCap,Vec.singleton]

theorem missing_free :
    let bad : Code := ⟨false,false,0,false⟩
    (execute bad wrapped (.reserve 5 true)).map (fun r => r.after.pool.live) = some [1,0] ∧
    ¬ API bad := by
  dsimp only
  refine ⟨by decide,fun api => ?_⟩
  have eq := (api.step wrapped wrapped_ok (.reserve 5 true)).1
  have err := congrArg (fun x => x.map (fun r => r.after.pool.live)) eq
  exact (by decide : some [1,0] ≠ some ([1] : List Nat)) err

end RingProof
