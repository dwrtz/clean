
namespace Vec

-- The bit is consulted only on an allocation attempt. Quantifying over lists
-- covers every pattern of allocator responses and every finite client trace.
inductive Op where
  | reserve (count : Nat) (grant : Bool)
  | resize (count : Nat) (val : Word) (grant : Bool)
  | push (val : Word) (grant : Bool)
  | pop
  | destroy

def execute (p : Program) (s : State) : Op → Option Reply
  | .reserve k g => reserve p s k g
  | .resize k x g => resizeRun p s k x g
  | .push x g => push p s x g
  | .pop => pop p s
  | .destroy => (destroy p s).map yes

def post (s : State) : Op → Reply
  | .reserve k g => reserveSpec s k g
  | .resize k x g => resizeSpec s k x g
  | .push x g => pushSpec s x g
  | .pop => popSpec s
  | .destroy => yes (empty s.pool.issued)

structure API (p : Program) : Prop where
  start : ∀ e, init p (vacated e) = empty e ∧ Valid (empty e)
  step : ∀ s, Valid s → ∀ op,
    execute p s op = some (post s op) ∧ Sound s (post s op)
  close : ∀ s, Valid s → destroy p s = some (empty s.pool.issued)

theorem implementation (mode : Nat) (inv : HasCopyInvariant) : API (policy mode) := by
  refine ⟨init_correct mode, ?_, destroy_correct mode⟩
  intro s h op
  cases op with
  | reserve k g => exact ⟨reserve_correct mode inv s h k g, (reserve_post s h k g).1⟩
  | resize k x g => exact resize_correct mode inv s h k x g
  | push x g => exact push_correct mode inv s h x g
  | pop => exact pop_correct mode s h
  | destroy =>
    simp only [execute, destroy_correct mode s h, post]
    exact ⟨rfl, valid_empty _, by simp [yes]⟩

-- Sufficient rule for this restricted AST profile. All effects are fixed by
-- the recognizer except these operands and choices. The API above is independent of them.
theorem certify (p : Program)
    (len0 : p.initLen = 0) (cap0 : p.initCap = 0)
    (d : p.destroyFrees = 1) (r : p.reserveFrees = 1)
    (c : p.copyStep = 1) (f : p.fillStep = 1)
    (oom : p.oomSuccess = false) (initial : p.initial = 4) (factor : p.factor = 2)
    (popEmpty : p.popEmpty = false) (live : p.early = false)
    (prefixOnly : p.tail = false) (progress : p.refuse = false)
    (inv : HasCopyInvariant) : API p := by
  have same : p = policy p.cutoff := by
    cases p
    simp_all [policy]
  exact Eq.mpr (congrArg API same) (implementation p.cutoff inv)

def history (p : Program) : State → List Op → Option State
  | s, [] => some s
  | s, op :: rest =>
    match execute p s op with
    | none => none
    | some reply => history p reply.after rest

def reference : State → List Op → State
  | s, [] => s
  | s, op :: rest => reference (post s op).after rest

theorem histories (p : Program) (api : API p) (s : State) (h : Valid s) (ops : List Op) :
    history p s ops = some (reference s ops) ∧ Valid (reference s ops) := by
  induction ops generalizing s with
  | nil => exact ⟨rfl,h⟩
  | cons op ops ih =>
    rcases api.step s h op with ⟨step, valid, _⟩
    rw [history, step, reference]
    exact ih _ valid

def lifetime (p : Program) (ops : List Op) : Option State :=
  (history p (init p (vacated 0)) ops).bind (destroy p)

theorem no_leak (p : Program) (api : API p) (ops : List Op) :
    let t := reference (empty 0) ops
    lifetime p ops = some (empty t.pool.issued) ∧
    (empty t.pool.issued).pool.live = [] ∧
    (empty t.pool.issued).pool.released = t.pool.issued := by
  have start := api.start 0
  rcases histories p api (empty 0) start.2 ops with ⟨run, valid⟩
  dsimp only
  rw [lifetime, start.1, run]
  exact ⟨api.close _ valid, rfl, rfl⟩

theorem failed_command (p : Program) (api : API p) (s : State) (h : Valid s)
    (op : Op) (r : Reply) (run : execute p s op = some r) (failure : r.ok = false) :
    r.after = s ∧ r.out = none := by
  have correct := api.step s h op
  have eq := Option.some.inj (run.symm.trans correct.1)
  have same : r = no s := eq.trans (correct.2.2 (eq ▸ failure))
  rw [same]
  exact ⟨rfl, rfl⟩

-- Concrete allocation limit, including the full-vector growth refusal case.
theorem oversized_push (p : Program) (api : API p) (s : State) (h : Valid s)
    (full : s.len = s.cap) (large : maxCap / 2 < s.cap) (x : Word) (g : Bool) :
    execute p s (.push x g) = some (no s) := by
  rw [(api.step s h _).1, post, pushSpec, if_neg (by omega),
      if_neg (show ¬(2*s.cap ≤ maxCap ∧ g = true) by omega)]

theorem no_memory (p : Program) (api : API p) (s : State) (h : Valid s)
    (x : Word) (full : s.len = s.cap) (k : Nat) (grow : s.cap < k) :
    execute p s (.push x false) = some (no s) ∧
    execute p s (.reserve k false) = some (no s) ∧
    execute p s (.resize k x false) = some (no s) := by
  have gt : ¬k ≤ s.cap := by omega
  rw [(api.step s h _).1, (api.step s h (.reserve k false)).1,
    (api.step s h (.resize k x false)).1]
  simp [post, pushSpec, full, resizeSpec, reserveSpec, gt, no]

-- For positive-capacity successful growth, both buffers coexist during
-- copying. Counting only requested payload, c + 2c words means 12c bytes.
theorem simultaneous_payload (c : Nat) (h : c ≤ maxCap/2) :
    4 * (c + growth c) = (if c = 0 then 16 else 12*c) ∧
    growth c ≤ maxCap := by
  have b := (grow_bounds c h).2.1
  refine ⟨?_, b⟩
  unfold growth
  split <;> omega

-- Sum the requested bytes attached to the actual live IDs at each of
-- the three possible ownership states in a successful growth.
def requested (s : State) (k : Nat) (pool : Pool) : Nat :=
  (pool.live.map (fun id => if id = s.pool.issued then 4*k else 4*s.cap)).sum

theorem peak_payload (mode : Nat) (inv : HasCopyInvariant) (s : State) (h : Valid s) (full : s.len = s.cap)
    (small : s.cap ≤ maxCap/2) (x : Word) :
    let k := growth s.cap
    let t := appended (move s k) x
    execute (policy mode) s (.push x true) = some (yes t) ∧
      retire s.ptr 1 (allocate s.pool) = some t.pool ∧
      [requested s k s.pool, requested s k (allocate s.pool), requested s k t.pool].foldl
        Nat.max 0 = (if s.cap = 0 then 16 else 12*s.cap) := by
  dsimp only
  have validStep := ((implementation mode inv).step s h (.push x true)).1
  rw [validStep, post, pushSpec, if_neg (by omega),
    if_pos (show 2*s.cap ≤ maxCap ∧ true = true from ⟨by omega,rfl⟩)]
  refine ⟨rfl, release_after_copy s h, ?_⟩
  cases hp : s.ptr with
  | none =>
    have z := h.shape.mp hp
    simp [requested, allocate, move, appended, singleton, h.ownership, hp, z, growth]
  | some p =>
    have older := h.age p hp
    have nz : s.cap ≠ 0 := fun z => by have := h.shape.mpr z; simp [hp] at this
    simp [requested, allocate, move, appended, singleton, h.ownership, hp,
          Nat.ne_of_lt older, growth, nz]
    omega

end Vec
