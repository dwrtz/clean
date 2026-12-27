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
