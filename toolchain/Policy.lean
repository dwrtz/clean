
open CLean.Proc

def count (s : State) := (s.word "cursor").toNat
def code (s : State) (i : Nat) := (s.cell "codes" i).toNat

/-- Every code selects an allowed, initially unused axiom and no two
    distinct entries in the prefix select the same axiom. -/
def Allowed (s : State) (n : Nat) : Prop :=
  ∀ i, i < n → code s i < 3 ∧ s.cell "used" (code s i) = 0 ∧
    ∀ j, i < j → j < n → code s i ≠ code s j

def step (s : State) : State :=
  let id := code s (count s)
  if id < 3 ∧ s.cell "used" id = 0 then s.write "used" id 1 else s.set "ok" 0

theorem cl_check_code_spec : Total Translation.program cl_check_code
    (fun s => count s < s.size "codes" ∧ 3 ≤ s.size "used") (fun s u => u = step s) := by
  rintro s ⟨hi,hu⟩
  have load : Expr.eval s (.get "codes" (.field "cursor")) = some (s.cell "codes" (count s)) := by
    change (if count s < s.size "codes" then _ else _) = _
    rw [if_pos hi]
    rfl
  have first : Guard.eval ⟨.lt,.get "codes" (.field "cursor"),.lit 3⟩ s =
      some (decide (code s (count s) < 3)) := by
    simp only [Guard.eval,load]
    change some (decide (s.cell "codes" (count s) < 3)) = _
    simp only [UInt64.lt_iff_toNat_lt]
    rfl
  refine ⟨step s, ?_, rfl⟩
  by_cases h : code s (count s) < 3
  · rw [decide_eq_true h] at first
    have bound := Nat.lt_of_lt_of_le h hu
    have next : Guard.eval ⟨.eq,.get "used" (.get "codes" (.field "cursor")),.lit 0⟩ s =
        some (s.cell "used" (code s (count s)) == 0) := by
      have read : Expr.eval s (.get "used" (.get "codes" (.field "cursor"))) =
          some (s.cell "used" (code s (count s))) := by
        rw [Expr.eval, load]
        change (if code s (count s) < s.size "used" then _ else _) = _
        rw [if_pos bound]
        rfl
      simp only [Guard.eval,read]
      rfl
    by_cases fresh : s.cell "used" (code s (count s)) = 0
    · simp only [step,if_pos (And.intro h fresh)]
      simp [fresh] at next
      exact .seq (.yes first (.seq (.yes next (.seq (.store load bound rfl) .skip)) .skip)) .skip
    · simp [step,fresh]
      rw [show (s.cell "used" (code s (count s)) == 0) = false from by simp [fresh]] at next
      exact .seq (.yes first (.seq (.no next (.seq (.assign rfl) .skip)) .skip)) .skip
  · rw [decide_eq_false h] at first
    simp [step,h]
    exact .seq (.no first (.seq (.assign rfl) .skip)) .skip

private theorem extend (s : State) (n : Nat) :
    Allowed s (n+1) ↔
      (code s n < 3 ∧ s.cell "used" (code s n) = 0) ∧
      (Allowed s n ∧ ∀ i < n, code s i ≠ code s n) := by
  constructor
  · intro h
    have last := h n (by omega)
    refine ⟨⟨last.1,last.2.1⟩,?_,?_⟩
    · intro i hi
      have a := h i (by omega)
      exact ⟨a.1,a.2.1,fun j hj hjn => a.2.2 j hj (by omega)⟩
    · exact fun i hi => (h i (by omega)).2.2 n hi (by omega)
  · rintro ⟨⟨last,avail⟩,h,other⟩ i hi
    by_cases eq : i = n
    · subst i
      exact ⟨last,avail,by intros; omega⟩
    · have lt : i < n := by omega
      have a := h i lt
      refine ⟨a.1,a.2.1,?_⟩
      intro j ij jn
      by_cases eq : j = n
      · subst j; exact other i lt
      · exact a.2.2 j ij (by omega)

private theorem written (s : State) (n id : Nat) :
    Allowed (s.write "used" id 1) n ↔ Allowed s n ∧ ∀ i < n, code s i ≠ id := by
  unfold Allowed
  simp only [code, State.write, show ("codes" = "used") = False from by decide, false_and,
    ↓reduceIte, true_and]
  constructor
  · intro h
    constructor
    · intro i hi
      have a := h i hi
      split at a <;> simp_all
    · intro i hi same
      have a := (h i hi).2.1
      rw [if_pos same] at a
      contradiction
  · rintro ⟨h,other⟩ i hi
    rw [if_neg (other i hi)]
    exact h i hi

private def test : Guard := ⟨.ne,.field "cursor",.lit 0⟩
private def body : Stmt :=
  .seq (.assign "cursor" (.bin .sub (.field "cursor") (.lit 1))) (.seq (.call "cl_check_code") .skip)

def Ready (s : State) := count s ≤ s.size "codes" ∧ 3 ≤ s.size "used"

def Frame (s t : State) : Prop :=
  s.size = t.size ∧ (∀ x j, x ≠ "used" ∨ j ≥ 3 → t.cell x j = s.cell x j) ∧
    (∀ x, x ≠ "cursor" → x ≠ "ok" → t.word x = s.word x)

private theorem step_info (s : State) :
    count (step s) = count s ∧ Frame s (step s) ∧
    ((step s).word "ok" = 1 ∧ Allowed (step s) (count s) ↔
     s.word "ok" = 1 ∧ Allowed s (count s + 1)) := by
  unfold step
  dsimp only
  rw [extend]
  split
  next h =>
    rw [written]
    refine ⟨rfl,⟨rfl,?_,fun _ _ _ => rfl⟩,?_⟩
    · intro x j out
      simp only [State.write,if_neg (show ¬(x = "used" ∧ j = code s (count s)) by
        have := h.1; grind)]
    · change s.word "ok" = 1 ∧ _ ↔ _
      exact ⟨fun a => ⟨a.1,h,a.2⟩,fun a => ⟨a.1,a.2.2⟩⟩
  next h =>
    refine ⟨rfl,⟨rfl,fun _ _ _ => rfl,?_⟩,?_⟩
    · intro x _ ne
      simp [State.set,ne]
    · simp [State.set,h]

private theorem run (n : Nat) (s : State) (h : count s = n) (ready : Ready s) :
    ∃ t, Runs Translation.program (.loop test body) s t ∧ Frame s t ∧ count t = 0 ∧
      (t.word "ok" = 1 ↔ s.word "ok" = 1 ∧ Allowed s n) := by
  induction n generalizing s with
  | zero =>
    have zero : s.word "cursor" = 0 := UInt64.toNat_inj.mp h
    have stop : test.eval s = some false := by
      change some (s.word "cursor" != (0 : UInt64)) = some false
      simp [zero]
    exact ⟨s,.stop stop,⟨rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩,h,by simp [Allowed]⟩
  | succ n ih =>
    have nz : s.word "cursor" ≠ 0 := fun he => Nat.succ_ne_zero n (h.symm.trans (UInt64.toNat_inj.mpr he))
    have go : test.eval s = some true := by
      change some (s.word "cursor" != (0 : UInt64)) = some true
      simp [nz]
    let u := s.set "cursor" (s.word "cursor" - 1)
    have pred : count u = n := by
      change (s.word "cursor" - 1).toNat = n
      unfold count at h
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h]; exact Nat.succ_le_succ (Nat.zero_le n))]
      rw [h]
      change n+1-1=n
      omega
    have bound : count u < u.size "codes" := by
      rw [pred]
      exact Nat.le_trans (Nat.le_of_eq h.symm) ready.1
    have tick := cl_check_code_spec.call (name := "cl_check_code") (by rfl)
    obtain ⟨_,call,rfl⟩ := tick u ⟨bound,ready.2⟩
    obtain ⟨same,frame,accept⟩ := step_info u
    have smaller := same.trans pred
    have next : Ready (step u) := by
      unfold Ready
      rw [same,← frame.1]
      exact ⟨Nat.le_of_lt bound,ready.2⟩
    obtain ⟨t,rest,stable,zero,result⟩ := ih _ smaller next
    refine ⟨t,.step go (.seq (.assign rfl) (.seq call .skip)) rest,⟨frame.1.trans stable.1,?_,?_⟩,zero,?_⟩
    · intro x j out
      exact (stable.2.1 x j out).trans (frame.2.1 x j out)
    · intro x other ne
      rw [stable.2.2 x other ne,frame.2.2 x other ne]
      simp [u, State.set,other]
    · rw [pred] at accept
      exact result.trans accept

theorem cl_policy_spec : Total Translation.program cl_policy Ready
    (fun s t => Frame s t ∧ count t = 0 ∧ (t.word "ok" = 1 ↔ Allowed s (count s))) := by
  intro s ready
  let u := s.set "ok" 1
  obtain ⟨t,loop,stable,zero,result⟩ := run (count s) u rfl ready
  refine ⟨t,.seq (.assign rfl) (.seq loop .skip),⟨stable.1,stable.2.1,?_⟩,zero,?_⟩
  · intro x other ne
    rw [stable.2.2 x other ne]
    simp [u, State.set,ne]
  · exact result.trans (and_iff_right (show u.word "ok" = 1 from rfl))
