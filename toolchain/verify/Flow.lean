/- Structured, intraprocedural call traces. No bound on loop iteration count.
   The extractor supplies direct calls and conservative expression footprints. -/
namespace CLean.Flow

inductive Code where
  | call (name : String)
  | may (names : List String)
  | seq (first rest : Code)
  | either (yes no : Code)
  | loop (body : Code)
  | ret | stop | cut
  deriving Repr

abbrev Unit := List (String × Code)

inductive Exit where
  | normal | returned | stopped | jump
  deriving DecidableEq

/-- A finite execution. Expression calls may occur in any order, with any
    multiplicity, or be skipped. A jump conservatively permits both break
    and continue. Failure may terminate an execution at any point. -/
inductive Run : Code → List String → Exit → Prop where
  | fail : Run c [] .stopped
  | call : Run (.call f) [f] .normal
  | may : (∀ f ∈ xs, f ∈ fs) → Run (.may fs) xs .normal
  | ret : Run .ret [] .returned
  | cut : Run .cut [] .jump
  | seq : Run a xs .normal → Run b ys e → Run (.seq a b) (xs ++ ys) e
  | leave : Run a xs e → e ≠ .normal → Run (.seq a b) xs e
  | yes : Run a xs e → Run (.either a b) xs e
  | no : Run b xs e → Run (.either a b) xs e
  | zero : Run (.loop a) [] .normal
  | again : Run a xs e → (e = .normal ∨ e = .jump) → Run (.loop a) ys k →
      Run (.loop a) (xs ++ ys) k
  | escape : Run a xs e → (e = .returned ∨ e = .stopped) → Run (.loop a) xs e

structure Rule where
  prior : String
  count : Nat
  target : Option String

/-- A target of none denotes *every* normal exit, explicit or implicit. -/
def Rule.allows (r : Rule) (n : Nat) (f : Option String) : Bool :=
  r.target != f || decide (r.count ≤ n)

def Rule.step (r : Rule) (n : Nat) (f : String) := if f == r.prior then n+1 else n

def Safe (r : Rule) : Nat → List String → Exit → Prop
  | n, [], e => e = .stopped ∨ e = .jump ∨ r.allows n none = true
  | n, f::xs, e => r.allows n (some f) = true ∧ Safe r (r.step n f) xs e

/-- Lower bound after a fallthrough. Non-fallthrough edges establish any
    required bound for unreachable code, while ret checks the exit itself. -/
def check (r : Rule) (n : Nat) : Code → Bool × Nat
  | .call f => (r.allows n (some f), r.step n f)
  | .may fs => (fs.all fun f => r.allows n (some f), n)
  | .ret => (r.allows n none, r.count)
  | .stop | .cut => (true, r.count)
  | .seq a b =>
    let x := check r n a
    let y := check r x.2 b
    (x.1 && y.1, y.2)
  | .either a b =>
    let x := check r n a
    let y := check r n b
    (x.1 && y.1, min x.2 y.2)
  | .loop a => ((check r n a).1, n)

private theorem mono {r : Rule} {f : Option String} {i j : Nat} (h : i ≤ j)
    (ok : r.allows i f) : r.allows j f := by
  simp [Rule.allows] at *
  exact ok.imp_right (fun a => Nat.le_trans a h)

private theorem more (r : Rule) (i : Nat) (f : String) : i ≤ r.step i f := by
  unfold Rule.step
  split <;> omega

private theorem stronger {r : Rule} {e : Exit} {xs : List String} {i j : Nat}
    (le : i ≤ j) (h : Safe r i xs e) : Safe r j xs e := by
  induction xs generalizing i j with
  | nil => simp only [Safe] at *; exact h.imp_right (Or.imp_right (mono le))
  | cons f xs ih =>
    rw [Safe] at *
    exact ⟨mono le h.1, ih (by unfold Rule.step; split <;> omega) h.2⟩

private theorem soundAux {c : Code} {xs : List String} {e : Exit} (run : Run c xs e)
    (r : Rule) {i j : Nat} (ok : (check r i c).1) (le : i ≤ j)
    {tail : List String} {k : Exit}
    (cont : e = .normal → Safe r (check r i c).2 tail k) :
    Safe r j (xs ++ if e = .normal then tail else []) (if e = .normal then k else e) := by
  induction run generalizing i j tail k with
  | fail => simp [Safe]
  | call =>
    simp only [List.cons_append,List.nil_append,if_true,Safe]
    exact ⟨mono le ok, stronger (by simp only [check]; unfold Rule.step; split <;> omega) (cont rfl)⟩
  | @may xs fs mem =>
    simp only [check,List.all_eq_true] at ok
    simp only [if_true]
    induction xs generalizing j with
    | nil => exact stronger le (cont rfl)
    | cons f xs ih =>
      rw [List.cons_append,Safe]
      exact ⟨mono le (ok f (mem f (by simp))),
        ih (fun g h => mem g (by simp [h])) (Nat.le_trans le (more r j f))⟩
  | ret => simp only [reduceCtorEq, if_false, List.append_nil, Safe]; exact .inr (.inr (mono le ok))
  | cut => simp [Safe]
  | @seq a xs b ys e _ _ ia ib =>
    simp only [check, Bool.and_eq_true] at ok
    rw [List.append_assoc]
    have h := ia ok.1 le (tail := ys ++ if e = .normal then tail else [])
      (k := if e = .normal then k else e) (fun _ => ib ok.2 (Nat.le_refl _) cont)
    simpa only [if_true] using h
  | @leave a xs e b _ ne ih =>
    simp only [check, Bool.and_eq_true] at ok
    exact ih ok.1 le (fun h => False.elim (ne h))
  | yes _ ih =>
    simp only [check, Bool.and_eq_true] at ok cont
    exact ih ok.1 le (fun h => stronger (Nat.min_le_left _ _) (cont h))
  | no _ ih =>
    simp only [check, Bool.and_eq_true] at ok cont
    exact ih ok.2 le (fun h => stronger (Nat.min_le_right _ _) (cont h))
  | zero => simpa using stronger le (cont rfl)
  | @again a xs e ys l headRun jump _ ia ib =>
    rw [List.append_assoc]
    have rest := ib ok le cont
    have body := ia (i := i) ok le (tail := []) (k := .jump) (fun _ => by simp [Safe])
    have step : Safe r j xs .jump := by rcases jump with rfl|rfl <;> simpa using body
    clear ia ib body le ok cont
    clear headRun
    induction xs generalizing j with
    | nil => exact rest
    | cons f xs ih =>
      rw [Safe] at step
      rw [List.cons_append, Safe]
      exact ⟨step.1, ih (stronger (more r j f) rest) step.2⟩
  | escape _ esc ih =>
    simp only [check] at ok
    exact ih ok le (fun h => by simp [h] at esc)

def accepts (r : Rule) (c : Code) : Bool :=
  let result := check r 0 c
  result.1 && r.allows result.2 none

theorem sound {r : Rule} {c : Code} (h : accepts r c) {xs : List String} {e : Exit}
    (run : Run c xs e) : Safe r 0 xs e := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  simpa using soundAux run r a (Nat.le_refl _) (tail := []) (k := e)
    (fun _ => by rw [Safe]; exact .inr (.inr b))

/-- At each targeted call, the *strict* prefix contains the required
    number of predecessor calls. Calls in an untaken branch cannot help. -/
theorem before {prior target : String} {n : Nat} {c : Code}
    (checked : accepts ⟨prior,n,some target⟩ c) {xs ys : List String} {e : Exit}
    (run : Run c (xs ++ target :: ys) e) : n ≤ xs.count prior := by
  have aux : ∀ (zs : List String) (i : Nat),
      Safe ⟨prior,n,some target⟩ i (zs ++ target :: ys) e → n ≤ i + zs.count prior := by
    intro zs
    induction zs with
    | nil => simp [Safe, Rule.allows]; grind
    | cons f zs ih =>
      intro i h
      rw [List.cons_append, Safe] at h
      have b := ih _ h.2
      simp only [Rule.step, List.count_cons] at *
      by_cases eq : f = prior <;> simp [eq, Ne.symm] at b ⊢ <;> omega
  simpa using aux xs 0 (sound checked run)

theorem completed {prior : String} {n : Nat} {c : Code} (checked : accepts ⟨prior,n,none⟩ c)
    {xs : List String} {e : Exit} (run : Run c xs e) (ok : e = .normal ∨ e = .returned) :
    n ≤ xs.count prior := by
  have aux : ∀ (zs : List String) (i : Nat), Safe ⟨prior,n,none⟩ i zs e →
      n ≤ i + zs.count prior := by
    intro zs
    induction zs with
    | nil => rcases ok with rfl | rfl <;> simp [Safe, Rule.allows]
    | cons f zs ih =>
      intro i h
      rw [Safe] at h
      have b := ih _ h.2
      simp only [Rule.step, List.count_cons] at *
      by_cases eq : f = prior <;> simp [eq, Ne.symm] at b ⊢ <;> omega
  simpa using aux xs 0 (sound checked run)

def permits (allowed : String → Bool) : Code → Bool
  | .call f => allowed f
  | .may fs => fs.all allowed
  | .loop a => permits allowed a
  | .seq a b | .either a b => permits allowed a && permits allowed b
  | _ => true

theorem confined {allowed : String → Bool} {c : Code} {xs : List String} {e : Exit}
    (run : Run c xs e) (h : permits allowed c) : ∀ f ∈ xs, allowed f := by
  induction run <;> simp only [permits, Bool.and_eq_true, List.all_eq_true, List.mem_append,
    List.mem_singleton, List.not_mem_nil] at * <;> grind

def rules (unit : Unit) (name : String) (rs : List Rule) : Bool :=
  match unit.lookup name with
  | none => false
  | some body => rs.all fun r => accepts r body

theorem evidence {u : Unit} {name : String} {rs : List Rule} (h : rules u name rs) :
    ∃ body, u.lookup name = some body ∧ ∀ r ∈ rs, accepts r body := by
  unfold rules at h
  split at h <;> simp_all

def scope (u : Unit) (allowed : String → String → Bool) : Bool :=
  u.all fun (caller,body) => permits (allowed caller) body

theorem scope_sound {u : Unit} {allowed : String → String → Bool} (h : scope u allowed)
    {caller : String} {body : Code} (b : (caller,body) ∈ u)
    {xs : List String} {e : Exit} (run : Run body xs e) :
    ∀ f ∈ xs, allowed caller f := by
  exact confined run (List.all_eq_true.mp h (caller,body) b)

end CLean.Flow
