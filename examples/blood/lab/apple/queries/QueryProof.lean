import QuerySource

namespace CLean.Queries

theorem hit_exact (p : Plan) (h : Safe p) (t k : Span) (a b i : Nat)
    (ha : a < k.n) (hb : b < k.n) : Hit p t k a b i ↔ At t k i := by
  have confirm : Confirm p t k i ↔ At t k i := by
    unfold Confirm
    split
    · rename_i fast
      simp only [Bool.and_eq_true, decide_eq_true_eq] at fast
      constructor
      · rintro ⟨live,head,tail⟩
        refine ⟨live, fun j hj => ?_⟩
        by_cases lo : j < 8
        · exact head j lo
        · have eq : k.n-8+(j-(k.n-8))=j := by omega
          simpa only [eq] using tail (j-(k.n-8)) (by omega)
      · rintro ⟨live,m⟩
        exact ⟨live,fun j _ => m j (by omega),fun j _ => m _ (by omega)⟩
    · exact Iff.rfl
  rw [Hit, confirm]
  refine ⟨And.right, fun m => ⟨?_,m⟩⟩
  have exactProbe : Probe t k a b i := ⟨m.2 a ha, m.2 b hb⟩
  simp only [Window, h.step]
  split
  · refine ⟨h.mandatory, ?_, exactProbe⟩
    split
    · exact exactProbe
    · refine ⟨i%64/16, by omega, i%16, by omega, ?_⟩
      rw [show i/64*64+16*(i%64/16)+i%16=i by omega]
      exact exactProbe
  · exact exactProbe.1

private theorem earliest (f : Nat → Prop) (i : Nat) (h : f i) : ∃ j, First f j := by
  classical
  by_cases e : ∃ j, j < i ∧ f j
  · obtain ⟨j, hj, m⟩ := e
    exact earliest f j m
  · exact ⟨i, h, fun j m => Nat.le_of_not_lt fun lt => e ⟨j, lt, m⟩⟩
termination_by i

private theorem offset (w : Nat) (h : 6 ≤ w) (x : Pos) : index w x < w := by
  cases x <;> simp only [index] <;> omega

theorem count_exact (p : Plan) (h : Safe p) (ts : List Span) (l : Span) (r : Option Span)
    (w : 6 ≤ l.n) (rw : ∀ k ∈ r, 0 < k.n) : scan p ts l r = reference ts l r := by
  have same (t : Span) : Chosen p t l r ↔ Accepted t l r := by
    have left (i : Nat) := hit_exact p h t l _ _ i (offset _ w p.a) (offset _ w p.b)
    have right (i j : Nat) (ij : i ≤ j) : Follows t r j → Remaining p t r i := by
      cases r with
      | none => exact id
      | some k =>
        have live := rw k (by simp)
        rintro ⟨x, hx, hx'⟩
        exact ⟨x,by omega,(hit_exact p h t k _ _ x live (by omega)).mpr hx'⟩
    simp only [Chosen, h.nonoverlap, ↓reduceIte]
    constructor
    · rintro ⟨i, hi, rest⟩
      refine ⟨i, (left i).mp hi.1, ?_⟩
      cases r with
      | none => trivial
      | some k =>
        obtain ⟨j, hj, x⟩ := rest
        have live := rw k (by simp)
        exact ⟨j,hj,(hit_exact p h t k _ _ j live (by omega)).mp x⟩
    · rintro ⟨i,m,rest⟩
      obtain ⟨j,hj⟩ := earliest _ _ ((left i).mpr m)
      have ji := hj.2 _ ((left i).mpr m)
      exact ⟨j,hj,right _ _ (by omega) rest⟩
  unfold scan reference
  congr 2
  funext t
  by_cases m : Chosen p t l r
  · simp [m,(same t).mp m]
  · simp [m,mt (same t).mpr m]

private theorem small (d : Digits) : value d < 10^d.length := by
  induction d with
  | nil => decide
  | cons a d ih =>
    simp only [value, List.length_cons, Nat.pow_succ]
    have := Nat.mul_le_mul_right (10^d.length) (show a.val ≤ 9 by omega)
    omega

private theorem shorter (x y : Token) (lt : x.digits.length < y.digits.length) :
    value x.digits < value y.digits := by
  have hx := x.valid
  have lo := small x.digits
  cases e : y.digits with
  | nil => simp [e] at lt
  | cons a d =>
    rw [e, List.length_cons] at lt
    have nz := y.canonical a d e (by intro hh; rw [hh, List.length_nil] at lt; omega)
    have large := Nat.pow_le_pow_right (n:=10) (by decide) (show x.digits.length ≤ d.length by omega)
    have := Nat.mul_le_mul_right (10^d.length) nz
    rw [value]
    omega

private theorem lexical (x y : Digits) (len : x.length = y.length) :
    lexGE true x y = decide (value y ≤ value x) := by
  induction x generalizing y with
  | nil =>
    cases y <;> simp_all [lexGE, value]
  | cons a xs ih =>
    cases y with
    | nil => simp at len
    | cons b ys =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      simp only [lexGE, value, len]
      split
      · subst b
        simp [ih _ len]
      · rename_i ne
        have u := small xs
        rw [len] at u
        have v := small ys
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · intro lt
          have m := Nat.mul_le_mul_right (10^ys.length) (show b.val + 1 ≤ a.val from lt)
          rw [Nat.succ_mul] at m
          omega
        · intro ge
          apply Classical.byContradiction
          intro hn
          have m := Nat.mul_le_mul_right (10^ys.length) (show a.val + 1 ≤ b.val by omega)
          rw [Nat.succ_mul] at m
          omega

theorem comparison (p : Plan) (h : Safe p) (x limit : Token) :
    selected p x limit = decide (value limit.digits ≤ value x.digits) := by
  simp only [selected, h.equal]
  split
  · exact lexical _ _ (by assumption)
  · by_cases lt : limit.digits.length < x.digits.length
    · have := shorter _ _ lt
      simp [lt, Nat.le_of_lt this]
    · have := shorter x limit (by omega)
      simp [lt, Nat.not_le.mpr this]

theorem projection (p : Plan) (h : Safe p) (rs : List Row) (limit : Token) :
    emitRows p limit rs = refRows rs limit := by
  induction rs with
  | nil => simp [emitRows,refRows]
  | cons r rs ih =>
    simp only [emitRows, ih, refRows, List.all_cons, List.filter_cons, h.output, comparison p h]
    cases r.validated <;> cases rs.all Row.validated <;>
      by_cases m : value limit.digits ≤ value r.token.digits <;> simp [m]

theorem certify (p : Plan) (h : Safe p) : Correct p := by
  refine ⟨?_, hit_exact p h, count_exact p h, ?_, ?_, ?_, comparison p h, projection p h⟩
  · simp only [h.load, h.step]
    intros
    omega
  · intro x
    rw [h.alphabet]
    have all : ∀ i : Fin 256, let b := UInt8.ofFin i
        ((b-32).toNat < 95 ↔ 32 ≤ b.toNat ∧ b.toNat < 127) ∧
        ((b-48).toNat < 10 ↔ 48 ≤ b.toNat ∧ b.toNat ≤ 57) := by decide +kernel
    exact all x.toFin
  · simp only [h.packing]
    intros
    omega
  · intros
    omega

end CLean.Queries
