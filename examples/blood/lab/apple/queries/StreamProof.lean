import QueryProof
import StreamSpec

namespace CLean.Queries.Stream

theorem seek_first (n lo : Nat) (f : Nat → Prop) (ok : lo ≤ n) :
    Earliest n lo f (seek n lo f) := by
  rw [seek]
  split
  · split
    · exact ⟨Nat.le_refl _, ok, fun _ => by assumption, fun j l _ _ => l⟩
    · rename_i neg
      obtain ⟨a,b,c,d⟩ := seek_first n (lo+1) f (by omega)
      refine ⟨by omega,b,c,fun j l r hit => d j ?_ r hit⟩
      have : lo ≠ j := by rintro rfl; contradiction
      omega
  · exact ⟨ok,Nat.le_refl _,fun lt => by omega,fun j l r _ => by omega⟩
termination_by n-lo

private theorem unchanged (f : Nat → Prop) (lo new n : Nat) (inc : lo ≤ new)
    (ok : new ≤ seek n lo f) : seek n new f = seek n lo f := by
  have live : lo ≤ n := by
    by_cases l : lo < n
    · omega
    · rw [seek, if_neg l] at ok
      omega
  obtain ⟨_,a,b,c⟩ := seek_first n lo f live
  obtain ⟨_,d,e,g⟩ := seek_first n new f (by omega)
  apply Nat.le_antisymm
  · by_cases x : seek n lo f < n
    · exact g _ ok x (b x)
    · omega
  · by_cases x : seek n new f < n
    · exact c _ (by omega) x (e x)
    · omega

theorem negative (p : Plan) (h : Safe p) (t k : Span) (a b base : Nat)
    (ha : a < k.n) (hb : b < k.n)
    (no : ¬ ∃ q < 4, ∃ lane < 16, Probe t k a b (base+16*q+lane))
    (i : Nat) (lo : base ≤ i) (hi : i < base+p.stride) : ¬ At t k i := by
  rw [h.step] at hi
  intro hit
  apply no
  refine ⟨(i-base)/16,by omega,(i-base)%16,by omega,?_⟩
  rw [show base+16*((i-base)/16)+(i-base)%16=i by omega]
  exact ⟨hit.2 a ha,hit.2 b hb⟩

private theorem exact_right (p : Plan) (h : Safe p) (t : Span) (r : Option Span)
    (good : ∀ k ∈ r, Literal k) (lo hi : Nat) (order : lo ≤ hi) (endpos : hi ≤ t.n) :
    Right p t r lo hi ↔ Suffix t r lo hi := by
  cases r with
  | none => exact Iff.rfl
  | some k =>
    have live := (good k (by simp)).1
    let region : Span := ⟨hi-lo,fun j => t.byte (lo+j)⟩
    have same (j : Nat) := hit_exact p h region k 0 (k.n-1) j live (by omega)
    constructor
    · rintro ⟨j, hit⟩
      obtain ⟨fit,bytes⟩ := (same j).mp hit
      change j+k.n ≤ hi-lo at fit
      refine ⟨lo+j, by omega, by omega, by omega, fun x hx => ?_⟩
      rw [Nat.add_assoc]
      exact bytes x hx
    · rintro ⟨j,hj,e,hit⟩
      refine ⟨j-lo, (same _).mpr ⟨?_, fun x hx => ?_⟩⟩
      · change j-lo+k.n ≤ hi-lo
        omega
      · change t.byte (lo+(j-lo+x)) = k.byte x
        rw [show lo+(j-lo+x) = j+x by omega]
        exact hit.2 x hx

private theorem room (t l : Span) (no : Literal l) (s i : Nat)
    (inside : i < s) (stopLF : s < t.n → t.byte s = 10) (hit : At t l i) :
    i+l.n ≤ s := by
  have ok := hit.1
  apply Nat.le_of_not_lt
  intro lt
  have byte := hit.2 (s-i) (by omega)
  rw [show i+(s-i)=s by omega,stopLF (by omega)] at byte
  exact no.2 (s-i) (by omega) byte.symm

private theorem monotone (t : Span) (r : Option Span) (i j hi : Nat) (ij : i ≤ j) :
    Suffix t r j hi → Suffix t r i hi := by
  cases r with
  | none => exact id
  | some k =>
    rintro ⟨x,a,b,m⟩
    exact ⟨x,by omega,b,m⟩

private theorem past (p : Plan) (t l : Span) (r : Option Span) (lo fuel : Nat) (e : t.n ≤ lo) :
    fast p t l r fuel lo = 0 := by
  cases fuel with
  | zero => rfl
  | succ n =>
    have out : next p t l lo = t.n := by rw [next, seek, if_neg (by omega)]
    rw [fast]
    simp [out]

private theorem pos (w : Nat) (h : w ≥ 6) (a : Pos) : index w a < w := by
  cases a <;> simp only [index] <;> omega

theorem all_lines (p : Plan) (h : Safe p) (t l : Span) (r : Option Span)
    (width : 6 ≤ l.n) (key : Literal l) (right : ∀ k ∈ r, Literal k)
    (lo f g : Nat) (u : t.n-lo ≤ f) (v : t.n-lo ≤ g) :
    fast p t l r f lo = scalar t l r g lo ∧ fast p t l r f lo ≤ t.n-lo := by
  classical
  induction g generalizing lo f with
  | zero =>
    rw [past _ _ _ _ _ _ (by omega), scalar]
    omega
  | succ g ih =>
    by_cases existsLine : lo < t.n
    · have s := seek_first t.n lo (fun i => t.byte i = 10) (by omega)
      let hi := stop t lo
      change Earliest t.n lo _ hi at s
      obtain ⟨start,finish,lf,_⟩ := s
      let i := next p t l lo
      have q := seek_first t.n lo (Hit p t l (index l.n p.a) (index l.n p.b)) (by omega)
      change Earliest t.n lo _ i at q
      obtain ⟨lower,upper,actual,minimum⟩ := q
      have eq (j : Nat) := hit_exact p h t l _ _ j (pos _ width p.a) (pos _ width p.b)
      have minAt (x : Nat) (a : lo ≤ x) (b : x+l.n ≤ hi) (m : At t l x) : i ≤ x :=
        minimum x a (by omega) ((eq x).mpr m)
      rw [scalar, if_pos existsLine]
      change fast p t l r f lo = (if OnLine t l r lo hi then 1 else 0) +
        scalar t l r g (hi+1) ∧ _
      by_cases earlier : i < hi
      · have live : i < t.n := by omega
        have hit := (eq i).mp (actual live)
        have fits := room t l key hi i earlier lf hit
        have same : stop t (i+l.n) = hi := unchanged _ _ _ _ (by omega) fits
        have matchLine : OnLine t l r lo hi ↔ Right p t r (i+l.n) hi := by
          rw [exact_right p h t r right _ _ fits finish]
          constructor
          · rintro ⟨j,a,b,m,after⟩
            have := minAt j a b m
            exact monotone t r _ _ _ (by omega) after
          · exact fun suffix => ⟨i,lower,fits,hit,suffix⟩
        cases f with
        | zero => omega
        | succ f =>
          obtain ⟨agree,bound⟩ := ih (hi+1) f (by omega) (by omega)
          rw [fast]
          simp only [show next p t l lo = i from rfl, live, ↓reduceIte, h.nonoverlap, same,
            matchLine, agree]
          rw [agree] at bound
          refine ⟨trivial, ?_⟩
          split <;> omega
      · have no : ¬ OnLine t l r lo hi := by
          rintro ⟨x,a,b,m,_⟩
          have := minAt x a b m
          omega
        rw [if_neg no, Nat.zero_add]
        by_cases last : hi = t.n
        · have atEnd : next p t l lo = t.n := show i = t.n by omega
          have miss : fast p t l r f lo = 0 := by
            cases f with
            | zero => rfl
            | succ f => rw [fast]; simp [atEnd]
          obtain ⟨agree,bound⟩ := ih (hi+1) f (by omega) (by omega)
          omega
        · have nextStart : hi+1 ≤ i := by
            have ne : i ≠ hi := by
              intro he
              have atI := (eq i).mp (actual (by omega))
              have b := atI.2 0 (by omega)
              rw [Nat.add_zero, he, lf (by omega)] at b
              exact key.2 0 (by omega) b.symm
            omega
          have skip : next p t l (hi+1) = next p t l lo := unchanged _ _ _ _ (by omega) nextStart
          have jump : fast p t l r f lo = fast p t l r f (hi+1) := by
            cases f with
            | zero => rfl
            | succ f => rw [fast,fast,skip]
          obtain ⟨agree,bound⟩ := ih (hi+1) f (by omega) (by omega)
          omega
    · rw [scalar, if_neg existsLine, past _ _ _ _ _ _ (by omega)]
      omega

theorem narrow (x y : Bool) (xs : List Bool) :
    pack (x :: y :: xs) = shrn x y + 256 * pack xs := by
  cases x <;> cases y <;> simp [pack,shrn] <;> omega

private theorem small (xs : List Bool) : pack xs < 16^xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [pack,List.length_cons,Nat.pow_succ]
    split <;> omega

private theorem firstBit (xs : List Bool) :
    (pack xs = 0 ∧ stops xs = xs.length) ∨
    (stops xs < xs.length ∧ ∃ m, pack xs = 2^(4*stops xs) * (2*m+1)) := by
  induction xs with
  | nil => left; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    cases x with
    | true =>
      right
      refine ⟨by simp [stops], 7+8*pack xs, ?_⟩
      simp [pack,stops]
      omega
    | false =>
      simp only [pack, stops, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, List.length_cons]
      rcases ih with ⟨zero,done⟩ | ⟨live,m,word⟩
      · left; omega
      · right
        refine ⟨by omega,m,?_⟩
        rw [show 4*(stops xs+1) = 4+4*stops xs by omega, Nat.pow_add, word, Nat.mul_assoc]

theorem packed (p : Plan) (h : Safe p) (xs : List Bool) (len : xs.length = 16) :
    pack xs < 2^64 ∧ ((pack xs = 0 ∧ stops xs = 16) ∨
      ∃ bit < 64, (∃ m, pack xs = 2^bit * (2*m+1)) ∧ bit / p.spacing = stops xs) := by
  have bound := small xs
  rw [len] at bound
  refine ⟨bound,?_⟩
  rcases firstBit xs with ⟨z,e⟩ | ⟨live,m⟩
  · exact Or.inl ⟨z,e.trans len⟩
  · exact Or.inr ⟨4*stops xs, by omega, m, by rw [h.packing]; omega⟩

theorem verified : Contract queryG queryJ := by
  obtain ⟨p,eg,ej,safe,correct⟩ := Queries.verified
  refine ⟨p,eg,ej,safe,correct,negative p safe,?_,narrow,packed p safe⟩
  intro t l r bound width key right lo fuel enough
  exact all_lines p safe t l r width key right lo fuel t.n enough (by omega)

end CLean.Queries.Stream
