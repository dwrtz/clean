import QuerySource

namespace CLean.Queries.Stream

/- Ordinary LF-delimited byte spans. No sentinel, padding or UTF-8 assumption. -/
def Literal (k : Span) : Prop := k.n > 0 ∧ ∀ j < k.n, k.byte j ≠ 10

def Earliest (n lo : Nat) (f : Nat → Prop) (i : Nat) : Prop :=
  lo ≤ i ∧ i ≤ n ∧ (i < n → f i) ∧ ∀ j, lo ≤ j → j < n → f j → i ≤ j

/- Scan from lo to the first success, or return the end offset. -/
open Classical in
noncomputable def seek (n lo : Nat) (f : Nat → Prop) : Nat :=
  if lo < n then if f lo then lo else seek n (lo+1) f else n
termination_by n-lo

noncomputable def stop (t : Span) (lo : Nat) :=
  seek t.n lo (fun i => t.byte i = 10)

def Suffix (t : Span) (r : Option Span) (lo hi : Nat) : Prop :=
  match r with
  | none => True
  | some k => ∃ j, lo ≤ j ∧ j+k.n ≤ hi ∧ At t k j

def OnLine (t l : Span) (r : Option Span) (lo hi : Nat) : Prop :=
  ∃ i, lo ≤ i ∧ i+l.n ≤ hi ∧ At t l i ∧ Suffix t r (i+l.n) hi

/- Independent line-at-a-time scalar count. Fuel counts remaining bytes.
    A nonempty unterminated suffix consumes the final iteration. -/
open Classical in
noncomputable def scalar (t l : Span) (r : Option Span) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, lo =>
    if lo < t.n then
      let hi := stop t lo
      (if OnLine t l r lo hi then 1 else 0) + scalar t l r fuel (hi+1)
    else 0

noncomputable def next (p : Plan) (t l : Span) (lo : Nat) :=
  seek t.n lo (Hit p t l (index l.n p.a) (index l.n p.b))

def Right (p : Plan) (t : Span) (r : Option Span) (lo hi : Nat) : Prop :=
  match r with
  | none => True
  | some k =>
    let region : Span := ⟨hi-lo, fun j => t.byte (lo+j)⟩
    ∃ j, Hit p region k 0 (k.n - 1) j

/- The native cursor jumps to the earliest left literal, then looks for
    LF only after that occurrence. It never visits nonmatching lines. -/
open Classical in
noncomputable def fast (p : Plan) (t l : Span) (r : Option Span) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, lo =>
    let i := next p t l lo
    if i < t.n then
      let after := i + if p.advance then l.n else l.n-1
      let hi := stop t after
      (if Right p t r after hi then 1 else 0) + fast p t l r fuel (hi+1)
    else 0

/- A nibble per predicate, low byte first on arm64 Darwin. -/
def shrn (x y : Bool) : Nat :=
  (((if x then 255 else 0) + 256 * (if y then 255 else 0)) / 16) % 256

def pack : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 15 else 0) + 16 * pack bs

def stops : List Bool → Nat
  | [] => 0
  | b :: bs => if b then 0 else stops bs + 1

structure Properties (p : Plan) : Prop where
  skip : ∀ (t k : Span) (a b base : Nat), a < k.n → b < k.n →
    (¬ ∃ q < 4, ∃ lane < 16, Probe t k a b (base+16*q+lane)) →
    ∀ i, base ≤ i → i < base + p.stride → ¬ At t k i
  count : ∀ (t l : Span) (r : Option Span), t.n < 2^63 → 6 ≤ l.n → Literal l →
    (∀ k ∈ r, Literal k) → ∀ lo fuel, t.n - lo ≤ fuel →
    fast p t l r fuel lo = scalar t l r t.n lo ∧ fast p t l r fuel lo ≤ t.n - lo
  narrow : ∀ x y xs, pack (x :: y :: xs) = shrn x y + 256 * pack xs
  packed : ∀ xs, xs.length = 16 → pack xs < 2^64 ∧
    ((pack xs = 0 ∧ stops xs = 16) ∨
      ∃ bit < 64, (∃ m, pack xs = 2^bit * (2*m+1)) ∧ bit / p.spacing = stops xs)

def Contract (g j : String) : Prop :=
  ∃ p, g = renderG p ∧ j = renderJ p ∧ Safe p ∧ Correct p ∧ Properties p

theorem regular (g j : String) (ok : Contract g j) : Queries.Contract g j := by
  obtain ⟨p,eg,ej,h,c,_⟩ := ok
  exact ⟨p,eg,ej,h,c⟩

end CLean.Queries.Stream
