import Init

namespace CLean.Queries

/-- Offsets in the first literal. Right literals always use their endpoints. -/
inductive Pos | first | next | middle | last deriving DecidableEq

def index (w : Nat) : Pos → Nat
  | .first => 0 | .next => 1 | .middle => w / 2 | .last => w - 1

structure Plan where
  guard : Nat
  stride : Nat
  a : Pos
  b : Pos
  probe : Bool
  packed : Bool
  split : Bool
  advance : Bool
  rows : Nat
  hint : Bool
  spacing : Nat
  printable : Nat
  inclusive : Bool
  selective : Bool

structure Safe (p : Plan) : Prop where
  load : p.guard = 64
  step : p.stride = 64
  mandatory : p.probe = true
  nonoverlap : p.advance = true
  batch : 0 < p.rows ∧ p.rows ≤ 8
  packing : p.spacing = 4
  alphabet : p.printable = 95
  equal : p.inclusive = true
  output : p.selective = true

/-- Byte spans with no assumptions about bytes beyond their lengths.
    The host splits text at LF, including a possible unterminated suffix. -/
structure Span where
  n : Nat
  byte : Nat → UInt8

def At (t k : Span) (i : Nat) : Prop :=
  i + k.n ≤ t.n ∧ ∀ j < k.n, t.byte (i+j) = k.byte j

def Follows (t : Span) (r : Option Span) (start : Nat) : Prop :=
  match r with
  | none => True
  | some k => ∃ j, start ≤ j ∧ At t k j

def Accepted (t l : Span) (r : Option Span) : Prop :=
  ∃ i, At t l i ∧ Follows t r (i+l.n)

open Classical in
noncomputable def reference (ts : List Span) (l : Span) (r : Option Span) : Nat :=
  (ts.map fun t => if Accepted t l r then 1 else 0).sum

/-- The four 16-byte loads test the same two mandatory offsets per lane.
    Packed blocks enumerate all positive lanes. The alternative reduces
    them together and rechecks offsets during the memchr search. -/
def Probe (t k : Span) (a b i : Nat) : Prop :=
  t.byte (i+a) = k.byte a ∧ t.byte (i+b) = k.byte b

def Window (p : Plan) (t k : Span) (a b i : Nat) : Prop :=
  let base := i / p.stride * p.stride
  if base + p.guard + k.n ≤ t.n + 1 then
    p.probe = true ∧
    (if p.packed then Probe t k a b i else
      ∃ q < 4, ∃ lane < 16, Probe t k a b (base+16*q+lane)) ∧
    Probe t k a b i
  else t.byte (i+a) = k.byte a

def Confirm (p : Plan) (t k : Span) (i : Nat) : Prop :=
  if p.split && decide (8 ≤ k.n ∧ k.n ≤ 16) then
    i+k.n ≤ t.n ∧ (∀ j < 8, t.byte (i+j) = k.byte j) ∧
      ∀ j < 8, t.byte (i+(k.n-8+j)) = k.byte (k.n-8+j)
  else At t k i

def Hit (p : Plan) (t k : Span) (a b i : Nat) : Prop :=
  Window p t k a b i ∧ Confirm p t k i

/-- First successful exact comparison after applying the block filter. -/
def First (f : Nat → Prop) (i : Nat) : Prop := f i ∧ ∀ j, f j → i ≤ j

def Remaining (p : Plan) (t : Span) (r : Option Span) (start : Nat) : Prop :=
  match r with
  | none => True
  | some k => ∃ j, start ≤ j ∧ Hit p t k 0 (k.n-1) j

def Chosen (p : Plan) (t l : Span) (r : Option Span) : Prop :=
  ∃ i, First (Hit p t l (index l.n p.a) (index l.n p.b)) i ∧
    Remaining p t r (i + if p.advance then l.n else l.n-1)

open Classical in
noncomputable def scan (p : Plan) (ts : List Span) (l : Span) (r : Option Span) : Nat :=
  (ts.map fun t => if Chosen p t l r then 1 else 0).sum

/-- Unsigned canonical decimal tokens from the validated JSON subset. -/
abbrev Digits := List (Fin 10)
def value : Digits → Nat
  | [] => 0
  | d :: tail => d.val * 10^tail.length + value tail

structure Token where
  digits : Digits
  valid : 1 ≤ digits.length ∧ digits.length ≤ 15
  canonical : ∀ d t, digits = d :: t → t ≠ [] → 0 < d.val

/-- Sign of memcmp on equal-length digit sequences. -/
def lexGE (inclusive : Bool) : Digits → Digits → Bool
  | [], [] => inclusive
  | a::as, b::bs => if a = b then lexGE inclusive as bs else decide (b.val < a.val)
  | _, _ => false

def selected (p : Plan) (x limit : Token) : Bool :=
  if x.digits.length = limit.digits.length then lexGE p.inclusive x.digits limit.digits
  else decide (limit.digits.length < x.digits.length)

structure Row where
  token : Token
  payload : List UInt8
  validated : Bool

def refRows (rs : List Row) (limit : Token) : Option (List (List UInt8)) :=
  if rs.all Row.validated then
    some ((rs.filter fun r => decide (value limit.digits ≤ value r.token.digits)).map Row.payload)
  else none

/-- A failed batch is discarded. Validation is independent of selection. -/
def emitRows (p : Plan) (limit : Token) : List Row → Option (List (List UInt8))
  | [] => some []
  | r :: rs =>
    if r.validated then
      if !p.selective || selected p r.token limit then
        (emitRows p limit rs).map (r.payload :: ·)
      else emitRows p limit rs
    else none

structure Correct (p : Plan) : Prop where
  bounds : ∀ start n w a : Nat, a < w → start+p.guard+w ≤ n+1 → n < 2^63 →
    start+a+63 < n ∧ start < start+p.stride ∧ start+p.stride ≤ n ∧ start+w+63 < 2^64
  exact : ∀ (t k : Span) (a b i : Nat), a < k.n → b < k.n →
    (Hit p t k a b i ↔ At t k i)
  lines : ∀ ts l r, 6 ≤ l.n → (∀ k ∈ r, 0 < k.n) → scan p ts l r = reference ts l r
  stop : ∀ x : UInt8, ((x - 32).toNat < p.printable ↔ 32 ≤ x.toNat ∧ x.toNat < 127) ∧
    ((x - 48).toNat < 10 ↔ 48 ≤ x.toNat ∧ x.toNat ≤ 57)
  lane : ∀ i bit : Nat, i < 16 → bit < 4 → (4*i+bit) / p.spacing = i
  hint : ∀ pos w n : Nat, 8 ≤ w → pos+w+8 ≤ n → pos+w-8+16 ≤ n
  compare : ∀ x limit, selected p x limit = decide (value limit.digits ≤ value x.digits)
  rows : ∀ rs limit, emitRows p limit rs = refRows rs limit

theorem nonempty : ∃ p, Safe p := by
  exact ⟨⟨64,64,.first,.last,true,true,true,true,4,true,4,95,true,true⟩,
         ⟨rfl,rfl,rfl,rfl,by decide,rfl,rfl,rfl,rfl⟩⟩

end CLean.Queries
