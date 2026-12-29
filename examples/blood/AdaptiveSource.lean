import FiveSource

namespace CLean.Adaptive
open Short Simd

/-- The adapter gives four complete headers distinct C function names.
    Each header is passed independently to Five.Contract. -/
def bindings := r#"#include "five_neon.h"
#define count_five five_first
#include "first.h"
#undef count_five
#define count_five five_pair
#include "pair.h"
#undef count_five
#define count_five five_ends
#include "endpoints.h"
#undef count_five
#include "adaptive.h"
"#

inductive Path | dense | first | pair | ends deriving Repr

def Path.name : Path → String
  | .dense => "count_five"
  | .first => "five_first"
  | .pair => "five_pair"
  | .ends => "five_ends"

def Path.call (p : Path) := "return " ++ p.name ++ "(p, n, key);\n"

def implementation (dense first pair ends : String) : Path → String
  | .dense => dense
  | .first => first
  | .pair => pair
  | .ends => ends

structure Rule where
  paired : Bool
  minimum : Nat
  path : Path
  deriving Repr

def Rule.render (r : Rule) : String :=
  "    if (" ++ (if r.paired then "pairs" else "singles") ++ " >= " ++
    toString r.minimum ++ ") " ++ r.path.call

def route (a b : Nat) (fallback : Path) : List Rule → Path
  | [] => fallback
  | r::rest =>
    if (if r.paired then b else a) ≥ r.minimum then r.path else route a b fallback rest

structure Prefix where
  guard : Nat
  small : Path
  limit : Nat
  offset : Nat
  index : Nat
  rules : List Rule
  deriving Repr

def Prefix.render (s : Prefix) : String :=
  "    if (n < " ++ toString s.guard ++ ") " ++ s.small.call ++
  r#"    size_t singles = 0, pairs = 0;
    for (size_t i = 0; i < "# ++ toString s.limit ++ r#"; i += 64) {
        uint8x16x4_t a = vld1q_u8_x4(p + i);
        uint8x16x4_t b = vld1q_u8_x4(p + i + "# ++ toString s.offset ++ r#");
        for (unsigned k = 0; k < 4; ++k) {
            a.val[k] = vceqq_u8(a.val[k], vdupq_n_u8(key[0]));
            b.val[k] = vandq_u8(a.val[k], vceqq_u8(b.val[k], vdupq_n_u8(key["# ++
  toString s.index ++ r#"])));
        }
        singles += __builtin_popcountll(short_mask(a));
        pairs += __builtin_popcountll(short_mask(b));
    }
"# ++ String.join (s.rules.map Rule.render)

structure Selector where
  sample : Option Prefix
  fallback : Path
  deriving Repr

def Selector.render (a : Selector) : String :=
  "static inline size_t count_adaptive(const unsigned char *p, size_t n, const unsigned char *key) {\n" ++
  (a.sample.map Prefix.render).getD "" ++ "    " ++ a.fallback.call ++ "}\n"

/-- Same mask helper as the verified count. The two loads have independent
    base addresses, and each pair contributes at most one bit per lane. -/
def gain (f : Lanes) := ones (fusedMask 32 f) 64

def firstLane (x : Input) (i : Nat) : Lanes := fun k => load x.text i k == x.key 0

def pairLane (s : Prefix) (x : Input) (i : Nat) : Lanes := fun k =>
  firstLane x i k && (load x.text (i+s.offset) k == x.key s.index)

structure Reads (s : Prefix) (x : Input) (i : Nat) : Prop where
  key : 0 < x.w ∧ s.index < x.w
  vectors : ∀ k < 64, i+k < x.n ∧ i+s.offset+k < x.n
  advance : i+64 < 2^64

inductive Sample (s : Prefix) (x : Input) :
    Nat → Nat → Nat → Nat → Nat → Prop
  | stop : s.limit ≤ i → Sample s x i a b a b
  | more : i < s.limit → Reads s x i →
      a + gain (firstLane x i) < 2^64 → b + gain (pairLane s x i) < 2^64 →
      Sample s x (i+64) (a + gain (firstLane x i)) (b + gain (pairLane s x i)) u v →
      Sample s x i a b u v

/-- All literals in this C grammar must also fit signed long long. -/
def literals (s : Prefix) : Prop :=
  s.guard < 2^63 ∧ s.limit < 2^63 ∧ s.offset < 2^63 ∧ s.index < 2^63 ∧
  ∀ r ∈ s.rules, r.minimum < 2^63

inductive Select (x : Input) : Selector → Path → Prop
  | direct : Select x ⟨none,p⟩ p
  | small : literals s → x.n < s.guard → Select x ⟨some s,p⟩ s.small
  | measured : literals s → s.guard ≤ x.n → Sample s x 0 0 0 u v →
      Select x ⟨some s,p⟩ (route u v p s.rules)

/-- Require correctness for every possible callee, even unreachable ones.
    Dispatch always supplies the whole original span and starts at zero. -/
def Contract (scalar neon dense first pair ends router code : String) : Prop :=
  router = bindings ∧
  (∀ path, Five.Contract scalar neon (implementation dense first pair ends path)) ∧
  ∃ a : Selector, a.render = code ∧ ∀ x, Five.Allowed x →
    ∃ path, Select x a path ∧ ∃ p : Five.Plan,
      p.render = implementation dense first pair ends path ∧
      Five.Run p x 0 0 false (reference x)

theorem sampleUnique {s x i a b u v m n}
    (h : Sample s x i a b u v) (g : Sample s x i a b m n) : u = m ∧ v = n := by
  induction h with
  | stop => cases g <;> first | omega | exact ⟨rfl,rfl⟩
  | more _ _ _ _ _ ih => cases g <;> first | omega | apply ih; assumption

theorem unique {x a p q} (h : Select x a p) (g : Select x a q) : p = q := by
  cases h with
  | direct => cases g; rfl
  | small => cases g <;> first | rfl | omega
  | measured _ _ t =>
    cases g with
    | small => omega
    | measured _ _ u => obtain ⟨rfl,rfl⟩ := sampleUnique t u; rfl

end CLean.Adaptive
