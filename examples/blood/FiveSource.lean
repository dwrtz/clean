import FiveSpec
import ShortSource
import Probes

namespace CLean.Five
open Simd Short

/-- The five-byte counter calls the existing short_mask and short_tail.
    The complete headers defining those two helpers must also round-trip. -/
def helpers : Program := ⟨.fused .never true, .lanes, 0, 32, 32, .pending, .pending⟩

structure Plan where
  limit : Nat
  before : List Probe
  branch : Guard
  after : List Probe
  borrow : Carry
  deriving Repr

def Plan.first (a : Plan) : List Probe := ⟨0,0⟩ :: a.before
def Plan.all (a : Plan) := a.first ++ a.after

/-- The specialized loop has no dynamic width variable. -/
def Plan.gate (a : Plan) : Guard :=
  match a.branch with
  | .never => .never
  | .empty _ c e => .empty false c e

def renderProbe (q : Probe) : String :=
  "        y = vld1q_u8_x4(p + i + " ++ toString q.offset ++ r#");
        for (unsigned k = 0; k < 4; ++k)
            m.val[k] = vandq_u8(m.val[k], vceqq_u8(y.val[k], vdupq_n_u8(key["# ++
  toString q.index ++ "])));\n"

def Plan.render (a : Plan) : String :=
  r#"static inline size_t count_five(const unsigned char *p, size_t n, const unsigned char *key) {
    size_t i = 0, total = 0;
    unsigned char pending = 0;
    while (n - i >= "# ++ toString a.limit ++ r#") {
        uint8x16x4_t x = vld1q_u8_x4(p + i);
        uint8x16x4_t m, y;
        for (unsigned k = 0; k < 4; ++k)
            m.val[k] = vceqq_u8(x.val[k], vdupq_n_u8(key[0]));
"# ++ String.join (a.before.map renderProbe) ++ a.gate.render ++
    String.join (a.after.map renderProbe) ++ r#"        uint64_t hits = short_mask(m);
        for (unsigned k = 0; k < 4; ++k)
            x.val[k] = vceqq_u8(x.val[k], vdupq_n_u8(10));
        uint64_t nl = short_mask(x);
        unsigned char incoming = "# ++ a.borrow.c ++ r#";
        uint64_t diff = nl - hits - incoming;
        pending = (nl < hits) | ((nl == hits) & incoming);
        total += __builtin_popcountll(nl & ~diff);
        i += 64;
    }
    return short_tail(p, n, key, 5, i, total, pending);
}
"#

/-- Vector predicates are lane-wise conjunctions. On the skipped path
    the only state change is the loop's 64-byte advance. -/
def step (a : Plan) (x : Input) (i : Nat) (pending : Bool) : Nat × Bool :=
  let m := Probe.eval a.first x.text x.key i
  if a.gate.skip pending 5 m then (0, pending)
  else
    let hits := fusedMask 32 fun k => m k && Probe.eval a.after x.text x.key i k
    let nl := fusedMask 32 fun k => load x.text i k == 10
    let (diff, carry) := armSub (a.borrow.read pending) nl hits
    (popclear nl diff, carry)

structure Reads (a : Plan) (x : Input) (i : Nat) : Prop where
  loads : ∀ q ∈ a.all, q.index < x.w ∧ ∀ k < 64, i+q.offset+k < x.n
  advance : i+64 ≤ x.n
  literal : a.limit < 2^64

inductive Run (a : Plan) (x : Input) : Nat → Nat → Bool → Nat → Prop
  | stop : i ≤ x.n → x.n-i < a.limit →
      Tail helpers {x with w := 5} i total p result → Run a x i total p result
  | more : i ≤ x.n → a.limit ≤ x.n-i → Reads a x i →
      total + (step a x i p).1 < 2^64 →
      Run a x (i+64) (total + (step a x i p).1) (step a x i p).2 result →
      Run a x i total p result

def Contract (scalar neon code : String) : Prop :=
  helpers.scalar = scalar ∧ helpers.vector = neon ∧
    ∃ a : Plan, a.render = code ∧ ∀ x, Allowed x →
      Tail helpers x 0 0 false (reference x) ∧ Run a x 0 0 false (reference x)

theorem unique {a x i t p r s} (h : Run a x i t p r) (g : Run a x i t p s) :
    r = s := by
  induction h generalizing s with
  | stop _ _ ht => cases g <;> first | omega | apply tail_unique ht; assumption
  | more _ _ _ _ _ ih => cases g <;> first | omega | apply ih; assumption

end CLean.Five
