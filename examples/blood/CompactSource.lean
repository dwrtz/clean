import AdaptiveSource

namespace CLean.Compact
open Simd Short Adaptive

/- Only the dense and short calls change. The sampling loop, threshold
   order and sparse filters retain their previous checked semantics. -/
structure Plan where
  swapped : Bool
  limit : Nat
  probes : List Probe
  incoming : Carry
  stop : Nat
  precheck : Bool
  final : Carry
  deriving Repr

def Plan.loop (a : Plan) : Five.Plan :=
  ⟨a.limit, a.probes, .never, [], a.incoming⟩

def Plan.render (a : Plan) : String :=
  r#"static inline uint64_t compact_mask(uint8x16x4_t x) {
    const uint8x16_t weights = {1,2,4,8,16,32,64,128,1,2,4,8,16,32,64,128};
    uint8x16_t lo = vpaddq_u8(vandq_u8(x.val[0], weights), vandq_u8(x.val[1], weights));
    uint8x16_t hi = vpaddq_u8(vandq_u8(x.val[2], weights), vandq_u8(x.val[3], weights));
    uint8x16_t sums = vpaddq_u8("# ++ (if a.swapped then "hi, lo" else "lo, hi") ++ r#");
    uint8x8_t bytes = vpadd_u8(vget_low_u8(sums), vget_high_u8(sums));
    return vget_lane_u64(vreinterpret_u64_u8(bytes), 0);
}

static inline size_t five_compact(const unsigned char *p, size_t n, const unsigned char *key) {
    size_t i = 0, total = 0;
    unsigned char pending = 0;
    while (n - i >= "# ++ toString a.limit ++ r#") {
        uint8x16x4_t x = vld1q_u8_x4(p + i);
        uint8x16x4_t m, y;
        for (unsigned k = 0; k < 4; ++k)
            m.val[k] = vceqq_u8(x.val[k], vdupq_n_u8(key[0]));
"# ++ String.join (a.probes.map Five.renderProbe) ++ r#"        uint64_t hits = compact_mask(m);
        for (unsigned k = 0; k < 4; ++k)
            x.val[k] = vceqq_u8(x.val[k], vdupq_n_u8(10));
        uint64_t nl = compact_mask(x);
        unsigned char incoming = "# ++ a.incoming.c ++ r#";
        uint64_t diff = nl - hits - incoming;
        pending = (nl < hits) | ((nl == hits) & incoming);
        total += __builtin_popcountll(nl & ~diff);
        i += 64;
    }
    while (n - i >= "# ++ toString a.stop ++ r#") {
        if (p[i] == 10) {
            total += pending;
            pending = 0;
        } else"# ++ (if a.precheck then " if (p[i] == key[0])" else "") ++ r#" {
            unsigned equal = 1;
            for (size_t j = "# ++ (if a.precheck then "1" else "0") ++ r#"; j < 5; ++j) equal &= p[i + j] == key[j];
            pending |= equal;
        }
        ++i;
    }
    return total + "# ++ a.final.c ++ r#";
}

"#

/-- Three levels of adjacent byte sums pack each consecutive group of
    eight flags. The final little-endian lane contains all eight groups. -/
def compactMask (swap : Bool) (f : Lanes) :=
  let half := fun base => packedByte f base + 256 * packedByte f (base+1) +
    65536 * (packedByte f (base+2) + 256 * packedByte f (base+3))
  if swap then half 4 + 2^32 * half 0 else half 0 + 2^32 * half 4

def step (a : Plan) (x : Input) (i : Nat) (p : Bool) : Nat × Bool :=
  let hits := compactMask a.swapped (Probe.eval a.loop.all x.text x.key i)
  let nl := compactMask a.swapped fun k => load x.text i k == 10
  let (diff, carry) := armSub (a.incoming.read p) nl hits
  (popclear nl diff, carry)

def tick (a : Plan) (x : Input) (i : Nat) (p : Bool) : Nat × Bool :=
  if x.text i = 10 then (p.toNat, false)
  else if a.precheck then
    if x.text i == x.key 0 then
      (0, p || (List.range' 1 4).all (fun j => x.text (i+j) == x.key j))
    else (0,p)
  else (0,p || equal x i 5)

inductive Tail (a : Plan) (x : Input) : Nat → Nat → Bool → Nat → Prop
  | done : i ≤ x.n → x.n-i < a.stop → total + (a.final.read p).toNat < 2^64 →
      Tail a x i total p (total + (a.final.read p).toNat)
  | next : i ≤ x.n → a.stop ≤ x.n-i → (∀ j < 5, j < x.w ∧ i+j < x.n) →
      i+1 < 2^64 → total + (tick a x i p).1 < 2^64 →
      Tail a x (i+1) (total + (tick a x i p).1) (tick a x i p).2 result →
      Tail a x i total p result

inductive Run (a : Plan) (x : Input) : Nat → Nat → Bool → Nat → Prop
  | stop : i ≤ x.n → x.n-i < a.limit → Tail a x i total p result → Run a x i total p result
  | more : i ≤ x.n → a.limit ≤ x.n-i → Five.Reads a.loop x i →
      total + (step a x i p).1 < 2^64 →
      Run a x (i+64) (total + (step a x i p).1) (step a x i p).2 result →
      Run a x i total p result

theorem tailUnique {a x i t p r s} (h : Tail a x i t p r) (g : Tail a x i t p s) : r = s := by
  induction h generalizing s with
  | done => cases g <;> first | rfl | omega
  | next _ _ _ _ _ _ ih => cases g <;> first | omega | apply ih; assumption

theorem unique {a x i t p r s} (h : Run a x i t p r) (g : Run a x i t p s) : r = s := by
  induction h generalizing s with
  | stop _ _ tail => cases g <;> first | omega | apply tailUnique tail; assumption
  | more _ _ _ _ _ ih => cases g <;> first | omega | apply ih; assumption

/-- A direct control and an optional replacement for every dense call,
    including the one before sampling. No other name binds that entry. -/
def render (plan : Option Plan) (policy : Selector) : String :=
  match plan with
  | none => policy.render
  | some a => a.render ++ "#define count_five five_compact\n" ++ policy.render ++ "#undef count_five\n"

def Call (plan : Option Plan) (dense first pair ends : String) (x : Input) (result : Nat)
    (path : Path) : Prop :=
  match plan, path with
  | some a, .dense => Run a x 0 0 false result
  | _, _ => ∃ p : Five.Plan, p.render = implementation dense first pair ends path ∧
      Five.Run p x 0 0 false result

def Contract (scalar neon dense first pair ends router code : String) : Prop :=
  router = bindings ∧
  (∀ path, Five.Contract scalar neon (implementation dense first pair ends path)) ∧
  ∃ plan policy, render plan policy = code ∧
    (∀ a, plan = some a → ∀ x, Five.Allowed x → Run a x 0 0 false (reference x)) ∧
    ∀ x, Five.Allowed x → ∃ path, Select x policy path ∧
      Call plan dense first pair ends x (reference x) path

end CLean.Compact
