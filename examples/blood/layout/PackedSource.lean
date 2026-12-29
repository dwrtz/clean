import CompactSource

namespace CLean.Packed
open Simd Short

/-- Either reduction can use the previous two-half helper or the new
    single 64-bit lane. Both definitions come from the captured headers. -/
structure Plan where
  hits : Bool
  lf : Bool
  displacement : Nat
  incoming : Carry

def Plan.loop (a : Plan) : Program :=
  { Five.helpers with displacement := a.displacement, borrow := a.incoming }

def maskName (compact : Bool) := if compact then "compact_mask" else "short_mask"

def render : Option Plan → String
  | none => "#define count_packed count_short\n"
  | some a =>
    r#"static inline size_t packed_scan(const unsigned char *p, size_t n,
                                const unsigned char *key, size_t w) {
    size_t i = 0, total = 0;
    unsigned char pending = 0;
    while (n - i >= w + 63) {
        uint8x16x4_t x = vld1q_u8_x4(p + i);
        uint8x16x4_t m;
        for (unsigned k = 0; k < 4; ++k)
            m.val[k] = vceqq_u8(x.val[k], vdupq_n_u8(key[0]));
        for (size_t j = 1; j < w; ++j) {
            uint8x16x4_t y = vld1q_u8_x4(p + i + j"# ++
    (if a.displacement = 0 then "" else " + " ++ toString a.displacement) ++ r#");
            for (unsigned k = 0; k < 4; ++k)
                m.val[k] = vandq_u8(m.val[k], vceqq_u8(y.val[k], vdupq_n_u8(key[j])));
        }
        uint64_t hits = "# ++ maskName a.hits ++ r#"(m);
        for (unsigned k = 0; k < 4; ++k)
            x.val[k] = vceqq_u8(x.val[k], vdupq_n_u8(10));
        uint64_t nl = "# ++ maskName a.lf ++ r#"(x);
        "# ++ a.loop.subtract ++ r#"
        total += __builtin_popcountll(nl & ~diff);
        i += 64;
    }
    return short_tail(p, n, key, w, i, total, pending);
}

static inline size_t count_packed(const unsigned char *p, size_t n,
                                 const unsigned char *key, size_t w) {
    if (w == 1) return packed_scan(p, n, key, 1);
    if (w == 2) return packed_scan(p, n, key, 2);
    if (w == 3) return packed_scan(p, n, key, 3);
    return packed_scan(p, n, key, 4);
}
"#

def mask (compact : Bool) := if compact then Compact.compactMask false else fusedMask 32

def step (a : Plan) (x : Input) (i : Nat) (p : Bool) : Nat × Bool :=
  let hits := mask a.hits (fusedMatches a.loop x i)
  let lf := mask a.lf fun k => load x.text i k == 10
  let (diff, out) := armSub (a.incoming.read p) lf hits
  (popclear lf diff, out)

inductive Loop (a : Plan) (x : Input) : Nat → Nat → Bool → Nat → Prop
  | stop : i ≤ x.n → x.n-i < x.w+63 →
      Tail a.loop x i total p result → Loop a x i total p result
  | more : i ≤ x.n → x.w+63 ≤ x.n-i → Reads a.loop x i →
      total + (step a x i p).1 < 2^64 →
      Loop a x (i+64) (total + (step a x i p).1) (step a x i p).2 result →
      Loop a x i total p result

def Run (x : Input) : Option Plan → Nat → Nat → Bool → Nat → Prop
  | none => Short.Run Five.helpers x
  | some a => Loop a {x with w := a.loop.isa.width x.w}

def Contract (scalar neon compact code : String) : Prop :=
  Five.helpers.scalar = scalar ∧ Five.helpers.vector = neon ∧
  (∃ c s, Compact.render (some c) s = compact ∧ c.swapped = false) ∧
  ∃ a, render a = code ∧ ∀ x, Allowed x → Run x a 0 0 false (reference x)

theorem unique {x a i t p r s} (h : Run x a i t p r) (g : Run x a i t p s) :
    r = s := by
  cases a with
  | none => exact Short.unique h g
  | some a =>
    simp only [Run] at h g
    induction h generalizing s with
    | stop _ _ ht => cases g <;> first | omega | apply tail_unique ht; assumption
    | more _ _ _ _ _ ih => cases g <;> first | omega | apply ih; assumption

end CLean.Packed
