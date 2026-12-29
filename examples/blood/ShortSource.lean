import ShortSpec
import Neon

namespace CLean.Short
open Simd

/- A closed, bidirectional grammar. The elaborator proposes a parse.
   Both *entire* headers must round-trip in the kernel, including the
   loop guards, types, calls, casts and return statements. -/
inductive Reduction | lanes | words deriving Repr
inductive Carry | pending | zero deriving Repr

def Carry.read : Carry → Bool → Bool
  | .pending, p => p
  | .zero, _ => false

def Carry.c : Carry → String
  | .pending => "pending"
  | .zero => "0"

inductive Guard
  | never
  | empty (multiple : Bool) (incoming : Carry) (test : MaskExpr)
  deriving Repr

def Guard.render : Guard → String
  | .never => ""
  | .empty multiple incoming test =>
    "        uint8x16_t any = " ++ test.render ++ r#";
        if ("# ++ (if multiple then "w > 1 && " else "") ++ "!" ++ incoming.c ++ r#" && !vmaxvq_u8(any)) {
            i += 64;
            continue;
        }
"#

def Guard.skip (p : Bool) (w : Nat) (m : Lanes) : Guard → Bool
  | .never => false
  | .empty multiple incoming test =>
    (!multiple || decide (w > 1)) && !(incoming.read p) && !(test.nonzero m)

def Guard.carries : Guard → Bool
  | .never => true
  | .empty _ c _ => c.read true

def Guard.complete : Guard → Bool
  | .never => true
  | .empty _ _ test => test.complete

inductive ISA
  | avx2
  | neon
  | fused (guard : Guard) (specialize : Bool)
  deriving Repr

def ISA.guard : ISA → Guard
  | .fused g _ => g
  | _ => .never

def ISA.width (w : Nat) : ISA → Nat
  | .fused _ true => if w = 1 then 1 else if w = 2 then 2 else if w = 3 then 3 else 4
  | _ => w

structure Program where
  isa : ISA
  reduce : Reduction
  displacement : Nat
  hitShift : Nat
  lfShift : Nat
  borrow : Carry
  final : Carry

def Program.scalar (a : Program) : String :=
  r#"static inline size_t short_tail(const unsigned char *p, size_t n,
                                const unsigned char *key, size_t w,
                                size_t i, size_t total, unsigned char pending) {
    for (; i < n; ++i) {
        if (p[i] == 10) {
            total += pending;
            pending = 0;
        } else if (w <= n - i) {
            unsigned equal = 1;
            for (size_t j = 0; j < w; ++j) equal &= p[i + j] == key[j];
            pending |= equal;
        }
    }
    return total + "# ++ a.final.c ++ r#";
}

static inline size_t count_scalar(const unsigned char *p, size_t n,
                                  const unsigned char *key, size_t w) {
    return short_tail(p, n, key, w, 0, 0, 0);
}
"#

def Reduction.init : Reduction → String
  | .lanes => "__m256i m = _mm256_set1_epi8(-1);"
  | .words => "uint32_t m = UINT32_MAX;"

def Reduction.update : Reduction → String
  | .lanes => "m = _mm256_and_si256(m, eq);"
  | .words => "m &= (uint32_t)_mm256_movemask_epi8(eq);"

def Reduction.result : Reduction → String
  | .lanes => "(uint32_t)_mm256_movemask_epi8(m)"
  | .words => "m"

def Program.avxPiece (a : Program) : String :=
  r#"static inline uint32_t short_piece(const unsigned char *p, const unsigned char *key,
                                   size_t w, uint32_t *lf) {
    __m256i x = _mm256_loadu_si256((const __m256i_u *)p);
    *lf = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(x, _mm256_set1_epi8(10)));
    "# ++ a.reduce.init ++ r#"
    for (size_t j = 0; j < w; ++j) {
        x = _mm256_loadu_si256((const __m256i_u *)(p + j"# ++
          (if a.displacement = 0 then "" else " + " ++ toString a.displacement) ++ r#"));
        __m256i eq = _mm256_cmpeq_epi8(x, _mm256_set1_epi8((char)key[j]));
        "# ++ a.reduce.update ++ r#"
    }
    return "# ++ a.reduce.result ++ r#";
}

"#

def Program.neonPiece (a : Program) : String :=
  r#"static inline uint32_t short_bits(uint8x16_t x) {
    const uint8x16_t weights = {1,2,4,8,16,32,64,128,1,2,4,8,16,32,64,128};
    uint8x16_t v = vandq_u8(x, weights);
    return vaddv_u8(vget_low_u8(v)) + 256u * vaddv_u8(vget_high_u8(v));
}

static inline uint32_t short_pack(uint8x16_t a, uint8x16_t b) {
    return short_bits(a) + 65536u * short_bits(b);
}

static inline uint32_t short_piece(const unsigned char *p, const unsigned char *key,
                                   size_t w, uint32_t *lf) {
    uint8x16x2_t x = vld1q_u8_x2(p);
    uint8x16_t line = vdupq_n_u8(10);
    *lf = short_pack(vceqq_u8(x.val[0], line), vceqq_u8(x.val[1], line));
    "# ++ (match a.reduce with
      | .lanes => "uint8x16_t a = vdupq_n_u8(255), b = vdupq_n_u8(255);"
      | .words => "uint32_t m = UINT32_MAX;") ++ r#"
    for (size_t j = 0; j < w; ++j) {
        x = vld1q_u8_x2(p + j"# ++
          (if a.displacement = 0 then "" else " + " ++ toString a.displacement) ++ r#");
        uint8x16_t k = vdupq_n_u8(key[j]);
        uint8x16_t lo = vceqq_u8(x.val[0], k), hi = vceqq_u8(x.val[1], k);
        "# ++ (match a.reduce with
          | .lanes => "a = vandq_u8(a, lo);\n        b = vandq_u8(b, hi);"
          | .words => "m &= short_pack(lo, hi);") ++ r#"
    }
    return "# ++ (match a.reduce with
      | .lanes => "short_pack(a, b)"
      | .words => "m") ++ r#";
}

"#

def Program.subtract (a : Program) : String :=
  match a.isa with
  | .avx2 => r#"unsigned long long diff;
        pending = _subborrow_u64("# ++ a.borrow.c ++ r#", nl, hits, &diff);"#
  | .neon | .fused .. => "unsigned char incoming = " ++ a.borrow.c ++ r#";
        uint64_t diff = nl - hits - incoming;
        pending = (nl < hits) | ((nl == hits) & incoming);"#

/-- Both mask calls use the same shift. The first comparison reuses
    the unshifted load. Only subsequent loads have a displacement. -/
def Program.fused (a : Program) (g : Guard) (specialize : Bool) : String :=
  r#"static inline uint32_t short_pack(uint8x16_t a, uint8x16_t b) {
    const uint8x16_t weights = {1,2,4,8,16,32,64,128,1,2,4,8,16,32,64,128};
    uint8x16_t pairs = vpaddq_u8(vandq_u8(a, weights), vandq_u8(b, weights));
    uint8x8_t quads = vpadd_u8(vget_low_u8(pairs), vget_high_u8(pairs));
    uint8x8_t bytes = vpadd_u8(quads, quads);
    return vget_lane_u32(vreinterpret_u32_u8(bytes), 0);
}

static inline uint64_t short_mask(uint8x16x4_t x) {
    uint64_t lo = short_pack(x.val[0], x.val[1]);
    uint64_t hi = short_pack(x.val[2], x.val[3]);
    return lo | (hi << "# ++ toString a.hitShift ++ r#");
}

static inline size_t "# ++ (if specialize then "short_scan" else "count_short") ++ r#"(const unsigned char *p, size_t n,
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
"# ++ g.render ++ r#"        uint64_t hits = short_mask(m);
        for (unsigned k = 0; k < 4; ++k)
            x.val[k] = vceqq_u8(x.val[k], vdupq_n_u8(10));
        uint64_t nl = short_mask(x);
        "# ++ a.subtract ++ r#"
        total += __builtin_popcountll(nl & ~diff);
        i += 64;
    }
    return short_tail(p, n, key, w, i, total, pending);
}
"# ++ (if specialize then r#"
static inline size_t count_short(const unsigned char *p, size_t n,
                                 const unsigned char *key, size_t w) {
    if (w == 1) return short_scan(p, n, key, 1);
    if (w == 2) return short_scan(p, n, key, 2);
    if (w == 3) return short_scan(p, n, key, 3);
    return short_scan(p, n, key, 4);
}
"# else "\n")

def Program.vector (a : Program) : String :=
  match a.isa with
  | .fused g specialize => a.fused g specialize
  | .avx2 | .neon =>
    (match a.isa with
     | .avx2 => a.avxPiece
     | _ => a.neonPiece) ++ r#"static inline uint64_t short_block(const unsigned char *p, const unsigned char *key,
                                   size_t w, uint64_t *lf) {
    uint32_t a, b;
    uint64_t lo = short_piece(p, key, w, &a);
    uint64_t hi = short_piece(p + 32, key, w, &b);
    *lf = a | ((uint64_t)b << "# ++ toString a.lfShift ++ r#");
    return lo | (hi << "# ++ toString a.hitShift ++ r#");
}

static inline size_t count_short(const unsigned char *p, size_t n,
                                 const unsigned char *key, size_t w) {
    size_t i = 0, total = 0;
    unsigned char pending = 0;
    while (n - i >= w + 63) {
        uint64_t nl;
        uint64_t hits = short_block(p + i, key, w, &nl);
        "# ++ a.subtract ++ r#"
        total += __builtin_popcountll(nl & ~diff);
        i += 64;
    }
    return short_tail(p, n, key, w, i, total, pending);
}
"#

/-- Semantics of a left-to-right conjunction with an all-ones seed.
    Each inner iteration reads one key byte and a shifted vector. -/
def cmp (x : Input) (i d j : Nat) : Lanes :=
  fun k => load x.text (i+j+d) k == x.key j

def laneAnd (f : Nat → Lanes) : Nat → Lanes
  | 0 => fun _ => true
  | n+1 => fun k => laneAnd f n k && f n k

def ISA.bits : ISA → Lanes → Nat
  | .avx2 => pack 32
  | .neon => neonMask
  | .fused .. => pairMask

def ISA.subtract : ISA → Bool → Nat → Nat → UInt64 × Bool
  | .avx2 => subborrow
  | .neon | .fused .. => armSub

def wordAnd (isa : ISA) (f : Nat → Lanes) : Nat → Nat
  | 0 => 4294967295
  | n+1 => wordAnd isa f n &&& isa.bits (f n)

def piece (a : Program) (x : Input) (i : Nat) : Nat :=
  let f := cmp x i a.displacement
  match a.reduce with
  | .lanes => a.isa.bits (laneAnd f x.w)
  | .words => wordAnd a.isa f x.w

def nl (a : Program) (x : Input) (i : Nat) := a.isa.bits fun k => load x.text i k == 10

def twoPieces (a : Program) (x : Input) (i : Nat) (p : Bool) :=
  let lf := join (nl a x i) (nl a x (i+32)) a.lfShift
  let hits := join (piece a x i) (piece a x (i+32)) a.hitShift
  let (diff, out) := a.isa.subtract (a.borrow.read p) lf hits
  (popclear lf diff, out)

def fusedMatches (a : Program) (x : Input) (i : Nat) :=
  laneAnd (fun j => cmp x i (if j = 0 then 0 else a.displacement) j) x.w

def fusedMask (shift : Nat) (f : Lanes) :=
  join (pairMask f) (pairMask fun k => f (32+k)) shift

def block (a : Program) (x : Input) (i : Nat) (p : Bool) : Nat × Bool :=
  match a.isa with
  | .fused g _ =>
    let m := fusedMatches a x i
    if g.skip p x.w m then (0, p)
    else
      let hits := fusedMask a.hitShift m
      let lf := fusedMask a.hitShift fun k => load x.text i k == 10
      let (diff, out) := armSub (a.borrow.read p) lf hits
      (popclear lf diff, out)
  | _ => twoPieces a x i p

/-- Safety checks in the semantics only. Spans are exact. A successful
    block has all 64 bytes available for *each* shifted comparison. -/
structure Reads (a : Program) (x : Input) (i : Nat) : Prop where
  shifts : a.hitShift < 64 ∧ a.lfShift < 64
  lines : ∀ k < 64, i+k < x.n
  bytes : ∀ j < x.w, ∀ k < 64, i+j+a.displacement+k < x.n
  loop : x.w + 63 < 2^64 ∧ i + 64 ≤ x.n

def equal (x : Input) (i : Nat) : Nat → Bool
  | 0 => true
  | j+1 => equal x i j && (x.text (i+j) == x.key j)

def tick (x : Input) (i : Nat) (p : Bool) : Nat × Bool :=
  if x.text i = 10 then (p.toNat, false)
  else if x.w ≤ x.n-i then (0, p || equal x i x.w) else (0, p)

/-- Finite big-step runs. Failed read, arithmetic overflow or nontermination
    has no derivation. The vector loop exits to the *same* scalar suffix. -/
inductive Tail (a : Program) (x : Input) : Nat → Nat → Bool → Nat → Prop
  | done : total + (a.final.read p).toNat < 2^64 →
      Tail a x x.n total p (total + (a.final.read p).toNat)
  | next : i < x.n →
      (x.w ≤ x.n-i → ∀ j < x.w, i+j < x.n) →
      total + (tick x i p).1 < 2^64 →
      Tail a x (i+1) (total + (tick x i p).1) (tick x i p).2 result →
      Tail a x i total p result

inductive Loop (a : Program) (x : Input) : Nat → Nat → Bool → Nat → Prop
  | stop : i ≤ x.n → x.n-i < x.w+63 →
      Tail a x i total p result → Loop a x i total p result
  | more : i ≤ x.n → x.w+63 ≤ x.n-i → Reads a x i →
      total + (block a x i p).1 < 2^64 →
      Loop a x (i+64) (total + (block a x i p).1) (block a x i p).2 result →
      Loop a x i total p result

/-- The same selected width is passed to the loop and its scalar suffix. -/
def Run (a : Program) (x : Input) := Loop a { x with w := a.isa.width x.w }

/-- The public challenge. Only the owner chooses the admissible inputs
    and result. The agent supplies a checked parse and finite executions. -/
def Contract (scalar vector : String) : Prop :=
  ∃ a : Program, a.scalar = scalar ∧ a.vector = vector ∧
    ∀ x, Allowed x →
      Tail a x 0 0 false (reference x) ∧ Run a x 0 0 false (reference x)

theorem tail_unique {a x i t p r s} (h : Tail a x i t p r) (g : Tail a x i t p s) :
    r = s := by
  induction h generalizing s with
  | done => cases g <;> first | rfl | omega
  | next _ _ _ _ ih => cases g <;> first | omega | apply ih; assumption

theorem unique {a x i t p r s} (h : Run a x i t p r) (g : Run a x i t p s) :
    r = s := by
  unfold Run at h g
  induction h generalizing s with
  | stop _ _ ht => cases g <;> first | omega | apply tail_unique ht; assumption
  | more _ _ _ _ _ ih => cases g <;> first | omega | apply ih; assumption

end CLean.Short
