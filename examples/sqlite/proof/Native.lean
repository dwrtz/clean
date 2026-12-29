import Scan
import Partial
import Masked

namespace SQLite.Native
open CLean.Simd Scan

/- Closed loop grammar. Reuse Scan for the scalar suffix, call edges,
   loads and integer updates. The full and final native blocks below
   expose the actual lane operations before refinement to Masks. -/
def loopText : String := r##"/* Input is an exact byte span. No padding or UTF-8 validity required. */
#include "lanes.h"
#include "Tail/checked.c"

static int clean_length(const unsigned char *z, int n) {
    uint64_t carry = 0;
    unsigned total = 0;
    CL_HINT
    while (n >= CL_WIDTH) {
        struct cl_masks m = cl_load(z);
        if (m.nul) break;
        uint64_t skip = cl_skip(m.high, m.cont, carry);
        carry = m.high >> (CL_WIDTH - 1);
        total += CL_WIDTH - __builtin_popcountll(skip);
        z += CL_WIDTH;
        n -= CL_WIDTH;
    }
#if CL_WIDTH == 64
    if (n > 0 && n < 64) {
        uint64_t live = (1ULL << n) - 1;
        struct cl_masks m = cl_load_tail(z, live);
        if (!m.nul) {
            uint64_t skip = cl_skip(m.high, m.cont, carry);
            total += n - __builtin_popcountll(skip);
            return (int)total;
        }
    }
#endif
    while (n > 0 && *z) {
        total += (unsigned)cl_step(carry, *z);
        carry = *z >> 7;
        ++z;
        --n;
    }
    return (int)total;
}
"##

structure Plan where
  signedCompare : Bool
  filler : UInt8

def lanesText (a : Plan) := r##"/* ISA boundary. Low address = low bit. Zero-extend 32-bit movemasks. */
#ifdef __aarch64__
#include <arm_neon.h>
#else
#include <immintrin.h>
#endif
#include <stdint.h>

struct cl_masks {
    uint64_t high, cont, nul;
};

#ifdef __aarch64__
#if CL_WIDTH != 16
#error NEON profile uses 16 lanes
#endif
static inline uint32_t cl_pack(uint8x16_t x) {
    const uint8x16_t weights = {1,2,4,8,16,32,64,128,1,2,4,8,16,32,64,128};
    uint8x16_t v = vandq_u8(x, weights);
    return vaddv_u8(vget_low_u8(v)) + 256u * vaddv_u8(vget_high_u8(v));
}

static inline struct cl_masks cl_load(const unsigned char *z) {
    uint8x16_t x = vld1q_u8(z);
    uint64_t high = "## ++ (if a.signedCompare then
      "cl_pack(vcltq_s8(vreinterpretq_s8_u8(x), vdupq_n_s8(0)))" else
      "cl_pack(vcgeq_u8(x, vdupq_n_u8(128)))") ++ r##";
    uint64_t cont = cl_pack(vceqq_u8(vandq_u8(x, vdupq_n_u8(192)), vdupq_n_u8(128)));
    uint64_t nul = cl_pack(vceqq_u8(x, vdupq_n_u8(0)));
    return (struct cl_masks){high, cont, nul};
}
#elif CL_WIDTH == 64
static inline struct cl_masks cl_classify(__m512i x) {
    uint64_t high = _mm512_movepi8_mask(x);
    uint64_t cont = _mm512_cmpeq_epi8_mask(
        _mm512_and_si512(x, _mm512_set1_epi8(-64)), _mm512_set1_epi8(-128));
    uint64_t nul = _mm512_cmpeq_epi8_mask(x, _mm512_setzero_si512());
    return (struct cl_masks){high, cont, nul};
}

static inline struct cl_masks cl_load_tail(const unsigned char *z, uint64_t live) {
    return cl_classify(_mm512_mask_loadu_epi8(_mm512_set1_epi8("## ++
      toString a.filler.toNat ++ r##"), live, z));
}

static inline struct cl_masks cl_load(const unsigned char *z) {
    return cl_classify(_mm512_loadu_si512(z));
}
#else
static inline struct cl_masks cl_load(const unsigned char *z) {
#if CL_WIDTH == 16
    __m128i x = _mm_loadu_si128((const __m128i_u *)z);
    uint64_t high = (uint32_t)_mm_movemask_epi8(x);
    uint64_t cont = (uint32_t)_mm_movemask_epi8(_mm_cmpeq_epi8(
        _mm_and_si128(x, _mm_set1_epi8(-64)), _mm_set1_epi8(-128)));
    uint64_t nul = (uint32_t)_mm_movemask_epi8(_mm_cmpeq_epi8(x, _mm_setzero_si128()));
#elif CL_WIDTH == 32
    __m256i x = _mm256_loadu_si256((const __m256i_u *)z);
    uint64_t high = (uint32_t)_mm256_movemask_epi8(x);
    uint64_t cont = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(
        _mm256_and_si256(x, _mm256_set1_epi8(-64)), _mm256_set1_epi8(-128)));
    uint64_t nul = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(x, _mm256_setzero_si256()));
#else
#error Unsupported vector width
#endif
    return (struct cl_masks){high, cont, nul};
}
#endif
"##

def sign (a : Plan) (b : UInt8) : Bool :=
  if a.signedCompare then decide (b.toInt8 < 0) else decide (128 ≤ b)

def arm (p : UInt8 → Bool) (xs : List UInt8) :=
  UInt64.ofNat (bits16 fun i => p (xs[i]?.getD 0))

def full (a : Plan) (prev : Bool) (xs : List UInt8) :=
  if xs.length = 16 then
    let high := arm (sign a) xs
    let cont := arm (fun b => (b &&& 192) == 128) xs
    let nul := arm (· == 0) xs
    if nul = 0 then
      let skip := Tail.cl_skip high cont (UInt64.ofNat prev.toNat)
      some (xs.length - Masks.popcount skip, high >>> UInt64.ofNat (xs.length-1))
    else none
  else Masks.block prev xs

def partialBlock (a : Plan) (prev : Bool) (xs : List UInt8) :=
  let live := Partial.active xs.length
  let v := masked64 xs live a.filler
  if Masks.movemask (· == 0) v = 0 then
    some (xs.length - Masks.popcount (Masks.skipMask prev v))
  else none

def finishNative (a : Plan) (width i total : Nat) (prev : Bool) (xs : List UInt8) : Result :=
  if width = 64 ∧ 0 < xs.length ∧ xs.length < 64 then
    match partialBlock a prev xs with
    | none => Access.thenDo ⟨i,total,xs.length,0,0⟩ (scalar i total prev xs)
    | some n => ⟨total+n,[⟨i,total,xs.length,xs.length,n⟩]⟩
  else scalar i total prev xs

def execute (a : Plan) (width i total : Nat) (prev : Bool) (xs : List UInt8) : Result :=
  if 0 < width ∧ width ≤ xs.length then
    match full a prev (xs.take width) with
    | none => Access.thenDo ⟨i,total,width,0,0⟩ (scalar i total prev xs)
    | some (n,bit) =>
        Access.thenDo ⟨i,total,width,width,n⟩
          (execute a width (i+width) (total+n) (bit == 1) (xs.drop width))
  else finishNative a width i total prev xs
termination_by xs.length
decreasing_by rw [List.length_drop]; omega

def Contract (kernel lanes : String) : Prop :=
  ∃ a, kernel = loopText ∧ lanes = lanesText a ∧
    (∀ xs : List UInt8, xs.length < 64 →
      ∀ j < 64, (Partial.active xs.length).toNat.testBit j → j < xs.length) ∧
    ∀ w, w = 16 ∨ w = 32 ∨ w = 64 → ∀ xs : List UInt8, xs.length < 2^31 →
      let r := execute a w 0 0 false xs
      r.value = Length.upstream xs ∧ (∀ e ∈ r.loads, Safe xs.length e) ∧
      (Int32.ofNat r.value).toInt = (Length.upstream xs : Int)

/-- Signed high-byte compare and unsigned threshold agree, including
    all malformed sequences. -/
theorem high (a : Plan) : sign a = Masks.sign := by
  rw [Masks.highBit]
  funext b
  unfold sign
  split
  · have all : ∀ i : Fin 256, decide ((UInt8.ofFin i).toInt8 < 0) = Length.high (UInt8.ofFin i) :=
      by decide +kernel
    exact all b.toFin
  · rfl

end SQLite.Native
