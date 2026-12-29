/* 32 byte predicates for the unverified CLI filters and directory walker.
   All mask inputs are comparison results (0 or 255 in each lane). */
#ifndef CGREP_BYTEVEC_H
#define CGREP_BYTEVEC_H
#include <stdint.h>
#ifdef __aarch64__
#include <arm_neon.h>
typedef uint8x16x2_t bytes32;
static inline bytes32 load32(const unsigned char *p) { return vld1q_u8_x2(p); }
static inline bytes32 splat32(int x) {
    uint8x16_t b = vdupq_n_u8((uint8_t)x);
    return (bytes32){{b,b}};
}
#define BYTE_PAIR(name,op) \
    static inline bytes32 name(bytes32 x, bytes32 y) { \
        return (bytes32){{op(x.val[0],y.val[0]), op(x.val[1],y.val[1])}}; \
    }
BYTE_PAIR(and32, vandq_u8)
BYTE_PAIR(or32, vorrq_u8)
BYTE_PAIR(add32, vaddq_u8)
BYTE_PAIR(min32, vminq_u8)
BYTE_PAIR(eq32, vceqq_u8)
static inline uint8x16_t signed_gt(uint8x16_t a, uint8x16_t b) {
    return vcgtq_s8(vreinterpretq_s8_u8(a), vreinterpretq_s8_u8(b));
}
BYTE_PAIR(gt32, signed_gt)
#undef BYTE_PAIR
static inline unsigned bits16(uint8x16_t x) {
    const uint8x16_t w = {1,2,4,8,16,32,64,128,1,2,4,8,16,32,64,128};
    uint8x16_t v = vandq_u8(x,w);
    return vaddv_u8(vget_low_u8(v)) + 256u * vaddv_u8(vget_high_u8(v));
}
static inline unsigned mask32(bytes32 x) {
    return bits16(x.val[0]) + 65536u * bits16(x.val[1]);
}
static inline unsigned char borrow64(unsigned char p, uint64_t a, uint64_t b,
                                     unsigned long long *d) {
    *d = a - b - p;
    return a < b || (a == b && p);
}
#else
#include <immintrin.h>
typedef __m256i bytes32;
static inline bytes32 load32(const unsigned char *p) {
    return _mm256_loadu_si256((const __m256i_u *)p);
}
#define splat32 _mm256_set1_epi8
#define and32 _mm256_and_si256
#define or32 _mm256_or_si256
#define add32 _mm256_add_epi8
#define min32 _mm256_min_epu8
#define eq32 _mm256_cmpeq_epi8
#define gt32 _mm256_cmpgt_epi8
#define mask32 _mm256_movemask_epi8
#define borrow64 _subborrow_u64
#endif
#endif
