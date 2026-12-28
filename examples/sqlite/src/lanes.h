/* ISA boundary. Low address = low bit. Zero-extend 32-bit movemasks. */
#include <immintrin.h>
#include <stdint.h>

struct cl_masks {
    uint64_t high, cont, nul;
};

#if CL_WIDTH == 64
static inline struct cl_masks cl_classify(__m512i x) {
    uint64_t high = _mm512_movepi8_mask(x);
    uint64_t cont = _mm512_cmpeq_epi8_mask(
        _mm512_and_si512(x, _mm512_set1_epi8(-64)), _mm512_set1_epi8(-128));
    uint64_t nul = _mm512_cmpeq_epi8_mask(x, _mm512_setzero_si512());
    return (struct cl_masks){high, cont, nul};
}

static inline struct cl_masks cl_load_tail(const unsigned char *z, uint64_t live) {
    return cl_classify(_mm512_mask_loadu_epi8(_mm512_set1_epi8(1), live, z));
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
