/* Test-only executable semantics on hosts without the target ISA.
   Never in a production include path. */
#include <stdint.h>
#include <string.h>

typedef struct { unsigned char b[32]; } __m256i;
typedef __m256i __m256i_u;

static inline __m256i _mm256_loadu_si256(const __m256i_u *p) {
    __m256i r;
    memcpy(&r, p, sizeof r);
    return r;
}

static inline __m256i _mm256_set1_epi8(int byte) {
    __m256i r;
    memset(&r, byte, sizeof r);
    return r;
}

static inline __m256i _mm256_cmpeq_epi8(__m256i a, __m256i b) {
    for (int i = 0; i < 32; ++i) a.b[i] = a.b[i] == b.b[i] ? 255 : 0;
    return a;
}

static inline __m256i _mm256_and_si256(__m256i a, __m256i b) {
    for (int i = 0; i < 32; ++i) a.b[i] &= b.b[i];
    return a;
}

static inline uint32_t _mm256_movemask_epi8(__m256i a) {
    uint32_t m = 0;
    for (int i = 0; i < 32; ++i) m |= (uint32_t)(a.b[i] >> 7) << i;
    return m;
}

static inline unsigned char _subborrow_u64(unsigned char p, unsigned long long a,
                                          unsigned long long b, unsigned long long *d) {
    *d = a - b - p;
    return a < b || (p && a == b);
}
