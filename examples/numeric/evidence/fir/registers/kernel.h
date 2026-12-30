#include <stddef.h>
#include <stdint.h>
#ifdef __FAST_MATH__
#error strict floating point required
#endif

static inline void compute(const size_t *restrict d, const size_t *restrict s,
        const float *restrict a, const float *restrict b,
        float *restrict out) {
    #pragma clang fp contract(off) reassociate(off)
    (void)s;
    size_t i0 = 0;
    for (; d[0] - i0 >= 4; i0 += 4) {
        float acc[4];
        #pragma clang loop unroll(full)
        for (size_t g = 0; g < 4; ++g) {
            acc[g] = 0;
        }
        for (size_t i1 = 0; i1 < d[1]; ++i1) {
            float ca[4], cb[4];
            #pragma clang loop unroll(full)
            for (size_t g = 0; g < 4; ++g) {
                ca[g] = a[(i0 + g) + i1];
                cb[g] = b[(d[1] - 1 - i1)];
            }
            #pragma clang loop unroll(full)
            for (size_t g = 0; g < 4; ++g) {
                acc[g] = acc[g] + ca[g] * cb[g];
            }
        }
        #pragma clang loop unroll(full)
        for (size_t g = 0; g < 4; ++g) {
            out[(i0 + g)] = acc[g];
        }
    }
    for (; i0 < d[0]; ++i0) {
        float acc = 0;
        for (size_t i1 = 0; i1 < d[1]; ++i1) {
            acc = acc + a[i0 + i1] * b[(d[1] - 1 - i1)];
        }
        out[i0] = acc;
    }
}
