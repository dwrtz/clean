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
    for (size_t i0 = 0; i0 < d[0]; ++i0) {
        float acc = 0;
        for (size_t i1 = 0; i1 < d[1]; ++i1) {
            acc = acc + a[i0 + i1] * b[(d[1] - 1 - i1)];
        }
        out[i0] = acc;
    }
}
