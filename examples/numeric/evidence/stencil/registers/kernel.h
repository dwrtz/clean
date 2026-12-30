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
        for (size_t i1 = 0; i1 < d[1]; ++i1) {
            size_t i2 = 0;
            for (; d[2] - i2 >= 4; i2 += 4) {
                float acc[4];
                #pragma clang loop unroll(full)
                for (size_t g = 0; g < 4; ++g) {
                    acc[g] = 0;
                }
                for (size_t i3 = 0; i3 < d[3]; ++i3) {
                    for (size_t i4 = 0; i4 < d[4]; ++i4) {
                        for (size_t i5 = 0; i5 < d[5]; ++i5) {
                            float ca[4], cb[4];
                            #pragma clang loop unroll(full)
                            for (size_t g = 0; g < 4; ++g) {
                                ca[g] = a[i0 * s[0] + i3 * s[0] + i1 * s[1] + i4 * s[1] + (i2 + g) + i5];
                                cb[g] = b[i3 * s[2] + i4 * s[3] + i5];
                            }
                            #pragma clang loop unroll(full)
                            for (size_t g = 0; g < 4; ++g) {
                                acc[g] = acc[g] + ca[g] * cb[g];
                            }
                        }
                    }
                }
                #pragma clang loop unroll(full)
                for (size_t g = 0; g < 4; ++g) {
                    out[i0 * (d[1] * d[2]) + i1 * (d[2]) + (i2 + g)] = acc[g];
                }
            }
            for (; i2 < d[2]; ++i2) {
                float acc = 0;
                for (size_t i3 = 0; i3 < d[3]; ++i3) {
                    for (size_t i4 = 0; i4 < d[4]; ++i4) {
                        for (size_t i5 = 0; i5 < d[5]; ++i5) {
                            acc = acc + a[i0 * s[0] + i3 * s[0] + i1 * s[1] + i4 * s[1] + i2 + i5] * b[i3 * s[2] + i4 * s[3] + i5];
                        }
                    }
                }
                out[i0 * (d[1] * d[2]) + i1 * (d[2]) + i2] = acc;
            }
        }
    }
}
