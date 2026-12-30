#include <stddef.h>
#include <stdint.h>
#include <arm_neon.h>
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
            for (; d[2] - i2 >= 8; i2 += 8) {
                float32x4_t acc[2];
                #pragma clang loop unroll(full)
                for (size_t g = 0; g < 2; ++g) {
                    acc[g] = vdupq_n_f32(0);
                }
                for (size_t i3 = 0; i3 < d[3]; ++i3) {
                    for (size_t i4 = 0; i4 < d[4]; ++i4) {
                        if (0 < d[5]) {
                            size_t i5 = 0;
                            float32x4_t ca[2], cb[2];
                            #pragma clang loop unroll(full)
                            for (size_t g = 0; g < 2; ++g) {
                                ca[g] = vld1q_f32(&a[i0 * s[0] + i3 * s[0] + i1 * s[1] + i4 * s[1] + (i2 + g * 4) + i5]);
                                cb[g] = vdupq_n_f32(b[i3 * s[2] + i4 * s[3] + i5]);
                            }
                            for (; i5 + 1 < d[5]; ++i5) {
                                float32x4_t na[2], nb[2];
                                #pragma clang loop unroll(full)
                                for (size_t g = 0; g < 2; ++g) {
                                    na[g] = vld1q_f32(&a[i0 * s[0] + i3 * s[0] + i1 * s[1] + i4 * s[1] + (i2 + g * 4) + (i5 + 1)]);
                                    nb[g] = vdupq_n_f32(b[i3 * s[2] + i4 * s[3] + (i5 + 1)]);
                                }
                                #pragma clang loop unroll(full)
                                for (size_t g = 0; g < 2; ++g) {
                                    acc[g] = vaddq_f32(acc[g], vmulq_f32(ca[g], cb[g]));
                                }
                                #pragma clang loop unroll(full)
                                for (size_t g = 0; g < 2; ++g) {
                                    ca[g] = na[g];
                                    cb[g] = nb[g];
                                }
                            }
                            #pragma clang loop unroll(full)
                            for (size_t g = 0; g < 2; ++g) {
                                acc[g] = vaddq_f32(acc[g], vmulq_f32(ca[g], cb[g]));
                            }
                        }
                    }
                }
                #pragma clang loop unroll(full)
                for (size_t g = 0; g < 2; ++g) {
                    vst1q_f32(&out[i0 * (d[1] * d[2]) + i1 * (d[2]) + (i2 + g * 4)], acc[g]);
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
