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
    if (!d[0] || !d[1] || !d[2]) return;
    for (size_t i0 = 0; i0 < d[0]; ++i0) {
        for (size_t i1 = 0; i1 < d[1]; ++i1) {
            for (size_t i2 = 0; i2 < d[2]; ++i2) {
                out[i0 * (d[1] * d[2]) + i1 * (d[2]) + i2] = 0;
            }
        }
    }
    for (size_t xb = 0; xb < d[2]; xb += 64) {
        size_t xe = d[2] - xb < 64 ? d[2] : xb + 64;
        for (size_t i3 = 0; i3 < d[3]; ++i3) {
            for (size_t i4 = 0; i4 < d[4]; ++i4) {
                for (size_t kb = 0; kb < d[5]; kb += 32) {
                    size_t ke = d[5] - kb < 32 ? d[5] : kb + 32;
                    for (size_t i1 = 0; i1 < d[1]; ++i1) {
                        for (size_t i0 = 0; i0 < d[0]; ++i0) {
                            size_t i2 = xb;
                            for (; xe - i2 >= 16; i2 += 16) {
                                float32x4_t acc[4];
                                #pragma clang loop unroll(full)
                                for (size_t g = 0; g < 4; ++g) {
                                    acc[g] = vld1q_f32(&out[i0 * (d[1] * d[2]) + i1 * (d[2]) + (i2 + g * 4)]);
                                }
                                if (kb < ke) {
                                    size_t i5 = kb;
                                    float32x4_t ca[4], cb[4];
                                    #pragma clang loop unroll(full)
                                    for (size_t g = 0; g < 4; ++g) {
                                        ca[g] = vld1q_f32(&a[i0 * s[0] + i3 * s[0] + i1 * s[1] + i4 * s[1] + (i2 + g * 4) + i5]);
                                        cb[g] = vdupq_n_f32(b[i3 * s[2] + i4 * s[3] + i5]);
                                    }
                                    for (; i5 + 1 < ke; ++i5) {
                                        float32x4_t na[4], nb[4];
                                        #pragma clang loop unroll(full)
                                        for (size_t g = 0; g < 4; ++g) {
                                            na[g] = vld1q_f32(&a[i0 * s[0] + i3 * s[0] + i1 * s[1] + i4 * s[1] + (i2 + g * 4) + (i5 + 1)]);
                                            nb[g] = vdupq_n_f32(b[i3 * s[2] + i4 * s[3] + (i5 + 1)]);
                                        }
                                        #pragma clang loop unroll(full)
                                        for (size_t g = 0; g < 4; ++g) {
                                            acc[g] = vaddq_f32(acc[g], vmulq_f32(ca[g], cb[g]));
                                        }
                                        #pragma clang loop unroll(full)
                                        for (size_t g = 0; g < 4; ++g) {
                                            ca[g] = na[g];
                                            cb[g] = nb[g];
                                        }
                                    }
                                    #pragma clang loop unroll(full)
                                    for (size_t g = 0; g < 4; ++g) {
                                        acc[g] = vaddq_f32(acc[g], vmulq_f32(ca[g], cb[g]));
                                    }
                                }
                                #pragma clang loop unroll(full)
                                for (size_t g = 0; g < 4; ++g) {
                                    vst1q_f32(&out[i0 * (d[1] * d[2]) + i1 * (d[2]) + (i2 + g * 4)], acc[g]);
                                }
                            }
                            for (; i2 < xe; ++i2) {
                                float acc = out[i0 * (d[1] * d[2]) + i1 * (d[2]) + i2];
                                for (size_t i5 = kb; i5 < ke; ++i5) {
                                    acc = acc + a[i0 * s[0] + i3 * s[0] + i1 * s[1] + i4 * s[1] + i2 + i5] * b[i3 * s[2] + i4 * s[3] + i5];
                                }
                                out[i0 * (d[1] * d[2]) + i1 * (d[2]) + i2] = acc;
                            }
                        }
                    }
                }
            }
        }
    }
}
