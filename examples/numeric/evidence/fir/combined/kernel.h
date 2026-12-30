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
    if (!d[0]) return;
    for (size_t i0 = 0; i0 < d[0]; ++i0) {
        out[i0] = 0;
    }
    for (size_t xb = 0; xb < d[0]; xb += 64) {
        size_t xe = d[0] - xb < 64 ? d[0] : xb + 64;
        for (size_t kb = 0; kb < d[1]; kb += 32) {
            size_t ke = d[1] - kb < 32 ? d[1] : kb + 32;
            size_t i0 = xb;
            for (; xe - i0 >= 16; i0 += 16) {
                float32x4_t acc[4];
                #pragma clang loop unroll(full)
                for (size_t g = 0; g < 4; ++g) {
                    acc[g] = vld1q_f32(&out[(i0 + g * 4)]);
                }
                if (kb < ke) {
                    size_t i1 = kb;
                    float32x4_t ca[4], cb[4];
                    #pragma clang loop unroll(full)
                    for (size_t g = 0; g < 4; ++g) {
                        ca[g] = vld1q_f32(&a[(i0 + g * 4) + i1]);
                        cb[g] = vdupq_n_f32(b[(d[1] - 1 - i1)]);
                    }
                    for (; i1 + 1 < ke; ++i1) {
                        float32x4_t na[4], nb[4];
                        #pragma clang loop unroll(full)
                        for (size_t g = 0; g < 4; ++g) {
                            na[g] = vld1q_f32(&a[(i0 + g * 4) + (i1 + 1)]);
                            nb[g] = vdupq_n_f32(b[(d[1] - 1 - (i1 + 1))]);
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
                    vst1q_f32(&out[(i0 + g * 4)], acc[g]);
                }
            }
            for (; i0 < xe; ++i0) {
                float acc = out[i0];
                for (size_t i1 = kb; i1 < ke; ++i1) {
                    acc = acc + a[i0 + i1] * b[(d[1] - 1 - i1)];
                }
                out[i0] = acc;
            }
        }
    }
}
