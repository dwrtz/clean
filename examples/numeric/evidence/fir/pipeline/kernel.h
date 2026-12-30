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
    size_t i0 = 0;
    for (; d[0] - i0 >= 8; i0 += 8) {
        float32x4_t acc[2];
        #pragma clang loop unroll(full)
        for (size_t g = 0; g < 2; ++g) {
            acc[g] = vdupq_n_f32(0);
        }
        if (0 < d[1]) {
            size_t i1 = 0;
            float32x4_t ca[2], cb[2];
            #pragma clang loop unroll(full)
            for (size_t g = 0; g < 2; ++g) {
                ca[g] = vld1q_f32(&a[(i0 + g * 4) + i1]);
                cb[g] = vdupq_n_f32(b[(d[1] - 1 - i1)]);
            }
            for (; i1 + 1 < d[1]; ++i1) {
                float32x4_t na[2], nb[2];
                #pragma clang loop unroll(full)
                for (size_t g = 0; g < 2; ++g) {
                    na[g] = vld1q_f32(&a[(i0 + g * 4) + (i1 + 1)]);
                    nb[g] = vdupq_n_f32(b[(d[1] - 1 - (i1 + 1))]);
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
        #pragma clang loop unroll(full)
        for (size_t g = 0; g < 2; ++g) {
            vst1q_f32(&out[(i0 + g * 4)], acc[g]);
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
