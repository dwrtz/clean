#include <stddef.h>
#include <stdint.h>
#include <arm_neon.h>

static inline void compute(const size_t *restrict d, const size_t *restrict s,
        const uint8_t *restrict a, const uint8_t *restrict b,
        uint32_t *restrict out) {
    (void)s;
    for (size_t i0 = 0; i0 < d[0]; ++i0) {
        size_t i1 = 0;
        for (; d[1] - i1 >= 8; i1 += 8) {
            uint32x4_t lo[1], hi[1];
            #pragma clang loop unroll(full)
            for (size_t g = 0; g < 1; ++g) {
                lo[g] = vdupq_n_u32(0);
                hi[g] = vdupq_n_u32(0);
            }
            if (0 < d[2]) {
                size_t i2 = 0;
                uint8x8_t ca[1], cb[1];
                #pragma clang loop unroll(full)
                for (size_t g = 0; g < 1; ++g) {
                    ca[g] = vdup_n_u8(a[i0 * s[0] + i2]);
                    cb[g] = vld1_u8(&b[i2 * s[1] + (i1 + g * 8)]);
                }
                for (; i2 + 1 < d[2]; ++i2) {
                    uint8x8_t na[1], nb[1];
                    #pragma clang loop unroll(full)
                    for (size_t g = 0; g < 1; ++g) {
                        na[g] = vdup_n_u8(a[i0 * s[0] + (i2 + 1)]);
                        nb[g] = vld1_u8(&b[(i2 + 1) * s[1] + (i1 + g * 8)]);
                    }
                    #pragma clang loop unroll(full)
                    for (size_t g = 0; g < 1; ++g) {
                        uint16x8_t z = vmull_u8(ca[g], cb[g]);
                        lo[g] = vaddw_u16(lo[g], vget_low_u16(z));
                        hi[g] = vaddw_u16(hi[g], vget_high_u16(z));
                    }
                    #pragma clang loop unroll(full)
                    for (size_t g = 0; g < 1; ++g) {
                        ca[g] = na[g];
                        cb[g] = nb[g];
                    }
                }
                #pragma clang loop unroll(full)
                for (size_t g = 0; g < 1; ++g) {
                    uint16x8_t z = vmull_u8(ca[g], cb[g]);
                    lo[g] = vaddw_u16(lo[g], vget_low_u16(z));
                    hi[g] = vaddw_u16(hi[g], vget_high_u16(z));
                }
            }
            #pragma clang loop unroll(full)
            for (size_t g = 0; g < 1; ++g) {
                vst1q_u32(&out[i0 * (d[1]) + (i1 + g * 8)], lo[g]);
                vst1q_u32(&out[i0 * (d[1]) + (i1 + g * 8) + 4], hi[g]);
            }
        }
        for (; i1 < d[1]; ++i1) {
            uint32_t acc = 0;
            for (size_t i2 = 0; i2 < d[2]; ++i2) {
                acc += (uint32_t)a[i0 * s[0] + i2] * (uint32_t)b[i2 * s[1] + i1];
            }
            out[i0 * (d[1]) + i1] = acc;
        }
    }
}
