#include <stddef.h>
#include <stdint.h>
#include <arm_neon.h>

static inline void compute(const size_t *restrict d, const size_t *restrict s,
        const uint8_t *restrict a, const uint8_t *restrict b,
        uint32_t *restrict out) {
    (void)s;
    for (size_t i0 = 0; i0 < d[0]; ++i0) {
        for (size_t i1 = 0; i1 < d[1]; ++i1) {
            size_t i2 = 0;
            for (; d[2] - i2 >= 8; i2 += 8) {
                uint32x4_t lo[1], hi[1];
                #pragma clang loop unroll(full)
                for (size_t g = 0; g < 1; ++g) {
                    lo[g] = vdupq_n_u32(0);
                    hi[g] = vdupq_n_u32(0);
                }
                for (size_t i3 = 0; i3 < d[3]; ++i3) {
                    for (size_t i4 = 0; i4 < d[4]; ++i4) {
                        if (0 < d[5]) {
                            size_t i5 = 0;
                            uint8x8_t ca[1], cb[1];
                            #pragma clang loop unroll(full)
                            for (size_t g = 0; g < 1; ++g) {
                                ca[g] = vdup_n_u8(a[i0 * s[0] + i1 * s[1] + i3 * s[2] + i4 * s[3] + i5]);
                                cb[g] = vld1_u8(&b[i3 * s[4] + i4 * s[5] + i5 * s[6] + (i2 + g * 8)]);
                            }
                            for (; i5 + 1 < d[5]; ++i5) {
                                uint8x8_t na[1], nb[1];
                                #pragma clang loop unroll(full)
                                for (size_t g = 0; g < 1; ++g) {
                                    na[g] = vdup_n_u8(a[i0 * s[0] + i1 * s[1] + i3 * s[2] + i4 * s[3] + (i5 + 1)]);
                                    nb[g] = vld1_u8(&b[i3 * s[4] + i4 * s[5] + (i5 + 1) * s[6] + (i2 + g * 8)]);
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
                    }
                }
                #pragma clang loop unroll(full)
                for (size_t g = 0; g < 1; ++g) {
                    vst1q_u32(&out[i0 * (d[1] * d[2]) + i1 * (d[2]) + (i2 + g * 8)], lo[g]);
                    vst1q_u32(&out[i0 * (d[1] * d[2]) + i1 * (d[2]) + (i2 + g * 8) + 4], hi[g]);
                }
            }
            for (; i2 < d[2]; ++i2) {
                uint32_t acc = 0;
                for (size_t i3 = 0; i3 < d[3]; ++i3) {
                    for (size_t i4 = 0; i4 < d[4]; ++i4) {
                        for (size_t i5 = 0; i5 < d[5]; ++i5) {
                            acc += (uint32_t)a[i0 * s[0] + i1 * s[1] + i3 * s[2] + i4 * s[3] + i5] * (uint32_t)b[i3 * s[4] + i4 * s[5] + i5 * s[6] + i2];
                        }
                    }
                }
                out[i0 * (d[1] * d[2]) + i1 * (d[2]) + i2] = acc;
            }
        }
    }
}
