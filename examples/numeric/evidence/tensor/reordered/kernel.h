#include <stddef.h>
#include <stdint.h>
#include <arm_neon.h>

static inline void compute(const size_t *restrict d, const size_t *restrict s,
        const uint8_t *restrict a, const uint8_t *restrict b,
        uint32_t *restrict out) {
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
        for (size_t i4 = 0; i4 < d[4]; ++i4) {
            for (size_t i3 = 0; i3 < d[3]; ++i3) {
                for (size_t kb = 0; kb < d[5]; kb += 32) {
                    size_t ke = d[5] - kb < 32 ? d[5] : kb + 32;
                    uint8_t panel[32][64];
                    for (size_t i5 = kb; i5 < ke; ++i5) {
                        for (size_t i2 = xb; i2 < xe; ++i2) {
                            panel[i5 - kb][i2 - xb] = b[i3 * s[4] + i4 * s[5] + i5 * s[6] + i2];
                        }
                    }
                    for (size_t i1 = 0; i1 < d[1]; ++i1) {
                        for (size_t i0 = 0; i0 < d[0]; ++i0) {
                            size_t i2 = xb;
                            for (; xe - i2 >= 16; i2 += 16) {
                                uint32x4_t lo[2], hi[2];
                                #pragma clang loop unroll(full)
                                for (size_t g = 0; g < 2; ++g) {
                                    lo[g] = vld1q_u32(&out[i0 * (d[1] * d[2]) + i1 * (d[2]) + (i2 + g * 8)]);
                                    hi[g] = vld1q_u32(&out[i0 * (d[1] * d[2]) + i1 * (d[2]) + (i2 + g * 8) + 4]);
                                }
                                if (kb < ke) {
                                    size_t i5 = kb;
                                    uint8x8_t ca[2], cb[2];
                                    #pragma clang loop unroll(full)
                                    for (size_t g = 0; g < 2; ++g) {
                                        ca[g] = vdup_n_u8(a[i0 * s[0] + i1 * s[1] + i3 * s[2] + i4 * s[3] + i5]);
                                        cb[g] = vld1_u8(&panel[i5 - kb][(i2 + g * 8) - xb]);
                                    }
                                    for (; i5 + 1 < ke; ++i5) {
                                        uint8x8_t na[2], nb[2];
                                        #pragma clang loop unroll(full)
                                        for (size_t g = 0; g < 2; ++g) {
                                            na[g] = vdup_n_u8(a[i0 * s[0] + i1 * s[1] + i3 * s[2] + i4 * s[3] + (i5 + 1)]);
                                            nb[g] = vld1_u8(&panel[(i5 + 1) - kb][(i2 + g * 8) - xb]);
                                        }
                                        #pragma clang loop unroll(full)
                                        for (size_t g = 0; g < 2; ++g) {
                                            uint16x8_t z = vmull_u8(ca[g], cb[g]);
                                            lo[g] = vaddw_u16(lo[g], vget_low_u16(z));
                                            hi[g] = vaddw_u16(hi[g], vget_high_u16(z));
                                        }
                                        #pragma clang loop unroll(full)
                                        for (size_t g = 0; g < 2; ++g) {
                                            ca[g] = na[g];
                                            cb[g] = nb[g];
                                        }
                                    }
                                    #pragma clang loop unroll(full)
                                    for (size_t g = 0; g < 2; ++g) {
                                        uint16x8_t z = vmull_u8(ca[g], cb[g]);
                                        lo[g] = vaddw_u16(lo[g], vget_low_u16(z));
                                        hi[g] = vaddw_u16(hi[g], vget_high_u16(z));
                                    }
                                }
                                #pragma clang loop unroll(full)
                                for (size_t g = 0; g < 2; ++g) {
                                    vst1q_u32(&out[i0 * (d[1] * d[2]) + i1 * (d[2]) + (i2 + g * 8)], lo[g]);
                                    vst1q_u32(&out[i0 * (d[1] * d[2]) + i1 * (d[2]) + (i2 + g * 8) + 4], hi[g]);
                                }
                            }
                            for (; i2 < xe; ++i2) {
                                uint32_t acc = out[i0 * (d[1] * d[2]) + i1 * (d[2]) + i2];
                                for (size_t i5 = kb; i5 < ke; ++i5) {
                                    acc += (uint32_t)a[i0 * s[0] + i1 * s[1] + i3 * s[2] + i4 * s[3] + i5] * (uint32_t)panel[i5 - kb][i2 - xb];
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
