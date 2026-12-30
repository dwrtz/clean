#include <stddef.h>
#include <stdint.h>
#include <arm_neon.h>

static inline void compute(const size_t *restrict d, const size_t *restrict s,
        const uint8_t *restrict a, const uint8_t *restrict b,
        uint32_t *restrict out) {
    (void)s;
    if (!d[0] || !d[1]) return;
    for (size_t i0 = 0; i0 < d[0]; ++i0) {
        for (size_t i1 = 0; i1 < d[1]; ++i1) {
            out[i0 * (d[1]) + i1] = 0;
        }
    }
    for (size_t xb = 0; xb < d[1]; xb += 64) {
        size_t xe = d[1] - xb < 64 ? d[1] : xb + 64;
        for (size_t kb = 0; kb < d[2]; kb += 32) {
            size_t ke = d[2] - kb < 32 ? d[2] : kb + 32;
            uint8_t panel[32][64];
            for (size_t i2 = kb; i2 < ke; ++i2) {
                for (size_t i1 = xb; i1 < xe; ++i1) {
                    panel[i2 - kb][i1 - xb] = b[i1 * s[1] + i2];
                }
            }
            for (size_t i0 = 0; i0 < d[0]; ++i0) {
                size_t i1 = xb;
                for (; xe - i1 >= 16; i1 += 16) {
                    uint32x4_t lo[2], hi[2];
                    #pragma clang loop unroll(full)
                    for (size_t g = 0; g < 2; ++g) {
                        lo[g] = vld1q_u32(&out[i0 * (d[1]) + (i1 + g * 8)]);
                        hi[g] = vld1q_u32(&out[i0 * (d[1]) + (i1 + g * 8) + 4]);
                    }
                    if (kb < ke) {
                        size_t i2 = kb;
                        uint8x8_t ca[2], cb[2];
                        #pragma clang loop unroll(full)
                        for (size_t g = 0; g < 2; ++g) {
                            ca[g] = vdup_n_u8(a[i0 * s[0] + i2]);
                            cb[g] = vld1_u8(&panel[i2 - kb][(i1 + g * 8) - xb]);
                        }
                        for (; i2 + 1 < ke; ++i2) {
                            uint8x8_t na[2], nb[2];
                            #pragma clang loop unroll(full)
                            for (size_t g = 0; g < 2; ++g) {
                                na[g] = vdup_n_u8(a[i0 * s[0] + (i2 + 1)]);
                                nb[g] = vld1_u8(&panel[(i2 + 1) - kb][(i1 + g * 8) - xb]);
                            }
                            #pragma clang loop unroll(full)
                            for (size_t g = 0; g < 2; ++g) {
                                uint8x8_t diff = vabd_u8(ca[g], cb[g]);
                                uint16x8_t z = vmull_u8(diff, diff);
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
                            uint8x8_t diff = vabd_u8(ca[g], cb[g]);
                            uint16x8_t z = vmull_u8(diff, diff);
                            lo[g] = vaddw_u16(lo[g], vget_low_u16(z));
                            hi[g] = vaddw_u16(hi[g], vget_high_u16(z));
                        }
                    }
                    #pragma clang loop unroll(full)
                    for (size_t g = 0; g < 2; ++g) {
                        vst1q_u32(&out[i0 * (d[1]) + (i1 + g * 8)], lo[g]);
                        vst1q_u32(&out[i0 * (d[1]) + (i1 + g * 8) + 4], hi[g]);
                    }
                }
                for (; i1 < xe; ++i1) {
                    uint32_t acc = out[i0 * (d[1]) + i1];
                    for (size_t i2 = kb; i2 < ke; ++i2) {
                        int32_t diff = (int32_t)a[i0 * s[0] + i2] - (int32_t)panel[i2 - kb][i1 - xb];
                        acc += (uint32_t)(diff * diff);
                    }
                    out[i0 * (d[1]) + i1] = acc;
                }
            }
        }
    }
}
