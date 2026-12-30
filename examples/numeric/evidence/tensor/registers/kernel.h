#include <stddef.h>
#include <stdint.h>

static inline void compute(const size_t *restrict d, const size_t *restrict s,
        const uint8_t *restrict a, const uint8_t *restrict b,
        uint32_t *restrict out) {
    (void)s;
    for (size_t i0 = 0; i0 < d[0]; ++i0) {
        for (size_t i1 = 0; i1 < d[1]; ++i1) {
            size_t i2 = 0;
            for (; d[2] - i2 >= 4; i2 += 4) {
                uint32_t acc[4];
                #pragma clang loop unroll(full)
                for (size_t g = 0; g < 4; ++g) {
                    acc[g] = 0;
                }
                for (size_t i3 = 0; i3 < d[3]; ++i3) {
                    for (size_t i4 = 0; i4 < d[4]; ++i4) {
                        for (size_t i5 = 0; i5 < d[5]; ++i5) {
                            uint8_t ca[4], cb[4];
                            #pragma clang loop unroll(full)
                            for (size_t g = 0; g < 4; ++g) {
                                ca[g] = a[i0 * s[0] + i1 * s[1] + i3 * s[2] + i4 * s[3] + i5];
                                cb[g] = b[i3 * s[4] + i4 * s[5] + i5 * s[6] + (i2 + g)];
                            }
                            #pragma clang loop unroll(full)
                            for (size_t g = 0; g < 4; ++g) {
                                acc[g] += (uint32_t)ca[g] * (uint32_t)cb[g];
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
