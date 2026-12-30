#include <stddef.h>
#include <stdint.h>

static inline void compute(const size_t *restrict d, const size_t *restrict s,
        const uint8_t *restrict a, const uint8_t *restrict b,
        uint32_t *restrict out) {
    (void)s;
    for (size_t i0 = 0; i0 < d[0]; ++i0) {
        size_t i1 = 0;
        for (; d[1] - i1 >= 4; i1 += 4) {
            uint32_t acc[4];
            #pragma clang loop unroll(full)
            for (size_t g = 0; g < 4; ++g) {
                acc[g] = 0;
            }
            if (0 < d[2]) {
                size_t i2 = 0;
                uint8_t ca[4], cb[4];
                #pragma clang loop unroll(full)
                for (size_t g = 0; g < 4; ++g) {
                    ca[g] = a[i0 * s[0] + i2];
                    cb[g] = b[(i1 + g) * s[1] + i2];
                }
                for (; i2 + 1 < d[2]; ++i2) {
                    uint8_t na[4], nb[4];
                    #pragma clang loop unroll(full)
                    for (size_t g = 0; g < 4; ++g) {
                        na[g] = a[i0 * s[0] + (i2 + 1)];
                        nb[g] = b[(i1 + g) * s[1] + (i2 + 1)];
                    }
                    #pragma clang loop unroll(full)
                    for (size_t g = 0; g < 4; ++g) {
                        int32_t diff = (int32_t)ca[g] - (int32_t)cb[g];
                        acc[g] += (uint32_t)(diff * diff);
                    }
                    #pragma clang loop unroll(full)
                    for (size_t g = 0; g < 4; ++g) {
                        ca[g] = na[g];
                        cb[g] = nb[g];
                    }
                }
                #pragma clang loop unroll(full)
                for (size_t g = 0; g < 4; ++g) {
                    int32_t diff = (int32_t)ca[g] - (int32_t)cb[g];
                    acc[g] += (uint32_t)(diff * diff);
                }
            }
            #pragma clang loop unroll(full)
            for (size_t g = 0; g < 4; ++g) {
                out[i0 * (d[1]) + (i1 + g)] = acc[g];
            }
        }
        for (; i1 < d[1]; ++i1) {
            uint32_t acc = 0;
            for (size_t i2 = 0; i2 < d[2]; ++i2) {
                int32_t diff = (int32_t)a[i0 * s[0] + i2] - (int32_t)b[i1 * s[1] + i2];
                acc += (uint32_t)(diff * diff);
            }
            out[i0 * (d[1]) + i1] = acc;
        }
    }
}
