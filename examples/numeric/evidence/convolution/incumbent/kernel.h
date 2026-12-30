#include <stddef.h>
#include <stdint.h>

static inline void compute(const size_t *restrict d, const size_t *restrict s,
        const uint8_t *restrict a, const uint8_t *restrict b,
        uint32_t *restrict out) {
    (void)s;
    for (size_t i0 = 0; i0 < d[0]; ++i0) {
        for (size_t i1 = 0; i1 < d[1]; ++i1) {
            uint32_t acc = 0;
            for (size_t i2 = 0; i2 < d[2]; ++i2) {
                for (size_t i3 = 0; i3 < d[3]; ++i3) {
                    acc += (uint32_t)a[i0 * s[0] + i2 * s[0] + i1 + i3] * (uint32_t)b[(d[2] - 1 - i2) * s[1] + (d[3] - 1 - i3)];
                }
            }
            out[i0 * (d[1]) + i1] = acc;
        }
    }
}
