#include <stddef.h>
#include <stdint.h>
#include <arm_neon.h>
static inline void compute(const size_t *d, const size_t *s, const uint8_t *a, const uint8_t *b, uint32_t *out) {
    (void)s;
    for (size_t i0 = 0; i0 < d[0]; ++i0) {
        for (size_t base = 0; base < d[1]; base += 128) {
            size_t limit = d[1] - base < 128 ? d[1] : base + 128;
            for (size_t inner = base; inner < limit; inner += 8) {
                size_t end = limit - inner < 8 ? limit : inner + 8;
                for (size_t i1 = inner; i1 < end; ++i1) {
                    uint32_t acc = 0;
                    size_t i2 = 0;
                    for (; d[2] - i2 >= 16; i2 += 16) {
                        uint8x16_t u = vld1q_u8(&a[i0 * s[0] + i2]);
                        uint8x16_t v = vld1q_u8(&b[i1 * s[1] + i2]);
                        uint8x16_t diff = vabdq_u8(u, v);
                        acc += vaddlvq_u16(vmull_u8(vget_low_u8(diff), vget_low_u8(diff)));
                        acc += vaddlvq_u16(vmull_u8(vget_high_u8(diff), vget_high_u8(diff)));
                    }
                    for (; i2 < d[2]; ++i2) {
                        int32_t diff = (int32_t)a[i0 * s[0] + i2] - (int32_t)b[i1 * s[1] + i2];
                        acc += (uint32_t)(diff * diff);
                    }
                    out[i0 * d[1] + i1] = acc;
                }
            }
        }
    }
}
