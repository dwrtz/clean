#include <stddef.h>
#include <stdint.h>
#include <arm_neon.h>

static inline void scan(const uint8_t *p, size_t n, uint64_t *out) {
    const size_t end = n;
    {
        size_t i = 0;
        uint64_t r0 = 255;
        uint64_t r1 = 0;
        uint64_t r2 = 0;
        uint64_t r3 = 0;
        for (; end - i >= 16; i += 16) {
            uint8x16_t v0 = vld1q_u8(p + i);
            uint8x16_t v1 = vdupq_n_u8(219);
            uint8x16_t v2 = vdupq_n_u8(16);
            uint8x16_t v3 = vsubq_u8(v0, v2);
            uint8x16_t v4 = vshrq_n_u8(vcltq_u8(v1, v3), 7);
            if (vminvq_u8(v0) < r0) r0 = vminvq_u8(v0);
            if (vmaxvq_u8(v0) > r1) r1 = vmaxvq_u8(v0);
            r2 += vaddlvq_u8(v0);
            r3 += vaddlvq_u8(v4);
        }
        for (; i < end; ++i) {
            uint8_t v0 = p[i];
            uint8_t v1 = 219;
            uint8_t v2 = 16;
            uint8_t v3 = v0 - v2;
            uint8_t v4 = v1 < v3;
            if (v0 < r0) r0 = v0;
            if (v0 > r1) r1 = v0;
            r2 += v0;
            r3 += v4;
        }
        out[0] = r0;
        out[1] = r1;
        out[2] = r2;
        out[3] = r3;
    }
}
