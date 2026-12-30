#include <stddef.h>
#include <stdint.h>
#include <arm_neon.h>

static inline void scan(const uint8_t *p, size_t n, uint64_t *out) {
    const size_t end = n;
    {
        size_t i = 0;
        uint64_t r0 = 255;
        for (; end - i >= 16; i += 16) {
            uint8x16_t v0 = vld1q_u8(p + i);
            if (vminvq_u8(v0) < r0) r0 = vminvq_u8(v0);
        }
        for (; i < end; ++i) {
            uint8_t v0 = p[i];
            if (v0 < r0) r0 = v0;
        }
        out[0] = r0;
    }
    {
        size_t i = 0;
        uint64_t r0 = 0;
        for (; end - i >= 16; i += 16) {
            uint8x16_t v0 = vld1q_u8(p + i);
            if (vmaxvq_u8(v0) > r0) r0 = vmaxvq_u8(v0);
        }
        for (; i < end; ++i) {
            uint8_t v0 = p[i];
            if (v0 > r0) r0 = v0;
        }
        out[1] = r0;
    }
    {
        size_t i = 0;
        uint64_t r0 = 0;
        for (; end - i >= 16; i += 16) {
            uint8x16_t v0 = vld1q_u8(p + i);
            r0 += vaddlvq_u8(v0);
        }
        for (; i < end; ++i) {
            uint8_t v0 = p[i];
            r0 += v0;
        }
        out[2] = r0;
    }
    {
        size_t i = 0;
        uint64_t r0 = 0;
        for (; end - i >= 16; i += 16) {
            uint8x16_t v0 = vdupq_n_u8(219);
            uint8x16_t v1 = vld1q_u8(p + i);
            uint8x16_t v2 = vdupq_n_u8(16);
            uint8x16_t v3 = vsubq_u8(v1, v2);
            uint8x16_t v4 = vshrq_n_u8(vcltq_u8(v0, v3), 7);
            r0 += vaddlvq_u8(v4);
        }
        for (; i < end; ++i) {
            uint8_t v0 = 219;
            uint8_t v1 = p[i];
            uint8_t v2 = 16;
            uint8_t v3 = v1 - v2;
            uint8_t v4 = v0 < v3;
            r0 += v4;
        }
        out[3] = r0;
    }
}
