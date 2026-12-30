#include <stddef.h>
#include <stdint.h>
#include <arm_neon.h>

static inline void scan(const uint8_t *p, size_t n, uint64_t *out) {
    const size_t end = n;
    {
        size_t i = 0;
        uint64_t r0 = 0;
        for (; end - i >= 16; i += 16) {
            uint8x16_t v0 = vld1q_u8(p + i);
            uint8x16_t v1 = vdupq_n_u8(10);
            uint8x16_t v2 = vshrq_n_u8(vceqq_u8(v0, v1), 7);
            r0 += vaddlvq_u8(v2);
        }
        for (; i < end; ++i) {
            uint8_t v0 = p[i];
            uint8_t v1 = 10;
            uint8_t v2 = v0 == v1;
            r0 += v2;
        }
        out[0] = r0;
    }
    {
        size_t i = 0;
        uint64_t r0 = 0;
        uint8x16_t d8 = vdupq_n_u8(1);
        for (; end - i >= 16; i += 16) {
            uint8x16_t v0 = vld1q_u8(p + i);
            uint8x16_t v1 = vdupq_n_u8(32);
            uint8x16_t v2 = vshrq_n_u8(vceqq_u8(v0, v1), 7);
            uint8x16_t v3 = vdupq_n_u8(9);
            uint8x16_t v4 = vsubq_u8(v0, v3);
            uint8x16_t v5 = vdupq_n_u8(4);
            uint8x16_t v6 = vshrq_n_u8(vcleq_u8(v4, v5), 7);
            uint8x16_t v7 = vorrq_u8(v2, v6);
            uint8x16_t v8 = vextq_u8(d8, v7, 15);
            d8 = v7;
            uint8x16_t v9 = vdupq_n_u8(0);
            uint8x16_t v10 = vshrq_n_u8(vceqq_u8(v7, v9), 7);
            uint8x16_t v11 = vandq_u8(v8, v10);
            r0 += vaddlvq_u8(v11);
        }
        uint8_t h8 = vgetq_lane_u8(d8, 15);
        for (; i < end; ++i) {
            uint8_t v0 = p[i];
            uint8_t v1 = 32;
            uint8_t v2 = v0 == v1;
            uint8_t v3 = 9;
            uint8_t v4 = v0 - v3;
            uint8_t v5 = 4;
            uint8_t v6 = v4 <= v5;
            uint8_t v7 = v2 | v6;
            uint8_t v8 = h8;
            h8 = v7;
            uint8_t v9 = 0;
            uint8_t v10 = v7 == v9;
            uint8_t v11 = v8 & v10;
            r0 += v11;
        }
        out[1] = r0;
    }
}
