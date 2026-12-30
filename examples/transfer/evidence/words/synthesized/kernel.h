#include <stddef.h>
#include <stdint.h>
#include <arm_neon.h>

static inline void scan(const uint8_t *p, size_t n, uint64_t *out) {
    const size_t end = n;
    {
        size_t i = 0;
        uint64_t r0 = 0;
        uint64_t r1 = 0;
        uint8x16_t d10 = vdupq_n_u8(1);
        for (; end - i >= 16; i += 16) {
            uint8x16_t v0 = vld1q_u8(p + i);
            uint8x16_t v1 = vdupq_n_u8(10);
            uint8x16_t v2 = vshrq_n_u8(vceqq_u8(v0, v1), 7);
            uint8x16_t v3 = vdupq_n_u8(32);
            uint8x16_t v4 = vshrq_n_u8(vceqq_u8(v0, v3), 7);
            uint8x16_t v5 = vdupq_n_u8(9);
            uint8x16_t v6 = vsubq_u8(v0, v5);
            uint8x16_t v7 = vdupq_n_u8(4);
            uint8x16_t v8 = vshrq_n_u8(vcleq_u8(v6, v7), 7);
            uint8x16_t v9 = vorrq_u8(v4, v8);
            uint8x16_t v10 = vextq_u8(d10, v9, 15);
            d10 = v9;
            uint8x16_t v11 = vdupq_n_u8(0);
            uint8x16_t v12 = vshrq_n_u8(vceqq_u8(v9, v11), 7);
            uint8x16_t v13 = vandq_u8(v10, v12);
            r0 += vaddlvq_u8(v2);
            r1 += vaddlvq_u8(v13);
        }
        uint8_t h10 = vgetq_lane_u8(d10, 15);
        for (; i < end; ++i) {
            uint8_t v0 = p[i];
            uint8_t v1 = 10;
            uint8_t v2 = v0 == v1;
            uint8_t v3 = 32;
            uint8_t v4 = v0 == v3;
            uint8_t v5 = 9;
            uint8_t v6 = v0 - v5;
            uint8_t v7 = 4;
            uint8_t v8 = v6 <= v7;
            uint8_t v9 = v4 | v8;
            uint8_t v10 = h10;
            h10 = v9;
            uint8_t v11 = 0;
            uint8_t v12 = v9 == v11;
            uint8_t v13 = v10 & v12;
            r0 += v2;
            r1 += v13;
        }
        out[0] = r0;
        out[1] = r1;
    }
}
