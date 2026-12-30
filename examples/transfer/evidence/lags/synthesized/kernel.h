#include <stddef.h>
#include <stdint.h>
#include <arm_neon.h>

static inline void scan(const uint8_t *p, size_t n, uint64_t *out) {
    const size_t end = n > 61 ? n - 61 : 0;
    {
        size_t i = 0;
        uint64_t r0 = 0;
        uint64_t r1 = 0;
        uint64_t r2 = 0;
        uint64_t r3 = 0;
        uint64_t r4 = 0;
        uint64_t r5 = 0;
        for (; end - i >= 16; i += 16) {
            uint8x16_t v0 = vld1q_u8(p + i + 61);
            uint8x16_t v1 = vld1q_u8(p + i + 58);
            uint8x16_t v2 = vmaxq_u8(v0, v1);
            uint8x16_t v3 = vminq_u8(v0, v1);
            uint8x16_t v4 = vsubq_u8(v2, v3);
            uint8x16_t v5 = vld1q_u8(p + i);
            uint8x16_t v6 = vmaxq_u8(v0, v5);
            uint8x16_t v7 = vminq_u8(v0, v5);
            uint8x16_t v8 = vsubq_u8(v6, v7);
            uint8x16_t v9 = vld1q_u8(p + i + 13);
            uint8x16_t v10 = vmaxq_u8(v0, v9);
            uint8x16_t v11 = vminq_u8(v0, v9);
            uint8x16_t v12 = vsubq_u8(v10, v11);
            r0 += vaddlvq_u8(v4);
            if (vmaxvq_u8(v4) > r1) r1 = vmaxvq_u8(v4);
            r2 += vaddlvq_u8(v8);
            if (vmaxvq_u8(v8) > r3) r3 = vmaxvq_u8(v8);
            r4 += vaddlvq_u8(v12);
            if (vmaxvq_u8(v12) > r5) r5 = vmaxvq_u8(v12);
        }
        for (; i < end; ++i) {
            uint8_t v0 = p[i + 61];
            uint8_t v1 = p[i + 58];
            uint8_t v2 = v0 > v1 ? v0 : v1;
            uint8_t v3 = v0 < v1 ? v0 : v1;
            uint8_t v4 = v2 - v3;
            uint8_t v5 = p[i];
            uint8_t v6 = v0 > v5 ? v0 : v5;
            uint8_t v7 = v0 < v5 ? v0 : v5;
            uint8_t v8 = v6 - v7;
            uint8_t v9 = p[i + 13];
            uint8_t v10 = v0 > v9 ? v0 : v9;
            uint8_t v11 = v0 < v9 ? v0 : v9;
            uint8_t v12 = v10 - v11;
            r0 += v4;
            if (v4 > r1) r1 = v4;
            r2 += v8;
            if (v8 > r3) r3 = v8;
            r4 += v12;
            if (v12 > r5) r5 = v12;
        }
        out[0] = r0;
        out[1] = r1;
        out[2] = r2;
        out[3] = r3;
        out[4] = r4;
        out[5] = r5;
    }
}
