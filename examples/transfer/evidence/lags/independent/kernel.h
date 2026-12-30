#include <stddef.h>
#include <stdint.h>
#include <arm_neon.h>

static inline void scan(const uint8_t *p, size_t n, uint64_t *out) {
    const size_t end = n > 61 ? n - 61 : 0;
    {
        size_t i = 0;
        uint64_t r0 = 0;
        for (; end - i >= 16; i += 16) {
            uint8x16_t v0 = vld1q_u8(p + i + 61);
            uint8x16_t v1 = vld1q_u8(p + i + 58);
            uint8x16_t v2 = vmaxq_u8(v0, v1);
            uint8x16_t v3 = vminq_u8(v0, v1);
            uint8x16_t v4 = vsubq_u8(v2, v3);
            r0 += vaddlvq_u8(v4);
        }
        for (; i < end; ++i) {
            uint8_t v0 = p[i + 61];
            uint8_t v1 = p[i + 58];
            uint8_t v2 = v0 > v1 ? v0 : v1;
            uint8_t v3 = v0 < v1 ? v0 : v1;
            uint8_t v4 = v2 - v3;
            r0 += v4;
        }
        out[0] = r0;
    }
    {
        size_t i = 0;
        uint64_t r0 = 0;
        for (; end - i >= 16; i += 16) {
            uint8x16_t v0 = vld1q_u8(p + i + 61);
            uint8x16_t v1 = vld1q_u8(p + i + 58);
            uint8x16_t v2 = vmaxq_u8(v0, v1);
            uint8x16_t v3 = vminq_u8(v0, v1);
            uint8x16_t v4 = vsubq_u8(v2, v3);
            if (vmaxvq_u8(v4) > r0) r0 = vmaxvq_u8(v4);
        }
        for (; i < end; ++i) {
            uint8_t v0 = p[i + 61];
            uint8_t v1 = p[i + 58];
            uint8_t v2 = v0 > v1 ? v0 : v1;
            uint8_t v3 = v0 < v1 ? v0 : v1;
            uint8_t v4 = v2 - v3;
            if (v4 > r0) r0 = v4;
        }
        out[1] = r0;
    }
    {
        size_t i = 0;
        uint64_t r0 = 0;
        for (; end - i >= 16; i += 16) {
            uint8x16_t v0 = vld1q_u8(p + i + 61);
            uint8x16_t v1 = vld1q_u8(p + i);
            uint8x16_t v2 = vmaxq_u8(v0, v1);
            uint8x16_t v3 = vminq_u8(v0, v1);
            uint8x16_t v4 = vsubq_u8(v2, v3);
            r0 += vaddlvq_u8(v4);
        }
        for (; i < end; ++i) {
            uint8_t v0 = p[i + 61];
            uint8_t v1 = p[i];
            uint8_t v2 = v0 > v1 ? v0 : v1;
            uint8_t v3 = v0 < v1 ? v0 : v1;
            uint8_t v4 = v2 - v3;
            r0 += v4;
        }
        out[2] = r0;
    }
    {
        size_t i = 0;
        uint64_t r0 = 0;
        for (; end - i >= 16; i += 16) {
            uint8x16_t v0 = vld1q_u8(p + i + 61);
            uint8x16_t v1 = vld1q_u8(p + i);
            uint8x16_t v2 = vmaxq_u8(v0, v1);
            uint8x16_t v3 = vminq_u8(v0, v1);
            uint8x16_t v4 = vsubq_u8(v2, v3);
            if (vmaxvq_u8(v4) > r0) r0 = vmaxvq_u8(v4);
        }
        for (; i < end; ++i) {
            uint8_t v0 = p[i + 61];
            uint8_t v1 = p[i];
            uint8_t v2 = v0 > v1 ? v0 : v1;
            uint8_t v3 = v0 < v1 ? v0 : v1;
            uint8_t v4 = v2 - v3;
            if (v4 > r0) r0 = v4;
        }
        out[3] = r0;
    }
    {
        size_t i = 0;
        uint64_t r0 = 0;
        for (; end - i >= 16; i += 16) {
            uint8x16_t v0 = vld1q_u8(p + i + 61);
            uint8x16_t v1 = vld1q_u8(p + i + 13);
            uint8x16_t v2 = vmaxq_u8(v0, v1);
            uint8x16_t v3 = vminq_u8(v0, v1);
            uint8x16_t v4 = vsubq_u8(v2, v3);
            r0 += vaddlvq_u8(v4);
        }
        for (; i < end; ++i) {
            uint8_t v0 = p[i + 61];
            uint8_t v1 = p[i + 13];
            uint8_t v2 = v0 > v1 ? v0 : v1;
            uint8_t v3 = v0 < v1 ? v0 : v1;
            uint8_t v4 = v2 - v3;
            r0 += v4;
        }
        out[4] = r0;
    }
    {
        size_t i = 0;
        uint64_t r0 = 0;
        for (; end - i >= 16; i += 16) {
            uint8x16_t v0 = vld1q_u8(p + i + 61);
            uint8x16_t v1 = vld1q_u8(p + i + 13);
            uint8x16_t v2 = vmaxq_u8(v0, v1);
            uint8x16_t v3 = vminq_u8(v0, v1);
            uint8x16_t v4 = vsubq_u8(v2, v3);
            if (vmaxvq_u8(v4) > r0) r0 = vmaxvq_u8(v4);
        }
        for (; i < end; ++i) {
            uint8_t v0 = p[i + 61];
            uint8_t v1 = p[i + 13];
            uint8_t v2 = v0 > v1 ? v0 : v1;
            uint8_t v3 = v0 < v1 ? v0 : v1;
            uint8_t v4 = v2 - v3;
            if (v4 > r0) r0 = v4;
        }
        out[5] = r0;
    }
}
