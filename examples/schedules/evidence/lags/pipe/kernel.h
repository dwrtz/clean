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
        if (end >= 16) {
            uint8x16_t curv0 = vld1q_u8(p + i + 61);
            uint8x16_t curv8 = vld1q_u8(p + i + 58);
            uint8x16_t curv40 = vld1q_u8(p + i);
            uint8x16_t curv72 = vld1q_u8(p + i + 13);
            while (end - i >= 32) {
                uint8x16_t nextv0 = vld1q_u8(p + i + 77);
                uint8x16_t nextv8 = vld1q_u8(p + i + 74);
                uint8x16_t nextv40 = vld1q_u8(p + i + 16);
                uint8x16_t nextv72 = vld1q_u8(p + i + 29);
                uint8x16_t v0 = curv0;
                uint8x16_t v8 = curv8;
                uint8x16_t v16 = vmaxq_u8(v0, v8);
                uint8x16_t v24 = vminq_u8(v0, v8);
                uint8x16_t v32 = vsubq_u8(v16, v24);
                uint8x16_t v40 = curv40;
                uint8x16_t v48 = vmaxq_u8(v0, v40);
                uint8x16_t v56 = vminq_u8(v0, v40);
                uint8x16_t v64 = vsubq_u8(v48, v56);
                uint8x16_t v72 = curv72;
                uint8x16_t v80 = vmaxq_u8(v0, v72);
                uint8x16_t v88 = vminq_u8(v0, v72);
                uint8x16_t v96 = vsubq_u8(v80, v88);
                r0 += vaddlvq_u8(v32);
                if (vmaxvq_u8(v32) > r1) r1 = vmaxvq_u8(v32);
                r2 += vaddlvq_u8(v64);
                if (vmaxvq_u8(v64) > r3) r3 = vmaxvq_u8(v64);
                r4 += vaddlvq_u8(v96);
                if (vmaxvq_u8(v96) > r5) r5 = vmaxvq_u8(v96);
                curv0 = nextv0;
                curv8 = nextv8;
                curv40 = nextv40;
                curv72 = nextv72;
                i += 16;
            }
            uint8x16_t v0 = curv0;
            uint8x16_t v8 = curv8;
            uint8x16_t v16 = vmaxq_u8(v0, v8);
            uint8x16_t v24 = vminq_u8(v0, v8);
            uint8x16_t v32 = vsubq_u8(v16, v24);
            uint8x16_t v40 = curv40;
            uint8x16_t v48 = vmaxq_u8(v0, v40);
            uint8x16_t v56 = vminq_u8(v0, v40);
            uint8x16_t v64 = vsubq_u8(v48, v56);
            uint8x16_t v72 = curv72;
            uint8x16_t v80 = vmaxq_u8(v0, v72);
            uint8x16_t v88 = vminq_u8(v0, v72);
            uint8x16_t v96 = vsubq_u8(v80, v88);
            r0 += vaddlvq_u8(v32);
            if (vmaxvq_u8(v32) > r1) r1 = vmaxvq_u8(v32);
            r2 += vaddlvq_u8(v64);
            if (vmaxvq_u8(v64) > r3) r3 = vmaxvq_u8(v64);
            r4 += vaddlvq_u8(v96);
            if (vmaxvq_u8(v96) > r5) r5 = vmaxvq_u8(v96);
            i += 16;
        }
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
