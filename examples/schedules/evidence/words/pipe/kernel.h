#include <stddef.h>
#include <stdint.h>
#include <arm_neon.h>

static inline void scan(const uint8_t *p, size_t n, uint64_t *out) {
    const size_t end = n;
    {
        size_t i = 0;
        uint64_t r0 = 0;
        uint64_t r1 = 0;
        uint8x16_t d11 = vdupq_n_u8(1);
        if (end >= 16) {
            uint8x16_t curv0 = vld1q_u8(p + i);
            while (end - i >= 32) {
                uint8x16_t nextv0 = vld1q_u8(p + i + 16);
                uint8x16_t v0 = curv0;
                uint8x16_t v8 = vdupq_n_u8(10);
                uint8x16_t v16 = vshrq_n_u8(vceqq_u8(v0, v8), 7);
                uint8x16_t v24 = vdupq_n_u8(32);
                uint8x16_t v32 = vshrq_n_u8(vceqq_u8(v0, v24), 7);
                uint8x16_t v40 = vdupq_n_u8(9);
                uint8x16_t v48 = vshrq_n_u8(vcgeq_u8(v0, v40), 7);
                uint8x16_t v56 = vdupq_n_u8(13);
                uint8x16_t v64 = vshrq_n_u8(vcleq_u8(v0, v56), 7);
                uint8x16_t v72 = vandq_u8(v48, v64);
                uint8x16_t v80 = vorrq_u8(v32, v72);
                uint8x16_t v88 = vextq_u8(d11, v80, 15);
                d11 = v80;
                uint8x16_t v96 = vdupq_n_u8(0);
                uint8x16_t v104 = vshrq_n_u8(vceqq_u8(v80, v96), 7);
                uint8x16_t v112 = vandq_u8(v88, v104);
                r0 += vaddlvq_u8(v16);
                r1 += vaddlvq_u8(v112);
                curv0 = nextv0;
                i += 16;
            }
            uint8x16_t v0 = curv0;
            uint8x16_t v8 = vdupq_n_u8(10);
            uint8x16_t v16 = vshrq_n_u8(vceqq_u8(v0, v8), 7);
            uint8x16_t v24 = vdupq_n_u8(32);
            uint8x16_t v32 = vshrq_n_u8(vceqq_u8(v0, v24), 7);
            uint8x16_t v40 = vdupq_n_u8(9);
            uint8x16_t v48 = vshrq_n_u8(vcgeq_u8(v0, v40), 7);
            uint8x16_t v56 = vdupq_n_u8(13);
            uint8x16_t v64 = vshrq_n_u8(vcleq_u8(v0, v56), 7);
            uint8x16_t v72 = vandq_u8(v48, v64);
            uint8x16_t v80 = vorrq_u8(v32, v72);
            uint8x16_t v88 = vextq_u8(d11, v80, 15);
            d11 = v80;
            uint8x16_t v96 = vdupq_n_u8(0);
            uint8x16_t v104 = vshrq_n_u8(vceqq_u8(v80, v96), 7);
            uint8x16_t v112 = vandq_u8(v88, v104);
            r0 += vaddlvq_u8(v16);
            r1 += vaddlvq_u8(v112);
            i += 16;
        }
        for (; end - i >= 16; i += 16) {
            uint8x16_t v0 = vld1q_u8(p + i);
            uint8x16_t v1 = vdupq_n_u8(10);
            uint8x16_t v2 = vshrq_n_u8(vceqq_u8(v0, v1), 7);
            uint8x16_t v3 = vdupq_n_u8(32);
            uint8x16_t v4 = vshrq_n_u8(vceqq_u8(v0, v3), 7);
            uint8x16_t v5 = vdupq_n_u8(9);
            uint8x16_t v6 = vshrq_n_u8(vcgeq_u8(v0, v5), 7);
            uint8x16_t v7 = vdupq_n_u8(13);
            uint8x16_t v8 = vshrq_n_u8(vcleq_u8(v0, v7), 7);
            uint8x16_t v9 = vandq_u8(v6, v8);
            uint8x16_t v10 = vorrq_u8(v4, v9);
            uint8x16_t v11 = vextq_u8(d11, v10, 15);
            d11 = v10;
            uint8x16_t v12 = vdupq_n_u8(0);
            uint8x16_t v13 = vshrq_n_u8(vceqq_u8(v10, v12), 7);
            uint8x16_t v14 = vandq_u8(v11, v13);
            r0 += vaddlvq_u8(v2);
            r1 += vaddlvq_u8(v14);
        }
        uint8_t h11 = vgetq_lane_u8(d11, 15);
        for (; i < end; ++i) {
            uint8_t v0 = p[i];
            uint8_t v1 = 10;
            uint8_t v2 = v0 == v1;
            uint8_t v3 = 32;
            uint8_t v4 = v0 == v3;
            uint8_t v5 = 9;
            uint8_t v6 = v0 >= v5;
            uint8_t v7 = 13;
            uint8_t v8 = v0 <= v7;
            uint8_t v9 = v6 & v8;
            uint8_t v10 = v4 | v9;
            uint8_t v11 = h11;
            h11 = v10;
            uint8_t v12 = 0;
            uint8_t v13 = v10 == v12;
            uint8_t v14 = v11 & v13;
            r0 += v2;
            r1 += v14;
        }
        out[0] = r0;
        out[1] = r1;
    }
}
