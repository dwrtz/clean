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
        if (end >= 64) {
            uint8x16_t curv0 = vld1q_u8(p + i);
            uint8x16_t curv2 = vld1q_u8(p + i + 32);
            uint8x16_t curv1 = vld1q_u8(p + i + 16);
            uint8x16_t curv3 = vld1q_u8(p + i + 48);
            while (end - i >= 128) {
                uint8x16_t nextv0 = vld1q_u8(p + i + 64);
                uint8x16_t nextv2 = vld1q_u8(p + i + 96);
                uint8x16_t nextv1 = vld1q_u8(p + i + 80);
                uint8x16_t nextv3 = vld1q_u8(p + i + 112);
                uint8x16_t v0 = curv0;
                uint8x16_t v2 = curv2;
                uint8x16_t v1 = curv1;
                uint8x16_t v3 = curv3;
                uint8x16_t v8 = vdupq_n_u8(16);
                uint8x16_t v10 = vdupq_n_u8(16);
                uint8x16_t v9 = vdupq_n_u8(16);
                uint8x16_t v11 = vdupq_n_u8(16);
                uint8x16_t v16 = vshrq_n_u8(vcltq_u8(v0, v8), 7);
                uint8x16_t v18 = vshrq_n_u8(vcltq_u8(v2, v10), 7);
                uint8x16_t v17 = vshrq_n_u8(vcltq_u8(v1, v9), 7);
                uint8x16_t v19 = vshrq_n_u8(vcltq_u8(v3, v11), 7);
                uint8x16_t v24 = vdupq_n_u8(235);
                uint8x16_t v26 = vdupq_n_u8(235);
                uint8x16_t v25 = vdupq_n_u8(235);
                uint8x16_t v27 = vdupq_n_u8(235);
                uint8x16_t v32 = vshrq_n_u8(vcgtq_u8(v0, v24), 7);
                uint8x16_t v34 = vshrq_n_u8(vcgtq_u8(v2, v26), 7);
                uint8x16_t v33 = vshrq_n_u8(vcgtq_u8(v1, v25), 7);
                uint8x16_t v35 = vshrq_n_u8(vcgtq_u8(v3, v27), 7);
                uint8x16_t v40 = vorrq_u8(v16, v32);
                uint8x16_t v42 = vorrq_u8(v18, v34);
                uint8x16_t v41 = vorrq_u8(v17, v33);
                uint8x16_t v43 = vorrq_u8(v19, v35);
                if (vminvq_u8(v0) < r0) r0 = vminvq_u8(v0);
                if (vmaxvq_u8(v0) > r1) r1 = vmaxvq_u8(v0);
                r2 += vaddlvq_u8(v0);
                r3 += vaddlvq_u8(v40);
                if (vminvq_u8(v2) < r0) r0 = vminvq_u8(v2);
                if (vmaxvq_u8(v2) > r1) r1 = vmaxvq_u8(v2);
                r2 += vaddlvq_u8(v2);
                r3 += vaddlvq_u8(v42);
                if (vminvq_u8(v1) < r0) r0 = vminvq_u8(v1);
                if (vmaxvq_u8(v1) > r1) r1 = vmaxvq_u8(v1);
                r2 += vaddlvq_u8(v1);
                r3 += vaddlvq_u8(v41);
                if (vminvq_u8(v3) < r0) r0 = vminvq_u8(v3);
                if (vmaxvq_u8(v3) > r1) r1 = vmaxvq_u8(v3);
                r2 += vaddlvq_u8(v3);
                r3 += vaddlvq_u8(v43);
                curv0 = nextv0;
                curv2 = nextv2;
                curv1 = nextv1;
                curv3 = nextv3;
                i += 64;
            }
            uint8x16_t v0 = curv0;
            uint8x16_t v2 = curv2;
            uint8x16_t v1 = curv1;
            uint8x16_t v3 = curv3;
            uint8x16_t v8 = vdupq_n_u8(16);
            uint8x16_t v10 = vdupq_n_u8(16);
            uint8x16_t v9 = vdupq_n_u8(16);
            uint8x16_t v11 = vdupq_n_u8(16);
            uint8x16_t v16 = vshrq_n_u8(vcltq_u8(v0, v8), 7);
            uint8x16_t v18 = vshrq_n_u8(vcltq_u8(v2, v10), 7);
            uint8x16_t v17 = vshrq_n_u8(vcltq_u8(v1, v9), 7);
            uint8x16_t v19 = vshrq_n_u8(vcltq_u8(v3, v11), 7);
            uint8x16_t v24 = vdupq_n_u8(235);
            uint8x16_t v26 = vdupq_n_u8(235);
            uint8x16_t v25 = vdupq_n_u8(235);
            uint8x16_t v27 = vdupq_n_u8(235);
            uint8x16_t v32 = vshrq_n_u8(vcgtq_u8(v0, v24), 7);
            uint8x16_t v34 = vshrq_n_u8(vcgtq_u8(v2, v26), 7);
            uint8x16_t v33 = vshrq_n_u8(vcgtq_u8(v1, v25), 7);
            uint8x16_t v35 = vshrq_n_u8(vcgtq_u8(v3, v27), 7);
            uint8x16_t v40 = vorrq_u8(v16, v32);
            uint8x16_t v42 = vorrq_u8(v18, v34);
            uint8x16_t v41 = vorrq_u8(v17, v33);
            uint8x16_t v43 = vorrq_u8(v19, v35);
            if (vminvq_u8(v0) < r0) r0 = vminvq_u8(v0);
            if (vmaxvq_u8(v0) > r1) r1 = vmaxvq_u8(v0);
            r2 += vaddlvq_u8(v0);
            r3 += vaddlvq_u8(v40);
            if (vminvq_u8(v2) < r0) r0 = vminvq_u8(v2);
            if (vmaxvq_u8(v2) > r1) r1 = vmaxvq_u8(v2);
            r2 += vaddlvq_u8(v2);
            r3 += vaddlvq_u8(v42);
            if (vminvq_u8(v1) < r0) r0 = vminvq_u8(v1);
            if (vmaxvq_u8(v1) > r1) r1 = vmaxvq_u8(v1);
            r2 += vaddlvq_u8(v1);
            r3 += vaddlvq_u8(v41);
            if (vminvq_u8(v3) < r0) r0 = vminvq_u8(v3);
            if (vmaxvq_u8(v3) > r1) r1 = vmaxvq_u8(v3);
            r2 += vaddlvq_u8(v3);
            r3 += vaddlvq_u8(v43);
            i += 64;
        }
        for (; end - i >= 16; i += 16) {
            uint8x16_t v0 = vld1q_u8(p + i);
            uint8x16_t v1 = vdupq_n_u8(16);
            uint8x16_t v2 = vshrq_n_u8(vcltq_u8(v0, v1), 7);
            uint8x16_t v3 = vdupq_n_u8(235);
            uint8x16_t v4 = vshrq_n_u8(vcgtq_u8(v0, v3), 7);
            uint8x16_t v5 = vorrq_u8(v2, v4);
            if (vminvq_u8(v0) < r0) r0 = vminvq_u8(v0);
            if (vmaxvq_u8(v0) > r1) r1 = vmaxvq_u8(v0);
            r2 += vaddlvq_u8(v0);
            r3 += vaddlvq_u8(v5);
        }
        for (; i < end; ++i) {
            uint8_t v0 = p[i];
            uint8_t v1 = 16;
            uint8_t v2 = v0 < v1;
            uint8_t v3 = 235;
            uint8_t v4 = v0 > v3;
            uint8_t v5 = v2 | v4;
            if (v0 < r0) r0 = v0;
            if (v0 > r1) r1 = v0;
            r2 += v0;
            r3 += v5;
        }
        out[0] = r0;
        out[1] = r1;
        out[2] = r2;
        out[3] = r3;
    }
}
