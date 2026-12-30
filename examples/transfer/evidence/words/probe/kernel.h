#include <stddef.h>
#include <stdint.h>
#include <arm_neon.h>

static inline void scan(const uint8_t *p, size_t n, uint64_t *out) {
    const size_t end = n;
    {
        size_t i = 0;
        uint64_t r0 = 0;
        uint64_t r1 = 0;
        uint8x16_t d1 = vdupq_n_u8(1);
        for (; end - i >= 16; i += 16) {
            uint8x16_t v0 = vdupq_n_u8(0);
            uint8x16_t v1 = vextq_u8(d1, v0, 15);
            d1 = v0;
            uint8x16_t v2 = vdupq_n_u8(1);
            uint8x16_t v3 = vandq_u8(v1, v2);
            r0 += vaddlvq_u8(v0);
            r1 += vaddlvq_u8(v3);
        }
        uint8_t h1 = vgetq_lane_u8(d1, 15);
        for (; i < end; ++i) {
            uint8_t v0 = 0;
            uint8_t v1 = h1;
            h1 = v0;
            uint8_t v2 = 1;
            uint8_t v3 = v1 & v2;
            r0 += v0;
            r1 += v3;
        }
        out[0] = r0;
        out[1] = r1;
    }
}
