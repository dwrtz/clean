#include <stddef.h>
#include <stdint.h>

static inline void scan(const uint8_t *p, size_t n, uint64_t *out) {
    const size_t end = n > 61 ? n - 61 : 0;
    {
        size_t i = 0;
        uint64_t r0 = 0;
        uint64_t r1 = 0;
        for (; i < end; ++i) {
            uint8_t v0 = p[i + 61];
            uint8_t v1 = p[i + 58];
            uint8_t v2 = v0 > v1 ? v0 : v1;
            uint8_t v3 = v0 < v1 ? v0 : v1;
            uint8_t v4 = v2 - v3;
            r0 += v4;
            if (v4 > r1) r1 = v4;
        }
        out[0] = r0;
        out[1] = r1;
    }
    {
        size_t i = 0;
        uint64_t r0 = 0;
        uint64_t r1 = 0;
        for (; i < end; ++i) {
            uint8_t v0 = p[i + 61];
            uint8_t v1 = p[i];
            uint8_t v2 = v0 > v1 ? v0 : v1;
            uint8_t v3 = v0 < v1 ? v0 : v1;
            uint8_t v4 = v2 - v3;
            r0 += v4;
            if (v4 > r1) r1 = v4;
        }
        out[2] = r0;
        out[3] = r1;
    }
    {
        size_t i = 0;
        uint64_t r0 = 0;
        uint64_t r1 = 0;
        for (; i < end; ++i) {
            uint8_t v0 = p[i + 61];
            uint8_t v1 = p[i + 13];
            uint8_t v2 = v0 > v1 ? v0 : v1;
            uint8_t v3 = v0 < v1 ? v0 : v1;
            uint8_t v4 = v2 - v3;
            r0 += v4;
            if (v4 > r1) r1 = v4;
        }
        out[4] = r0;
        out[5] = r1;
    }
}
