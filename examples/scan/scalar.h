#include <stddef.h>
#include <stdint.h>

static inline void scan(const uint8_t *p, size_t n, uint64_t *out) {
    const size_t end = n > 1 ? n - 1 : 0;
    {
        size_t i = 0;
        uint64_t r0 = 0;
        uint8_t h7 = 41;
        uint8_t h8 = 99;
        for (; i < end; ++i) {
            uint8_t v0 = p[i];
            uint8_t v1 = 10;
            uint8_t v2 = v0 >= v1;
            uint8_t v3 = 17;
            uint8_t v4 = v0 <= v3;
            uint8_t v5 = v2 & v4;
            uint8_t v6 = p[i + 1];
            uint8_t v7 = h7;
            h7 = v0;
            uint8_t v8 = h8;
            h8 = v7;
            uint8_t v9 = v6 > v8;
            uint8_t v10 = v0 ^ v6;
            uint8_t v11 = 0;
            uint8_t v12 = v9 ? v10 : v11;
            uint8_t v13 = v5 ? v12 : v11;
            r0 += v13;
        }
        out[0] = r0;
    }
    {
        size_t i = 0;
        uint64_t r0 = 0;
        uint8_t h9 = 41;
        uint8_t h10 = 99;
        for (; i < end; ++i) {
            uint8_t v0 = p[i];
            uint8_t v1 = 10;
            uint8_t v2 = v0 >= v1;
            uint8_t v3 = 17;
            uint8_t v4 = v0 <= v3;
            uint8_t v5 = v2 & v4;
            uint8_t v6 = p[i + 1];
            uint8_t v7 = 0;
            uint8_t v8 = v5 ? v6 : v7;
            uint8_t v9 = h9;
            h9 = v0;
            uint8_t v10 = h10;
            h10 = v9;
            uint8_t v11 = v5 ? v10 : v7;
            uint8_t v12 = v8 + v11;
            if (v12 > r0) r0 = v12;
        }
        out[1] = r0;
    }
    {
        size_t i = 0;
        uint64_t r0 = 255;
        uint8_t h1 = 41;
        uint8_t h2 = 99;
        for (; i < end; ++i) {
            uint8_t v0 = p[i];
            uint8_t v1 = h1;
            h1 = v0;
            uint8_t v2 = h2;
            h2 = v1;
            uint8_t v3 = p[i + 1];
            uint8_t v4 = v2 > v3 ? v2 : v3;
            if (v4 < r0) r0 = v4;
        }
        out[2] = r0;
    }
}
