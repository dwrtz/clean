#include <stddef.h>
#include <stdint.h>

static inline void scan(const uint8_t *p, size_t n, uint64_t *out) {
    const size_t end = n;
    {
        size_t i = 0;
        uint64_t r0 = 0;
        uint64_t r1 = 0;
        uint8_t h11 = 1;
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
