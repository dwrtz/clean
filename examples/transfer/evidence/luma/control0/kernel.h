#include <stddef.h>
#include <stdint.h>

static inline void scan(const uint8_t *p, size_t n, uint64_t *out) {
    unsigned darkest = 255, brightest = 0;
    uint64_t sum = 0, bad = 0;
    for (size_t i=0; i<n; ++i) {
        unsigned y = p[i];
        if (darkest > y) darkest = y;
        if (brightest < y) brightest = y;
        sum += y;
        bad += y-16u > 219u;
    }
    out[0] = darkest;
    out[1] = brightest;
    out[2] = sum;
    out[3] = bad;
}
