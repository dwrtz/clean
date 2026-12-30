#include <stddef.h>
#include <stdint.h>

static inline void scan(const uint8_t *p, size_t n, uint64_t *out) {
    uint64_t lines = 0, words = 0;
    unsigned prev = 1;
    for (size_t i=0; i<n; ++i) {
        unsigned c = p[i];
        unsigned space = c==' ' || c-'\t' <= '\r'-'\t';
        lines += c=='\n';
        words += prev && !space;
        prev = space;
    }
    out[0] = lines;
    out[1] = words;
}
