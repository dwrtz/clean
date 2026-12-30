#include <stddef.h>
#include <stdint.h>

static inline void scan(const uint8_t *p, size_t n, uint64_t *out) {
    uint64_t sum[3] = {0}, peak[3] = {0};
    for (size_t i=61; i<n; i++) {
        int sample = p[i];
        int d0 = sample - p[i-3];
        unsigned a0 = d0<0 ? -d0 : d0;
        sum[0] += a0;
        if (peak[0]<a0) peak[0] = a0;
        int d1 = sample - p[i-61];
        unsigned a1 = d1<0 ? -d1 : d1;
        sum[1] += a1;
        if (peak[1]<a1) peak[1] = a1;
        int d2 = sample - p[i-48];
        unsigned a2 = d2<0 ? -d2 : d2;
        sum[2] += a2;
        if (peak[2]<a2) peak[2] = a2;
    }
    for (int j=0; j<3; j++) {
        out[2*j] = sum[j];
        out[2*j+1] = peak[j];
    }
}
