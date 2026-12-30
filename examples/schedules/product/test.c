#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "kernel.h"
#include "oracle.h"

static uint64_t clock_ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC_RAW, &t)) abort();
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static void check(size_t m, size_t n, size_t k, const uint8_t *a,
                  const uint8_t *b, int timed) {
    size_t size = m*n*sizeof(uint64_t);
    uint64_t *out = malloc(size ? size : 1);
    uint64_t *want = malloc(size ? size : 1);
    if (!out || !want) abort();
    memset(out, 0xa5, size);
    oracle(m, n, k, a, b, want);
    product(m, n, k, a, b, out);
    if (memcmp(out, want, size)) abort();
    if (timed) {
        void (*volatile f)(size_t, size_t, size_t, const uint8_t *,
                           const uint8_t *, uint64_t *) = product;
        size_t rounds = 1 + 8388608/(m*n*k);
        uint64_t start = clock_ns();
        for (size_t r = 0; r < rounds; ++r) f(m, n, k, a, b, out);
        uint64_t dt = clock_ns() - start;
        if (!dt || memcmp(out, want, size)) abort();
        uint64_t checksum = 0;
        for (size_t j = 0; j < m*n; ++j) checksum += out[j];
        printf("%llu %llu\n", (unsigned long long)dt, (unsigned long long)checksum);
    }
    free(want);
    free(out);
}

static uint32_t state = 1;
static unsigned sample(void) {
    state = 1664525u*state + 1013904223u;
    return state >> 24;
}

static void trial(size_t m, size_t n, size_t k, int full) {
    uint8_t *a = malloc(m && k ? m*k : 1);
    uint8_t *b = malloc(k && n ? k*n : 1);
    if (!a || !b) abort();
    for (size_t i = 0; i < m*k; ++i) a[i] = full ? 255 : sample();
    for (size_t i = 0; i < k*n; ++i) b[i] = full ? 255 : sample();
    check(m, n, k, a, b, 0);
    free(a);
    free(b);
}

static size_t get16(const uint8_t *p) {
    return (unsigned)p[0] + 256u*p[1];
}

int main(int argc, char **argv) {
    if (argc == 1) {
        size_t edge[] = {0, 1, 2, 3, 7, 8, 9, 15, 16, 17, 31, 32, 33};
        size_t count = sizeof(edge)/sizeof(edge[0]), cases = 0;
        for (size_t r = 0; r < count; ++r)
            for (size_t c = 0; c < count; ++c)
                for (size_t k = 0; k < count; ++k, ++cases)
                    trial(edge[r], edge[c], edge[k], cases % 3 == 0);
        for (size_t i = 0; i < 600; ++i, ++cases) {
            size_t r = sample()%49;
            size_t c = sample()%59;
            size_t k = sample()%81;
            trial(r, c, k, 0);
        }
        trial(1, 1, 70000, 1);  /* Exceeds UINT32_MAX. */
        printf("%zu independent differential cases\n", cases+1);
        return 0;
    }
    if (argc != 2) return 1;
    size_t size = strtoull(argv[1], NULL, 10);
    if (size < 6 || size > 6+512*1024) return 1;
    uint8_t *p = malloc(size);
    if (!p || fread(p, 1, size, stdin) != size || getchar() != EOF) return 1;
    size_t m = get16(p), n = get16(p+2), k = get16(p+4);
    if (!m || !n || !k || m > 512 || n > 512 || k > 512 || size != 6+(m+n)*k) return 1;
    check(m,n,k,p+6,p+6+m*k,1);
    free(p);
    return 0;
}
