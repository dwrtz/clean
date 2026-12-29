#define _POSIX_C_SOURCE 200809L
#if defined(__aarch64__) && !defined(TEST_PORTABLE)
#include <arm_neon.h>
#else
#include <immintrin.h>
#endif
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "short_scalar.h"
#if defined(__aarch64__) && !defined(TEST_PORTABLE)
#include "short_neon.h"
#else
#include "short.h"
#endif

#define kernel count_short
#define scalar count_scalar

/* Split first, then search within each line using the C library. */
static size_t oracle(const unsigned char *p, size_t n, const unsigned char *key, size_t w) {
    size_t total = 0;
    for (size_t start = 0; start < n;) {
        const unsigned char *nl = memchr(p+start, 10, n-start);
        size_t end = nl ? (size_t)(nl-p) : n;
        for (size_t i = start; i+w <= end; ++i) {
            if (!memcmp(p+i, key, w)) { ++total; break; }
        }
        start = end+1;
    }
    return total;
}

#include "bench.h"

static void differential(void) {
    for (size_t w = 1; w <= 4; ++w) {
        unsigned char *key = span(w);
        memcpy(key, "abba", w);
        for (size_t n = 0; n <= 136; ++n) {
            unsigned char *p = span(n);
            memset(p, 10, n);
            check(p,n,key,w);
            for (size_t j = 0; j+w <= n; ++j) {
                memset(p, 'z', n);
                memcpy(p+j, key, w);
                check(p,n,key,w);
                if (j) p[j-1] = 10;
                if (j+w < n) p[j+w] = 10;
                check(p,n,key,w);
            }
            free(p);
        }
        size_t len = 1048579;
        unsigned char *longline = span(len);
        memset(key, 'a', w);
        memset(longline, 'a', len);
        check(longline,len,key,w);
        longline[128] = longline[len-5] = 10;
        check(longline,len,key,w);
        free(longline);
        for (unsigned test = 0; test < 10000; ++test) {
            size_t n = random32() % 2049;
            unsigned char *p = span(n);
            for (size_t j = 0; j < w; ++j) key[j] = 'a' + random32()%4;
            for (size_t i = 0; i < n; ++i) {
                unsigned b = random32();
                p[i] = b%17 == 0 ? 10 : b%7 == 0 ? (unsigned char)b : 'a'+b%4;
            }
            if (n >= w) memcpy(p + random32()%(n-w+1),key,w);
            check(p,n,key,w);
            free(p);
        }
        free(key);
    }
}

static size_t prepare(const char *name, unsigned char **buf, unsigned char *key, size_t *width) {
    size_t w = !strcmp(name,"dense") ? 1 : !strcmp(name,"sparse") ? 3 : 4;
    size_t n = !strcmp(name,"tail") ? 129 : 1048576 + random32()%128;
    unsigned char *p = span(n);
    memcpy(key, "libx", w);
    for (size_t i = 0; i < n; ++i) {
        unsigned r = random32();
        p[i] = r%79 == 0 ? 10 : "ali.e08b"[r%8];
    }
    for (size_t i = 0; i+w <= n; i += 10+random32()%300) memcpy(p+i,key,w);
    *buf = p;
    *width = w;
    return n;
}
