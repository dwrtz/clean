#define _POSIX_C_SOURCE 200809L
#include <arm_neon.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "short_scalar.h"
#include "short_neon.h"
#include "router.h"
#include "packed.h"

#define kernel count_packed
#define scalar count_scalar

/* End a line at LF or EOF, then search only within that span. */
static size_t oracle(const unsigned char *p, size_t n, const unsigned char *key, size_t w) {
    size_t total = 0;
    for (size_t start = 0; start < n;) {
        const unsigned char *nl = memchr(p + start, 10, n - start);
        size_t end = nl ? (size_t)(nl - p) : n;
        for (size_t i = start; i + w <= end; ++i) {
            if (!memcmp(p + i, key, w)) { ++total; break; }
        }
        start = end + 1;
    }
    return total;
}

#include "bench.h"

static void differential(void) {
    for (size_t w = 1; w <= 4; ++w) {
        unsigned char *key = span(w);
        memcpy(key, "libc", w);
        for (size_t n = 0; n <= 136; ++n) {
            unsigned char *p = span(n);
            memset(p, 10, n);
            check(p, n, key, w);
            for (size_t i = 0; i + w <= n; ++i) {
                memset(p, 'x', n);
                memcpy(p + i, key, w);
                check(p, n, key, w);
                if (i) p[i-1] = 10;
                if (i + w < n) p[i+w] = 10;
                check(p, n, key, w);
            }
            free(p);
        }
        /* Overlapping matches and carries across many full blocks. */
        size_t len = 1048587;
        unsigned char *line = span(len);
        memset(line, 'a', len);
        memset(key, 'a', w);
        check(line, len, key, w);
        line[64] = line[len - 5] = 10;
        check(line, len, key, w);
        free(line);
        for (unsigned j = 0; j < 10000; ++j) {
            size_t n = random32() % 2049;
            unsigned char *p = span(n);
            for (size_t i = 0; i < w; ++i) key[i] = "az\x80\xff"[random32() % 4];
            for (size_t i = 0; i < n; ++i) {
                unsigned r = random32();
                p[i] = r % 17 ? "az\x80\xff"[r % 4] : 10;
            }
            if (n >= w) memcpy(p + random32() % (n-w+1), key, w);
            check(p, n, key, w);
            free(p);
        }
        free(key);
    }
}

static size_t prepare(const char *task, unsigned char **buf, unsigned char *key, size_t *width) {
    size_t w = !strcmp(task, "one") ? 1 : !strcmp(task, "two") ? 2 :
               !strcmp(task, "lib") ? 3 : 4;
    size_t n = !strcmp(task, "tail") ? 128 + random32() % 32 : 1048576 + random32() % 128;
    unsigned char *p = span(n);
    memcpy(key, "libc", w);
    for (size_t i = 0; i < n; ++i) {
        unsigned r = random32();
        p[i] = r % 79 == 0 ? 10 : "ali.e08b"[r % 8];
    }
    for (size_t i = 0; i+w <= n; i += 10 + random32()%300) memcpy(p+i, key, w);
    *buf = p;
    *width = w;
    return n;
}
