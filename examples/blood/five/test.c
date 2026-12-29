#define _POSIX_C_SOURCE 200809L
#include <arm_neon.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "short_scalar.h"
#include "short_neon.h"
#include "five_neon.h"

/* The common timer's optional scratch key is only four bytes. Store
   the full test pattern separately, also giving ASan an exact object. */
static unsigned char pattern[5];
static size_t kernel(const unsigned char *p, size_t n, const unsigned char *scratch, size_t w) {
    (void)scratch;
    if (w != sizeof pattern) abort();
    return count_five(p, n, pattern);
}

static size_t scalar(const unsigned char *p, size_t n, const unsigned char *scratch, size_t w) {
    (void)scratch;
    return count_scalar(p, n, pattern, w);
}

/* Split at LF, then stop after the first successful memcmp in a line. */
static size_t oracle(const unsigned char *p, size_t n, const unsigned char *scratch, size_t w) {
    (void)scratch;
    size_t total = 0;
    for (size_t start = 0; start < n;) {
        const unsigned char *end = memchr(p+start, 10, n-start);
        size_t stop = end ? (size_t)(end-p) : n;
        for (size_t j = start; j+w <= stop; ++j)
            if (!memcmp(p+j, pattern, w)) { ++total; break; }
        start = stop+1;
    }
    return total;
}

#include "bench.h"

static void differential(void) {
    memcpy(pattern, "ERROR", 5);
    for (size_t n = 0; n <= 205; ++n) {
        unsigned char *p = span(n);
        memset(p, 10, n);
        check(p,n,NULL,5);
        for (size_t j = 0; j+5 <= n; ++j) {
            memset(p, '.', n);
            memcpy(p+j, pattern, 5);
            check(p,n,NULL,5);
            if (j) p[j-1] = 10;
            if (j+5 < n) p[j+5] = 10;
            check(p,n,NULL,5);
            for (int k = 0; k < 5; ++k) {
                p[j+k] = '?';
                check(p,n,NULL,5);
                p[j+k] = pattern[k];
            }
        }
        free(p);
    }
    /* A pending match reaches an empty block with and without a newline. */
    unsigned char mid[256];
    memset(mid, '.', sizeof mid);
    memcpy(mid+63, pattern, 5);
    memcpy(mid+191, pattern, 5);
    check(mid,sizeof mid,NULL,5);
    mid[101] = 10;
    check(mid,sizeof mid,NULL,5);
    memset(pattern, 'a', 5);
    size_t length = 1048583;
    unsigned char *line = span(length);
    memset(line, 'a', length);
    check(line,length,NULL,5);
    line[63] = line[128] = line[length-6] = 10;
    check(line,length,NULL,5);
    free(line);
    for (unsigned j = 0; j < 20000; ++j) {
        size_t n = random32() % 2049;
        unsigned char *p = span(n);
        for (unsigned k = 0; k < 5; ++k) {
            unsigned char c = 1 + random32()%127;
            pattern[k] = c == 10 ? 127 : c;
        }
        for (size_t k = 0; k < n; ++k) {
            uint32_t r = random32();
            p[k] = r%17 == 0 ? 10 : r%3 == 0 ? pattern[r%5] : (unsigned char)r;
        }
        if (n >= 5 && j%2) memcpy(p+random32()%(n-4),pattern,5);
        check(p,n,NULL,5);
        free(p);
    }
}

static size_t prepare(const char *task, unsigned char **buf, unsigned char *scratch, size_t *width) {
    (void)scratch;
    memcpy(pattern,"ERROR",5);
    *width = 5;
    int tiny = !strcmp(task,"tail"), dense = !strcmp(task,"dense");
    int near = !strcmp(task,"near");
    if (!tiny && !dense && !near && strcmp(task,"sparse")) abort();
    size_t n = tiny ? 132+random32()%32 : 1048576+random32()%128;
    unsigned char *p = span(n);
    for (size_t i = 0; i < n; ++i) {
        uint32_t r = random32();
        p[i] = r%80 == 0 ? 10 : " abcdiopst=12789"[r%16];
    }
    for (size_t j = random32()%32; j+5 <= n;) {
        memcpy(p+j, near && random32()%32 ? (const unsigned char *)"EQQQR" : pattern, 5);
        j += dense || near ? 7+random32()%13 : 600+random32()%2500;
    }
    *buf = p;
    return n;
}
