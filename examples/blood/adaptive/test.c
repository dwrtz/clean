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

/* The common timer has four scratch bytes. Keep the exact five-byte
   pattern in its own object, including under the sanitizers. */
static unsigned char pattern[5];

static size_t kernel(const unsigned char *p, size_t n, const unsigned char *scratch, size_t w) {
    (void)scratch;
    if (w != sizeof pattern) abort();
    return count_adaptive(p, n, pattern);
}

static size_t scalar(const unsigned char *p, size_t n, const unsigned char *scratch, size_t w) {
    (void)scratch;
    return count_scalar(p, n, pattern, w);
}

/* Use memchr to split lines, then find just the first matching start. */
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

/* A sample containing only misses can precede a dense suffix and vice versa.
   Check every callee, even the ones the selector did not choose. */
static void all_paths(unsigned char *p, size_t n) {
    check(p,n,NULL,5);
    size_t expected = oracle(p,n,NULL,5);
    if (count_five(p,n,pattern) != expected || five_first(p,n,pattern) != expected ||
        five_pair(p,n,pattern) != expected || five_ends(p,n,pattern) != expected) abort();
}

static void differential(void) {
    memcpy(pattern, "ERROR", 5);
    for (size_t n = 0; n <= 205; ++n) {
        unsigned char *p = span(n);
        memset(p, 10, n);
        all_paths(p,n);
        for (size_t j = 0; j+5 <= n; ++j) {
            memset(p, '.', n);
            memcpy(p+j, pattern, 5);
            all_paths(p,n);
            if (j) p[j-1] = 10;
            if (j+5 < n) p[j+5] = 10;
            all_paths(p,n);
        }
        free(p);
    }
    const size_t limits[] = {512,1024,2048,4096};
    for (size_t l = 0; l < sizeof limits/sizeof *limits; ++l) {
        const size_t cap = limits[l];
        for (size_t n = cap-2; n <= cap+7; ++n) {
            unsigned char *p = span(n);
            memset(p, 'E', n);
            all_paths(p,n);
            memcpy(p+n-5,pattern,5);
            all_paths(p,n);
            free(p);
        }
        /* Cover all threshold transitions and matches crossing the sample. */
        size_t n = cap+8197;
        unsigned char *p = span(n);
        for (size_t hits = 0; hits <= 26; ++hits) {
            for (size_t kind = 0; kind < 4; ++kind) {
                const char *word = (const char *[]){"ERROR","EQQQR","ERxxx","Exxxx"}[kind];
                memset(p, '.', n);
                for (size_t j = 0; j < hits; ++j) memcpy(p+9*j,word,5);
                for (size_t j = cap+200; j+6 <= n; j+=6) memcpy(p+j,"ERROR\n",6);
                memcpy(p+cap-3,pattern,5);
                p[cap+100] = 10;
                memcpy(p+n-5,pattern,5);
                all_paths(p,n);
            }
        }
        for (size_t j = 0; j+5 <= cap; j += 5) memcpy(p+j,pattern,5);
        memset(p+cap,'.',n-cap);
        p[cap+132] = 10;
        memcpy(p+n-5,pattern,5);
        all_paths(p,n);
        free(p);
    }
    memset(pattern,'a',5);
    size_t n = 1048583;
    unsigned char *p = span(n);
    memset(p,'a',n);
    all_paths(p,n);
    p[63] = p[128] = p[4096] = p[n-6] = 10;
    all_paths(p,n);
    free(p);
    for (unsigned trial = 0; trial < 12000; ++trial) {
        n = random32()%8193;
        p = span(n);
        for (unsigned k = 0; k < 5; ++k) {
            unsigned char c = 1 + random32()%127;
            pattern[k] = c == 10 ? 127 : c;
        }
        for (size_t k = 0; k < n; ++k) {
            uint32_t r = random32();
            p[k] = r%17 == 0 ? 10 : r%3 == 0 ? pattern[r%5] : (unsigned char)r;
        }
        if (n >= 5 && trial%2) memcpy(p+random32()%(n-4),pattern,5);
        all_paths(p,n);
        free(p);
    }
}

/* Preserve the four original kernel distributions. Add a sparse first
   half with a dense second half, and moderately frequent matches. */
static size_t prepare(const char *task, unsigned char **buf, unsigned char *scratch, size_t *width) {
    (void)scratch;
    memcpy(pattern,"ERROR",5);
    *width = 5;
    int tiny = !strcmp(task,"tail"), dense = !strcmp(task,"dense");
    int near = !strcmp(task,"near"), mixed = !strcmp(task,"mixed");
    int logs = !strcmp(task,"frequent");
    if (!tiny && !dense && !near && !mixed && !logs && strcmp(task,"sparse")) abort();
    size_t n = tiny ? 132+random32()%32 : 1048576+random32()%128;
    unsigned char *p = span(n);
    for (size_t i = 0; i < n; ++i) {
        uint32_t r = random32();
        p[i] = r%80 == 0 ? 10 : " abcdiopst=12789"[r%16];
    }
    for (size_t j = random32()%32; j+5 <= n;) {
        memcpy(p+j, near && random32()%32 ? (const unsigned char *)"EQQQR" : pattern, 5);
        if (logs) j += 100+random32()%220;
        else if (dense || near || (mixed && j > n/2)) j += 7+random32()%13;
        else j += 600+random32()%2500;
    }
    *buf = p;
    return n;
}
