#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define CL_HINT
#include "kernel.h"

/* Consume a high byte and the whole run of continuations that follows.
   An isolated continuation still starts a character. */
static size_t oracle(const unsigned char *p, size_t n, const unsigned char *key, size_t w) {
    (void)key;
    (void)w;
    size_t count = 0, i = 0;
    while (i < n && p[i]) {
        ++count;
        if (p[i++] >= 128) while (i < n && (p[i] & 192) == 128) ++i;
    }
    return count;
}

static size_t kernel(const unsigned char *p, size_t n, const unsigned char *key, size_t w) {
    (void)key;
    (void)w;
    return (size_t)clean_length(p,(int)n);
}

static size_t scalar(const unsigned char *p, size_t n, const unsigned char *key, size_t w) {
    (void)key;
    (void)w;
    size_t total = 0;
    for (size_t i = 0; i < n && p[i]; ++i)
        total += cl_step(i ? p[i-1] >> 7 : 0, p[i]);
    return total;
}

#include "bench.h"

static void differential(void) {
    for (unsigned v = 0; v < 65536; ++v) {
        unsigned char pair[] = {v >> 8, v & 255};
        check(pair,2,NULL,0);
    }
    for (size_t n = 0; n < 260; ++n) {
        unsigned char *p = span(n);
        for (size_t j = 0; j <= n; ++j) {
            for (size_t i = 0; i < n; ++i) p[i] = 1+random32()%255;
            if (j < n) p[j] = 0;
            check(p,n,NULL,0);
        }
        free(p);
    }
}

static size_t prepare(const char *name, unsigned char **buf, unsigned char *key, size_t *width) {
    (void)key;
    (void)width;
    static const unsigned char mix[] = "caf\xc3\xa9 \xe6\x9d\xb1\xe4\xba\xac \xf0\x9f\x8c\x8d ";
    size_t n = !strcmp(name,"tiny") ? random32()%16 : 131072+random32()%64;
    unsigned char *p = span(n);
    unsigned offset = random32();
    for (size_t i = 0; i < n; ++i) {
        if (!strcmp(name,"malformed")) p[i] = 1 + random32()%255;
        else if (!strcmp(name,"mixed")) p[i] = mix[(i+offset)%(sizeof mix-1)];
        else p[i] = 32+random32()%95;
    }
    *buf = p;
    return n;
}
