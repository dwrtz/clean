#include "ring.h"
#include <stdio.h>
#include <inttypes.h>
#include <stdlib.h>

static size_t issued, released;
static unsigned grant;

uint32_t *alloc32(size_t n) {
    if (!grant) return NULL;
    if (!n || n > 8192) abort();
    uint32_t *p = malloc(n * sizeof(*p));
    if (!p) abort();
    ++issued;
    return p;
}

void release32(uint32_t *p) {
    ++released;
    free(p);
}

int main(void) {
    Ring r;
    ring_init(&r);
    uint32_t in[128], out[128];
    size_t a, b;
    unsigned op;
    while (scanf("%u %zu %zu %u", &op, &a, &b, &grant) == 4) {
        bool ok = true;
        size_t count = 0;
        switch (op) {
        case 0: ok = ring_reserve(&r, a); break;
        case 1:
            if (a > 128) abort();
            for (size_t j=0; j<a; ++j) in[j] = (uint32_t)(b+17*j);
            ok = ring_write(&r, a ? in : NULL, a);
            break;
        case 2:
            if (a > 128) abort();
            ok = ring_read(&r, a ? out : NULL, a);
            if (ok) count = a;
            break;
        case 3: ok = ring_append(&r, a, b); break;
        case 4: ring_destroy(&r); break;
        default: abort();
        }
        printf("%d %zu %zu %zu %zu %zu %zu",ok,r.head,r.cap,r.len,issued,released,count);
        for (size_t j=0; j<count; ++j) printf(" %" PRIu32,out[j]);
        for (size_t j=0; j<r.len; ++j) printf(" %" PRIu32,r.data[(r.head+j)%r.cap]);
        putchar('\n');
    }
    if (!feof(stdin) || r.data || issued != released) return 1;
    return 0;
}
