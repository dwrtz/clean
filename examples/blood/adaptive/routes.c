/* Test only. Replace the four entry points with distinct return values.
   The measured header still executes its actual NEON sampling loop. */
#include <arm_neon.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <short_scalar.h>
#include <short_neon.h>

enum route { DENSE, FIRST, PAIR, ENDS };
static const unsigned char key[5] = {'E','R','R','O','R'};
static const unsigned char *input;
static size_t length;

static size_t called(enum route r, const unsigned char *p, size_t n, const unsigned char *k) {
    if (p != input || n != length || k != key) abort();
    return r;
}

#define count_five(p,n,k) called(DENSE,p,n,k)
#define five_first(p,n,k) called(FIRST,p,n,k)
#define five_pair(p,n,k) called(PAIR,p,n,k)
#define five_ends(p,n,k) called(ENDS,p,n,k)
#include <adaptive.h>

struct policy {
    const char *name;
    unsigned span, offset, dense, secondary;
    enum route collision, small;
};

static const struct policy policies[] = {
    {"adaptive", 0, 0, 0, 0, DENSE, DENSE},
    {"brief", 512, 1, 4, 3, PAIR, FIRST},
    {"wide", 4096, 1, 18, 12, PAIR, FIRST},
    {"ends", 1024, 4, 10, 5, ENDS, PAIR},
    {"hybrid", 2048, 1, 24, 16, PAIR, FIRST}
};

static enum route expected(const struct policy *s, unsigned singles, unsigned pairs) {
    if (length < s->span+s->offset) return s->small;
    if (pairs >= s->dense) return DENSE;
    if (singles >= s->secondary) return s->collision;
    if (s->span == 2048 && pairs >= 4) return ENDS;
    return FIRST;
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    const struct policy *s = NULL;
    for (size_t j = 0; j < sizeof policies/sizeof *policies; ++j)
        if (!strcmp(argv[1], policies[j].name)) s = &policies[j];
    if (!s) return 2;
    unsigned calls[4] = {0};
    for (unsigned extra = 0; extra < 3; ++extra) {
        size_t limit = s->span ? s->span : 512;
        length = limit+s->offset-1+extra;
        unsigned char *p = malloc(length);
        if (!p) abort();
        input = p;
        for (unsigned single = 0; single <= 26; ++single) {
            for (unsigned pair = 0; pair <= single; ++pair) {
                memset(p, '.', length);
                for (unsigned j = 0; j < single; ++j) {
                    /* The final pair uses the last lane and last legal byte. */
                    size_t i = limit-1-8*j;
                    if (i < length) p[i] = 'E';
                    if (j < pair && i+s->offset < length) p[i+s->offset] = 'R';
                }
                size_t got = count_adaptive(p, length, key);
                if (got != expected(s, single, pair)) {
                    fprintf(stderr, "%s n=%zu singles=%u pairs=%u got=%zu\n",
                            s->name, length, single, pair, got);
                    return 1;
                }
                ++calls[got];
            }
        }
        free(p);
    }
    printf("%s routes dense=%u first=%u pair=%u ends=%u\n",
           s->name, calls[DENSE], calls[FIRST], calls[PAIR], calls[ENDS]);
}
