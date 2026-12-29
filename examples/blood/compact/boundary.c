/* Test the actual compact callee even when the sample would pick a filter.
   The timed driver stays byte-identical to the previous experiment. */
#include <arm_neon.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <short_scalar.h>
#include <short_neon.h>
#include <router.h>

static const unsigned char key[5] = {'E','R','R','O','R'};

static void check(const unsigned char *p, size_t n, size_t answer) {
    if (count_scalar(p, n, key, 5) != answer ||
        five_compact(p, n, key) != answer || count_adaptive(p, n, key) != answer) {
        fprintf(stderr, "bad suffix for n=%zu, expected %zu\n", n, answer);
        abort();
    }
}

int main(void) {
    unsigned char bits[64];
    for (unsigned k = 0; k < 64; ++k) {
        memset(bits, 0, sizeof bits);
        bits[k] = 255;
        if (compact_mask(vld1q_u8_x4(bits)) != (UINT64_C(1) << k)) abort();
        memset(bits, 255, sizeof bits);
        bits[k] = 0;
        if (compact_mask(vld1q_u8_x4(bits)) != ~(UINT64_C(1) << k)) abort();
    }

    /* Put the first hit at the last lane of a block. Force a second
       hit at the final legal start, with and without a line break. */
    for (size_t n = 74; n <= 580; ++n) {
        unsigned char *p = malloc(n);
        if (!p) abort();
        memset(p, '.', n);
        memcpy(p+63, key, sizeof key);
        memcpy(p+n-5, key, sizeof key);
        check(p, n, 1);
        p[68] = 10;
        check(p, n, 2);
        free(p);
    }
    /* Before the cutoff there can be either a pending match or a closed
       matching line. No arrangement of the remaining LF bytes changes it. */
    for (size_t n = 10; n <= 580; ++n) {
        unsigned char *p = malloc(n);
        if (!p) abort();
        for (unsigned m = 0; m < 16; ++m) {
            memset(p, '.', n);
            for (unsigned j = 0; j < 4; ++j)
                p[n-4+j] = (m >> j & 1) ? 10 : key[j];
            check(p, n, 0);
            memcpy(p, key, sizeof key);
            check(p, n, 1);
            p[5] = 10;
            check(p, n, 1);
        }
        free(p);
    }
    puts("128 mask and 28422 exact-span boundary cases passed");
}
