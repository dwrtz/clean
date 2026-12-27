#include "parallel_clip.h"
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>

int main(void)
{
    /* Separate, initialized arrays stay live until the last join. */
    const size_t src[] = {0, 5, 10, 11, SIZE_MAX, 3, 42, 10, 12, 9, 100};
    const size_t expected[] = {0, 5, 10, 10, 10, 3, 10, 10, 10, 9, 10};
    const size_t n = sizeof src / sizeof src[0];
    size_t dst[sizeof src / sizeof src[0]] = {0};

    /* A cancelled caller could abandon the arrays before the joins finish. */
    int previous;
    if (pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, &previous) != 0)
        return 1;

    /* Four workers include this thread. On a failed launch it takes over
       the entire unstarted suffix. The count excludes words equal to 10. */
    const size_t count = parallel_clip(src, dst, n, 10, 4);
    if (pthread_setcancelstate(previous, NULL) != 0)
        return 1;

    if (count != 5) {
        fprintf(stderr, "expected 5 clipped words, got %zu\n", count);
        return 1;
    }
    for (size_t i = 0; i < n; ++i) {
        if (dst[i] != expected[i]) {
            fprintf(stderr, "word %zu expected %zu, got %zu\n", i, expected[i], dst[i]);
            return 1;
        }
    }
    printf("Clipped %zu of %zu words to a ceiling of 10.\n", count, n);
    for (size_t i = 0; i < n; ++i)
        printf("%zu%c", dst[i], i + 1 == n ? '\n' : ' ');
    return 0;
}
