/* Publish a map, overlap an overwrite and growth with scalar readers,
   then reclaim old generations after the reader has returned. */
#include "atomic_map.h"
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>

static void check(bool ok)
{
    if (!ok)
        abort();
}

static void *reader(void *handle)
{
    check(pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, NULL) == 0);
    CMap *map = handle;
    size_t previous = 440;
    for (unsigned i = 0; i < 100000; ++i) {
        size_t word = 0;
        check(cm_get(map, 44, &word) && previous <= word && word <= 442);
        previous = word;
        size_t other = 900;
        const bool hit = cm_get(map, 59, &other);
        check(hit ? other == 590 : other == 900);
        if (word == 442)
            check(hit);
    }
    return NULL;
}

int main(void)
{
    check(pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, NULL) == 0);
    CMap *map = cm_create(1);
    if (!map)
        return 1;
    const size_t initial[] = {14,29,44,6,7,8,9};
    for (size_t i = 0; i < sizeof initial / sizeof initial[0]; ++i)
        check(cm_put(map, initial[i], initial[i] * 10));
    pthread_t worker;
    check(pthread_create(&worker, NULL, reader, map) == 0);
    check(cm_put(map, 44, 441));
    check(cm_put(map, 59, 590));  /* Eighth distinct key triggers growth. */
    check(cm_put(map, 44, 442));
    check(pthread_join(worker, NULL) == 0);

    /* No users or pending admissions. The current table remains live. */
    check(cm_collect(map) == 1 && cm_collect(map) == 0);
    size_t a = 0, b = 0;
    check(cm_get(map, 44, &a) && a == 442);
    check(cm_get(map, 59, &b) && b == 590);
    printf("200000 reads checked. Retired table reclaimed. 44 -> %zu, 59 -> %zu.\n", a,b);
    cm_destroy(map);
    return 0;
}
