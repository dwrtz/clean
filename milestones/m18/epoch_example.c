/* Demonstrate two overlapping guard lifetimes. Concurrent tests and
   forced interleavings are in tests/epoch_stress.c. */
#include "epoch_map.h"
#include <stdlib.h>
#include <stdio.h>

static void check(bool ok)
{
    if (!ok)
        abort();
}

int main(void)
{
    CMap *map = cm_create(1);
    check(map != NULL);
    for (size_t k = 1; k <= 7; ++k)
        check(cm_put(map,k,10*k));

    CMGuard *early = cm_pin(map);
    size_t value = 42;
    check(early && cm_lookup(early,1,&value) && value == 10);
    check(cm_put(map,8,80));             /* Publish B, retire A with tag 1. */
    CMGuard *recent = cm_pin(map);       /* Epoch 2. */
    check(recent && cm_collect(map) == 0);
    puts("A is still protected by the early guard.");

    /* A guard protects memory. Each call observes its own root. */
    check(cm_lookup(early,8,&value) && value == 80);
    cm_unpin(early);
    check(cm_collect(map) == 1);
    check(cm_lookup(recent,8,&value) && value == 80);
    puts("A reclaimed while the newer guard is still active.");

    for (size_t k = 9; k <= 16; ++k)
        check(cm_put(map,k,10*k));        /* Publish C, retire B with tag 2. */
    check(cm_collect(map) == 0);
    check(!cm_lookup(recent,17,&value) && value == 80);
    cm_unpin(recent);
    check(cm_collect(map) == 1 && cm_collect(map) == 0);
    check(cm_get(map,16,&value) && value == 160);
    puts("B reclaimed. All 16 entries remain accessible.");
    for (size_t k = 1; k <= 16; ++k)
        check(cm_get(map,k,&value) && value == k * 10);
    cm_destroy(map);                      /* No outstanding users. */
    return 0;
}
