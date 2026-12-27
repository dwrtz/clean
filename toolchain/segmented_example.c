/* A migration from 2047 to 4095 cells, with one guard spanning cutover. */
#include "segmented_map.h"
#include <stdio.h>
#include <stdlib.h>

static void check(bool ok) { if (!ok) abort(); }

int main(void)
{
    CMap *map = cm_create(1);
    check(map != NULL);
    for (size_t k = 1; k <= 896; ++k)
        check(cm_put(map,k,k));
    check(cm_collect(map) == 7);
    CMGuard *early = cm_pin(map);
    check(early != NULL);

    /* 64 new keys initialize 4095 cells over four allocations. */
    for (size_t k = 897; k <= 960; ++k)
        check(cm_put(map,k,k));
    for (size_t k = 961; k <= 992; ++k)
        check(cm_put(map,k,k));
    /* Slot 993 was empty when scanned. Both writes must reach the draft. */
    check(cm_put(map,993,993));
    check(cm_put(map,993,42));
    size_t value = 0;
    check(cm_lookup(early,993,&value) && value == 42);
    printf("Before publication, key 993 holds %zu.\n",value);

    for (size_t k = 994; k <= 1024; ++k)
        check(cm_put(map,k,k));
    CMGuard *recent = cm_pin(map);
    check(recent && cm_lookup(recent,993,&value) && value == 42);
    printf("After publication, key 993 holds %zu.\n",value);
    check(cm_collect(map) == 0);
    cm_unpin(early);
    check(cm_collect(map) == 1);
    for (size_t k = 1; k <= 1024; ++k)
        check(cm_lookup(recent,k,&value) && value == (k == 993 ? 42 : k));
    cm_unpin(recent);
    cm_destroy(map);
    puts("All 1024 mappings checked. The old directory and both segments were reclaimed.");
    return 0;
}
