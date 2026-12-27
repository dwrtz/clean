/* One shard. This example inserts into a scanned hole and overwrites it
   before publication. The old table stays protected by one guard. */
#include "incremental_map.h"
#include <stdio.h>
#include <stdlib.h>

static void check(bool ok) { if (!ok) abort(); }

int main(void)
{
    CMap *map = cm_create(1);
    check(map != NULL);
    for (size_t k = 1; k <= 8; ++k)
        check(cm_put(map,k,k));
    check(cm_collect(map) == 1);
    CMGuard *early = cm_pin(map);
    check(early != NULL);
    for (size_t k = 9; k <= 12; ++k)
        check(cm_put(map,k,k));       /* Initialize 63 private cells. */
    check(cm_put(map,13,13));
    check(cm_put(map,14,14));         /* Scanned old slots 0 through 15. */
    check(cm_put(map,15,15));         /* Slot 15 was empty when scanned. */
    check(cm_put(map,15,1500));       /* Update both versions. */
    size_t value = 0;
    check(cm_lookup(early,15,&value) && value == 1500);
    printf("Before publication, key 15 holds %zu.\n",value);

    check(cm_put(map,16,16));         /* Last 7 old slots then cutover. */
    CMGuard *recent = cm_pin(map);
    check(recent && cm_lookup(recent,15,&value) && value == 1500);
    printf("After publication, key 15 holds %zu.\n",value);
    check(cm_collect(map) == 0);
    cm_unpin(early);
    check(cm_collect(map) == 1);
    for (size_t k = 1; k <= 16; ++k)
        check(cm_lookup(recent,k,&value) && value == (k == 15 ? 1500 : k));
    cm_unpin(recent);
    cm_destroy(map);
    puts("All 16 mappings checked. The old table was reclaimed.");
    return 0;
}
