#ifndef CLEAN_ATOMIC_MAP_H
#define CLEAN_ATOMIC_MAP_H

#include "batch.h"

/* Alternate implementation of cmap.h and batch.h. Link atomic_map.o alone
   for these APIs. Only scalar cm_get is lock-free. Stop admission and wait
   for all users before collecting or destroying. cm_collect preserves the
   active tables and returns the number of retired allocations it released.
   Subsequent users need a synchronized handoff of the live map. */
size_t cm_collect(CMap *map);

#endif
