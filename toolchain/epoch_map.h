#ifndef CLEAN_EPOCH_MAP_H
#define CLEAN_EPOCH_MAP_H
#include "batch.h"

/* Alternative provider. Never mix handles or symbols with another provider.
   cm_get uses a temporary guard, or a shard lock if the guard pool is full.
   The manual API amortizes pinning across any number of sequential lookups.
   One owner per guard. Do not copy, share, or use it after cm_unpin.
   The owner must release exactly once before map destruction. */
#define CM_GUARDS 256
typedef struct CMGuard CMGuard;
CMGuard *cm_pin(CMap *map);  /* NULL for a null map or unsuccessful scan. */
bool cm_lookup(CMGuard *guard, size_t key, size_t *out);
void cm_unpin(CMGuard *guard);  /* NULL allowed. */

/* Online pass, safe alongside all calls except destruction. Counts retired
   tables freed by this call. A zero result need not mean an empty backlog.
   Stop all users, including collectors and guard owners, before cm_destroy. */
size_t cm_collect(CMap *map);
#endif
