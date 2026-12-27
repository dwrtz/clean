#ifndef CLEAN_CMAP_H
#define CLEAN_CMAP_H
#include <stdbool.h>
#include <stddef.h>

typedef struct CMap CMap;

/* Choose a power of two in [1,256]. NULL on invalid width or startup failure.
   Publish a successful result to other threads through synchronization.
   Prevent cancellation or any other nonlocal exit during calls. */
CMap *cm_create(size_t shards);

/* A failed insert (including key zero) preserves the mapping. */
bool cm_put(CMap *map, size_t key, size_t value);

/* out points to a private initialized word outside the map. Miss preserves it. */
bool cm_get(CMap *map, size_t key, size_t *out);

/* After every caller has returned and no new calls are possible, destroy once.
   NULL is accepted. A non-null pointer becomes invalid on return. */
void cm_destroy(CMap *map);
#endif
