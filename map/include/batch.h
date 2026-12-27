#ifndef CLEAN_BATCH_H
#define CLEAN_BATCH_H
#include "cmap.h"

enum { CM_BATCH_MAX = 64 };

typedef struct {
    size_t key;
    size_t value;  /* Put argument or value to preserve on a missed get. */
    bool put;
} CMRequest;

typedef struct {
    size_t value;  /* Found value, miss default or original put argument. */
    bool ok;
} CMResult;

/* Requires a live map and disjoint request/result arrays private to the
   caller for the entire call. Empty batches may pass null pointers.
   True means every item ran. Check res[i].ok separately for each result.
   Same-shard requests execute in input order. There is no global snapshot. */
bool cm_batch(CMap *map, const CMRequest *req, CMResult *res, size_t count);
#endif
