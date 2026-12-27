#include "batch.h"
#include <stdint.h>
#include <string.h>

/* One translation unit keeps the M11 shard layout private. Link this object
   instead of cmap.o. Only the ordinary per-shard path is supported. */
#ifdef CM_GLOBAL_LOCK
#error "The M11 global-lock benchmark control is incompatible with batches"
#endif
#include "cmap.c"

_Static_assert(CM_BATCH_MAX == 64 && sizeof(CMRequest) == 24 && sizeof(CMResult) == 16,
               "unsupported batch ABI");

static inline void apply_one(Table *table, const CMRequest *req, CMResult *res)
{
    size_t word = req->value;
    const bool ok = req->put ? table_put(table, req->key, word)
                             : table_get(table, req->key, &word);
    res->value = word;
    res->ok = ok;
}

bool cm_batch(CMap *map, const CMRequest *req, CMResult *res, size_t count)
{
    if (count == 0)
        return true;
    if (count > CM_BATCH_MAX || !map || !req || !res)
        return false;
    const size_t width = map->count;
    const size_t mask = width - 1;
    if (count == 1 || width == 1) {
        Shard *s = &map->shards[req[0].key & mask];
        checked(pthread_mutex_lock(&s->lock));
        for (size_t i = 0; i < count; ++i)
            apply_one(&s->table, req + i, res + i);
        checked(pthread_mutex_unlock(&s->lock));
        return true;
    }

    /* Push in reverse. Following each chain restores input order. Slot 64
       is the sentinel, never an array index. */
    uint8_t head[256], next[CM_BATCH_MAX];
    memset(head, CM_BATCH_MAX, width);
    for (size_t i = count; i != 0;) {
        --i;
        const size_t group = req[i].key & mask;
        next[i] = head[group];
        head[group] = (uint8_t)i;
    }
    for (size_t j = 0; j < width; ++j) {
        size_t i = head[j];
        if (i == CM_BATCH_MAX)
            continue;
        Shard *s = &map->shards[j];
        checked(pthread_mutex_lock(&s->lock));
        do {
            apply_one(&s->table, req + i, res + i);
            i = next[i];
        } while (i != CM_BATCH_MAX);
        checked(pthread_mutex_unlock(&s->lock));
    }
    return true;
}
