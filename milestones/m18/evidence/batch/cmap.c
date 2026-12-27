#include "cmap.h"
#include "table.h"
#include <pthread.h>
#include <stdlib.h>

/* Each shard starts on its own 64-byte boundary. No table pointer escapes. */
typedef struct {
    _Alignas(64) pthread_mutex_t lock;
    Table table;
} Shard;

struct CMap {
    size_t count;
    Shard shards[];
};

_Static_assert(sizeof(size_t) == 8 && sizeof(CMap) == 64 && sizeof(Shard) == 128,
               "unsupported map ABI");

static void checked(int status)
{
    if (status != 0)
        abort();
}

CMap *cm_create(size_t shards)
{
    if (shards == 0 || shards > 256 || (shards & (shards - 1)) != 0)
        return NULL;
    CMap *map = aligned_alloc(64, sizeof(CMap) + shards * sizeof(Shard));
    if (!map)
        return NULL;
    map->count = shards;
    for (size_t i = 0; i < shards; ++i) {
        map->shards[i].table = (Table){0};
        if (pthread_mutex_init(&map->shards[i].lock, NULL) != 0) {
            while (i != 0)
                checked(pthread_mutex_destroy(&map->shards[--i].lock));
            free(map);
            return NULL;
        }
    }
    return map;
}

static Shard *select_shard(CMap *map, size_t key, pthread_mutex_t **lock)
{
    const size_t i = key % map->count;
#ifdef CM_GLOBAL_LOCK
    /* Benchmark control only. All partitions share lock zero. */
    *lock = &map->shards[0].lock;
#else
    *lock = &map->shards[i].lock;
#endif
    return &map->shards[i];
}

bool cm_put(CMap *map, size_t key, size_t value)
{
    pthread_mutex_t *lock;
    Shard *shard = select_shard(map, key, &lock);
    checked(pthread_mutex_lock(lock));
    const bool ok = table_put(&shard->table, key, value);
    checked(pthread_mutex_unlock(lock));
    return ok;
}

bool cm_get(CMap *map, size_t key, size_t *out)
{
    pthread_mutex_t *lock;
    Shard *shard = select_shard(map, key, &lock);
    checked(pthread_mutex_lock(lock));
    const bool ok = table_get(&shard->table, key, out);
    checked(pthread_mutex_unlock(lock));
    return ok;
}

void cm_destroy(CMap *map)
{
    if (!map)
        return;
    for (size_t i = map->count; i != 0; --i) {
        Shard *shard = &map->shards[i - 1];
        if (!table_destroy(&shard->table))
            abort();
        checked(pthread_mutex_destroy(&shard->lock));
    }
    free(map);
}
