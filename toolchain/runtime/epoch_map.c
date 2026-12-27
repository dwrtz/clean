#include "epoch_map.h"
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    _Atomic size_t key;
    _Atomic size_t value;
} Cell;

typedef struct Generation Generation;
struct Generation {
    size_t cap;
    Generation *older;
    size_t retired; /* shard lock only, zero while current */
    Cell slots[];
};

typedef struct {
    _Alignas(64) _Atomic(Generation *) root;
    _Alignas(64) pthread_mutex_t lock;
    size_t used;
    CMap *owner;
} Shard;

struct CMGuard {
    _Alignas(64) _Atomic size_t stamp;
    CMap *owner;
};

struct CMap {
    size_t count;
    _Alignas(64) _Atomic size_t clock;
    CMGuard guards[CM_GUARDS];
    Shard shards[];
};

_Static_assert(_Generic((size_t)0, unsigned long: 1, default: 0) &&
               sizeof(size_t) == 8 && ATOMIC_LONG_LOCK_FREE == 2 &&
               ATOMIC_POINTER_LOCK_FREE == 2, "requires lock-free 64-bit words and pointers");
_Static_assert(sizeof(Cell) == 16 && sizeof(Generation) == 24 && sizeof(CMGuard) == 64 &&
               sizeof(Shard) == 128 && sizeof(CMap) == 16512 && CM_BATCH_MAX == 64 &&
               sizeof(CMRequest) == 24 && sizeof(CMResult) == 16, "unsupported ABI");

#ifdef CM_TEST_HOOKS
extern void cm_hook(unsigned event, size_t key);
#define HOOK(i,k) cm_hook((i),(k))
#else
#define HOOK(i,k) ((void)0)
#endif

static void checked(int status)
{
    if (status != 0)
        abort();
}

CMap *cm_create(size_t shards)
{
    if (!shards || shards > 256 || (shards & (shards - 1)))
        return NULL;
    CMap *map = aligned_alloc(64, sizeof(CMap) + shards * sizeof(Shard));
    if (!map)
        return NULL;
    map->count = shards;
    atomic_init(&map->clock, 1);
    for (size_t i = 0; i < CM_GUARDS; ++i) {
        atomic_init(&map->guards[i].stamp, 0);
        map->guards[i].owner = map;
    }
    for (size_t i = 0; i < shards; ++i) {
        Shard *s = &map->shards[i];
        atomic_init(&s->root, NULL);
        s->used = 0;
        s->owner = map;
        if (pthread_mutex_init(&s->lock, NULL)) {
            while (i)
                checked(pthread_mutex_destroy(&map->shards[--i].lock));
            free(map);
            return NULL;
        }
    }
    return map;
}

static inline Shard *select_shard(CMap *map, size_t key)
{
    return &map->shards[key & (map->count - 1)];
}

/* Only the published pointer, keys and values are shared with readers.
   A published key never changes. Retired generations are frozen. */
static inline bool read_slot(Generation *g, size_t key, size_t *out, bool trace)
{
    if (!g || !key)
        return false;
    const size_t cap = g->cap;
    size_t i = key % cap;
    for (size_t left = cap; left != 0; --left) {
        const size_t seen = atomic_load_explicit(&g->slots[i].key, memory_order_seq_cst);
        if (!seen)
            return false;
        if (seen == key) {
            if (trace)
                HOOK(4, key);
            *out = atomic_load_explicit(&g->slots[i].value, memory_order_seq_cst);
            return true;
        }
        if (++i == cap)
            i = 0;
    }
    return false; /* Unreachable for a valid half-full generation. */
}

/* A hint, never a reservation. Nested pins still claim distinct slots.
   A late announcement can be stale. It can only delay a future free,
   because the root is first loaded AFTER the successful announcement. */
CMGuard *cm_pin(CMap *map)
{
    static _Thread_local size_t hint;
    if (!map)
        return NULL;
    const size_t epoch = atomic_load_explicit(&map->clock, memory_order_seq_cst);
    HOOK(6, epoch);
    for (size_t j = 0; j < CM_GUARDS; ++j) {
        const size_t i = (hint + j) % CM_GUARDS;
        CMGuard *slot = &map->guards[i];
        size_t empty = 0;
        if (atomic_compare_exchange_strong_explicit(&slot->stamp, &empty, epoch,
                                                   memory_order_seq_cst, memory_order_seq_cst)) {
            hint = i;
            HOOK(7, epoch);
            return slot;
        }
    }
    return NULL;
}

bool cm_lookup(CMGuard *guard, size_t key, size_t *out)
{
    if (!guard || !key)
        return false;
    Shard *s = select_shard(guard->owner, key);
    Generation *g = atomic_load_explicit(&s->root, memory_order_seq_cst);
    HOOK(1, key);
    return read_slot(g, key, out, true);
}

void cm_unpin(CMGuard *guard)
{
    if (guard)
        atomic_store_explicit(&guard->stamp, 0, memory_order_seq_cst);
}

bool cm_get(CMap *map, size_t key, size_t *out)
{
    if (!key)
        return false;
    CMGuard *guard = cm_pin(map);
    if (guard) {
        const bool hit = cm_lookup(guard, key, out);
        cm_unpin(guard);
        return hit;
    }
    /* Saturation must never become a spurious miss. */
    Shard *s = select_shard(map, key);
    checked(pthread_mutex_lock(&s->lock));
    Generation *g = atomic_load_explicit(&s->root, memory_order_seq_cst);
    HOOK(1, key);
    const bool hit = read_slot(g, key, out, true);
    checked(pthread_mutex_unlock(&s->lock));
    return hit;
}

/* Only a writer holding this shard's lock uses seek. No other writer
   can change a slot or publish a root until the caller releases it. */
static Cell *seek(Generation *g, size_t k)
{
    const size_t cap = g->cap;
    size_t i = k % cap;
    for (;;) {
        const size_t key = atomic_load_explicit(&g->slots[i].key, memory_order_relaxed);
        if (key == 0 || key == k)
            return &g->slots[i];
        if (++i == cap)
            i = 0;
    }
}

static void build_entry(Generation *g, size_t k, size_t v)
{
    Cell *slot = seek(g, k);
    atomic_store_explicit(&slot->value, v, memory_order_relaxed);
    atomic_store_explicit(&slot->key, k, memory_order_relaxed);
}

static bool grow(Shard *s, Generation *old, size_t key, size_t value)
{
    const size_t maxcap = (SIZE_MAX - sizeof(Generation)) / sizeof(Cell);
    if (old && old->cap > (maxcap - 1) / 2)
        return false;
    const size_t cap = old ? old->cap * 2 + 1 : 15;
    Generation *next = malloc(sizeof(Generation) + cap * sizeof(Cell));
    if (!next)
        return false;
    next->cap = cap;
    next->older = old;
    next->retired = 0;
    for (size_t i = 0; i < cap; ++i) {
        atomic_init(&next->slots[i].key, 0);
        atomic_init(&next->slots[i].value, 0);
    }
    if (old) {
        for (size_t i = 0; i < old->cap; ++i) {
            const size_t k = atomic_load_explicit(&old->slots[i].key, memory_order_relaxed);
            if (k) {
                const size_t v = atomic_load_explicit(&old->slots[i].value, memory_order_relaxed);
                build_entry(next, k, v);
            }
        }
    }
    build_entry(next, key, value);
    HOOK(3, key);
    atomic_store_explicit(&s->root, next, memory_order_seq_cst);
    HOOK(5, key);
    if (old) {
        /* Publish before advancing the clock. The shard lock prevents
           collection of this chain until its timestamp is installed. */
        old->retired = atomic_fetch_add_explicit(&s->owner->clock, 1, memory_order_seq_cst);
        HOOK(8, old->retired);
    }
    ++s->used;
    return true;
}

static bool put_locked(Shard *s, size_t key, size_t value)
{
    if (!key)
        return false;
    Generation *g = atomic_load_explicit(&s->root, memory_order_relaxed);
    if (!g)
        return grow(s, NULL, key, value);
    Cell *slot = seek(g, key);
    if (atomic_load_explicit(&slot->key, memory_order_relaxed) == key) {
        atomic_store_explicit(&slot->value, value, memory_order_seq_cst);
        return true;
    }
    if (s->used >= g->cap / 2)
        return grow(s, g, key, value);
    /* The value is private until the key is published. */
    atomic_store_explicit(&slot->value, value, memory_order_relaxed);
    HOOK(2, key);
    atomic_store_explicit(&slot->key, key, memory_order_seq_cst);
    ++s->used;
    return true;
}

bool cm_put(CMap *map, size_t key, size_t value)
{
    Shard *s = select_shard(map, key);
    checked(pthread_mutex_lock(&s->lock));
    const bool ok = put_locked(s, key, value);
    checked(pthread_mutex_unlock(&s->lock));
    return ok;
}

/* Destruction still requires exclusive ownership. */
static size_t release_chain(Generation *g)
{
    size_t freed = 0;
    while (g) {
        Generation *older = g->older;
        free(g);
        ++freed;
        g = older;
    }
    return freed;
}

/* The scan is deliberately per shard, after taking the lock. No table
   may be added to this candidate chain after any sample is taken. */
static size_t scan(CMap *map)
{
    size_t low = SIZE_MAX;
    for (size_t i = 0; i < CM_GUARDS; ++i) {
        const size_t stamp = atomic_load_explicit(&map->guards[i].stamp, memory_order_seq_cst);
        HOOK(10, i);
        if (stamp != 0 && stamp < low)
            low = stamp;
    }
    return low;
}

size_t cm_collect(CMap *map)
{
    size_t freed = 0;
    if (!map)
        return 0;
    for (size_t i = 0; i < map->count; ++i) {
        Shard *s = &map->shards[i];
        checked(pthread_mutex_lock(&s->lock));
        Generation *root = atomic_load_explicit(&s->root, memory_order_relaxed);
        if (root && root->older) {
            const size_t low = scan(map);
            Generation **link = &root->older;
            while (*link) {
                Generation *g = *link;
                if (g->retired < low) {
                    *link = g->older;
                    HOOK(9, g->retired);
                    free(g);
                    ++freed;
                } else {
                    link = &g->older;
                }
            }
        }
        checked(pthread_mutex_unlock(&s->lock));
    }
    return freed;
}

void cm_destroy(CMap *map)
{
    if (!map)
        return;
    for (size_t i = map->count; i; --i) {
        Shard *s = &map->shards[i-1];
        release_chain(atomic_load_explicit(&s->root, memory_order_relaxed));
        checked(pthread_mutex_destroy(&s->lock));
    }
    free(map);
}

/* Preserve M12's group locking between batch callers. Scalar readers
   can observe the sequence of individual commits within a group. */
static inline void apply_one(Shard *s, const CMRequest *req, CMResult *res)
{
    size_t word = req->value;
    const bool ok = req->put ? put_locked(s, req->key, word)
        : read_slot(atomic_load_explicit(&s->root, memory_order_relaxed), req->key, &word, false);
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
            apply_one(s, req + i, res + i);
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
            apply_one(s, req + i, res + i);
            i = next[i];
        } while (i != CM_BATCH_MAX);
        checked(pthread_mutex_unlock(&s->lock));
    }
    return true;
}
