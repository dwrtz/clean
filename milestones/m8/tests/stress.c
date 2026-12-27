/* Stateful Table tests. Lookup expectations come from a flat insertion log,
   independent of the implementation's probe sequence. Separate snapshots
   track every physical slot, including nonzero values behind vacant keys. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { size_t *keys, *values; size_t cap; } Table;
bool table_put(Table *, size_t, size_t);
bool table_get(Table *, size_t, size_t *);
bool table_destroy(Table *);

#ifdef TRACK
void cl_reset(void);
void cl_fail_at(size_t);
size_t cl_attempts(void);
size_t cl_allocations(void);
size_t cl_releases(void);
size_t cl_live(void);
size_t cl_copies(void);
size_t cl_words(const size_t *);
size_t cl_generation(const size_t *);
#endif

enum { OWNERS=4, LANES=64, ROWS=64, LIMIT=LANES*ROWS, STEPS=30000, SEED=0x1ac87 };
static const size_t lo = 0xa7ff19170311befeUL, hi = 0xe3a5c61afd89426eUL;
typedef struct { size_t key, value, slot; } Entry;
typedef struct {
    Entry log[LIMIT];
    size_t used, rank[LANES];
    size_t cap, keys[LIMIT], values[LIMIT];
    uintptr_t address[2];
    size_t generation[2];
} Model;
static struct { size_t before; Table table; size_t after; } boxes[OWNERS];
static Model models[OWNERS];
static bool used[OWNERS];
static size_t calls, inserts, updates, hits, misses, bad_keys, destroys, growths;
static size_t collisions, max_chain, reused, peak, sentinels;
static size_t attempts, issued, released, copies, denied[2];

#define CHECK(e) do { if (!(e)) { \
    fprintf(stderr, "line %d after %zu calls: %s\n", __LINE__, calls, #e); \
    exit(EXIT_FAILURE); } } while (0)

static size_t next_word(void)
{
    static uint64_t x = SEED;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return x;
}

static Entry *find(Model *m, size_t key)
{
    for (size_t i=0; i<m->used; ++i)
        if (m->log[i].key == key) return m->log+i;
    return NULL;
}

/* Also check every other table after every operation. Neither addresses nor
   identities can change on a denial, including denial of the second block. */
static void verify(void)
{
    ++calls;
    uintptr_t seen[2*OWNERS];
    size_t live = 0;
    for (size_t i=0; i<OWNERS; ++i) {
        const Model *m = models+i;
        const Table *t = &boxes[i].table;
        CHECK(boxes[i].before == lo && boxes[i].after == hi && t->cap == m->cap);
        const size_t *blocks[2] = {t->keys, t->values};
        for (size_t j=0; j<2; ++j) {
            const size_t *p = blocks[j];
            CHECK((uintptr_t)p == m->address[j] && (p != NULL) == (m->cap != 0));
#ifdef TRACK
            CHECK(cl_generation(p) == m->generation[j] && cl_words(p) == m->cap);
#endif
            if (!p) continue;
            for (size_t k=0; k<live; ++k) CHECK(seen[k] != (uintptr_t)p);
            seen[live++] = (uintptr_t)p;
            CHECK(!memcmp(p, j ? m->values : m->keys, m->cap*sizeof(*p)));
        }
    }
    if (live > peak) peak = live;
    CHECK(issued == released + live);
#ifdef TRACK
    CHECK(cl_attempts() == attempts && cl_allocations() == issued);
    CHECK(cl_releases() == released && cl_live() == live && cl_copies() == copies);
#endif
}

static void drop(size_t i)
{
    CHECK(table_destroy(&boxes[i].table));
    if (models[i].cap) released += 2;
    memset(models+i, 0, sizeof(Model));
    ++destroys;
    verify();
}

static void get(size_t i, size_t key)
{
    const Entry *e = find(models+i, key);
    size_t out[] = {lo, next_word(), hi, lo}, want[4];
    memcpy(want, out, sizeof want);
    if (e) {
        want[1] = e->value;
        ++hits;
    } else ++misses;
    CHECK(table_get(&boxes[i].table, key, out+1) == (e != NULL));
    CHECK(!memcmp(out, want, sizeof want));
    verify();
}

static void put(size_t i, size_t key, size_t value)
{
    Table *t = &boxes[i].table;
    Model *m = models+i;
    if (!key) {
        CHECK(!table_put(t, 0, value));
        ++bad_keys;
        verify();
        return;
    }
    Entry *e = find(m, key);
    size_t lane = key & (LANES-1);
    size_t rank = m->rank[lane];
    size_t old = m->cap;
    bool grow = !e && rank == old/LANES;
    CHECK(e || rank < ROWS);
#ifdef TRACK
    if (grow) {
        for (size_t ordinal=1; ordinal<=2; ++ordinal) {
            cl_fail_at(ordinal);
            CHECK(!table_put(t, key, value));
            ++denied[ordinal-1];
            attempts += ordinal;
            /* The second denial must cancel exactly one new block. */
            issued += ordinal-1;
            released += ordinal-1;
            verify();
        }
    }
#endif
    CHECK(table_put(t, key, value));
    if (grow) {
        size_t rows = 1;
        while (rows <= rank) rows *= 2;
        m->cap = LANES*rows;
        CHECK(m->cap <= LIMIT);
        /* Old addresses were captured as integers before any release. */
        uintptr_t a = (uintptr_t)t->keys, b = (uintptr_t)t->values;
        for (size_t j=0; j<2; ++j) CHECK(a != m->address[j] && b != m->address[j]);
        m->address[0] = a;
        m->address[1] = b;
        m->generation[0] = ++issued;
        m->generation[1] = ++issued;
        attempts += 2;
        if (old) {
            released += 2;
            copies += 2;
        } else {
            if (used[i]) ++reused;
            used[i] = true;
        }
        ++growths;
    }
    if (e) {
        ++updates;
    } else {
        CHECK(m->used < LIMIT);
        e = &m->log[m->used++];
        e->key = key;
        e->slot = rank*LANES + lane;
        CHECK(e->slot < m->cap && !m->keys[e->slot]);
        m->keys[e->slot] = key;
        ++m->rank[lane];
        if (rank) ++collisions;
        if (rank+1 > max_chain) max_chain = rank+1;
        ++inserts;
    }
    e->value = m->values[e->slot] = value;
    verify();
    /* New unused slots have first been checked for zero initialization.
       Now exercise the more general invariant permitting arbitrary values. */
    if (grow) {
        for (size_t j=old; j<m->cap; ++j) {
            if (!m->keys[j]) {
                m->values[j] = t->values[j] = (hi ^ j ^ i) | 1;
                ++sentinels;
            }
        }
    }
}

int main(void)
{
#ifdef TRACK
    cl_reset();
#endif
    for (size_t i=0; i<OWNERS; ++i) {
        boxes[i].before = lo;
        boxes[i].after = hi;
    }
    for (size_t i=0; i<OWNERS; ++i) {
        get(i, 0);
        get(i, SIZE_MAX);
        put(i, 0, SIZE_MAX);
        /* Saturate one lane, including the first and last physical slots. */
        for (size_t j=0; j<ROWS; ++j) {
            size_t key = i%2 ? SIZE_MAX-j*LANES : (j+1)*LANES;
            put(i, key, j ? next_word() : SIZE_MAX);
        }
        get(i, i%2 ? SIZE_MAX-ROWS*LANES : (ROWS+1)*LANES);
        for (size_t j=0; j<ROWS; ++j) {
            size_t key = models[i].log[j].key;
            get(i, key);
            put(i, key, j ? 0 : ((size_t)1 << 63));
            get(i, key);
        }
        put(i, 0, 1);
    }
    for (size_t i=0; i<OWNERS; ++i) {
        drop(i);
        drop(i);
        for (size_t k=1; k<=LANES; ++k) put(i, k, 0);
        put(i, SIZE_MAX, SIZE_MAX);
    }
    for (size_t j=0; j<STEPS; ++j) {
        size_t i = next_word()%OWNERS;
        Model *m = models+i;
        size_t op = next_word()%100;
        if (op < 2) {
            drop(i);
            continue;
        }
        /* Random, high-bit and collider keys, plus intentional hits. */
        size_t key = next_word();
        switch (next_word()%8) {
        case 0: key = 0; break;
        case 1: key = (key%32+1)*LANES; break;
        case 2: key = SIZE_MAX-(key%32)*LANES; break;
        case 3: case 4: if (m->used) key = m->log[key%m->used].key; break;
        default: break;
        }
        if (op < 55 && m->rank[key & (LANES-1)] < ROWS) put(i, key, next_word());
        else get(i, key);
    }
    for (size_t i=0; i<OWNERS; ++i) {
        for (size_t k=0; k<models[i].used; ++k) get(i, models[i].log[k].key);
        drop(i);
        drop(i);
    }
    CHECK(issued == released && peak == 2*OWNERS && reused >= OWNERS);
    CHECK(max_chain == ROWS && sentinels && hits && misses && updates && bad_keys);
    CHECK(calls == inserts+updates+bad_keys+hits+misses+destroys+denied[0]+denied[1]);
#ifdef TRACK
    CHECK(denied[0] == growths && denied[1] == growths);
#endif
    printf("{\"seed\":%u,\"calls\":%zu,\"growths\":%zu,\"inserts\":%zu,\"updates\":%zu,"
           "\"rejected_zero_puts\":%zu,\"hits\":%zu,\"misses\":%zu,\"destroys\":%zu,"
           "\"collisions\":%zu,\"max_chain\":%zu,\"vacant_sentinels\":%zu,"
           "\"reused\":%zu,\"peak_owned_blocks\":%zu,\"live_after_teardown\":%zu",
           (unsigned)SEED,calls,growths,inserts,updates,bad_keys,hits,misses,destroys,
           collisions,max_chain,sentinels,reused,peak,issued-released);
#ifdef TRACK
    printf(",\"tracking\":{\"denied_first\":%zu,\"denied_second\":%zu,\"attempts\":%zu,"
           "\"allocations\":%zu,\"releases\":%zu,\"copies\":%zu,\"live\":%zu}",
           denied[0],denied[1],cl_attempts(),cl_allocations(),cl_releases(),cl_copies(),cl_live());
#endif
    puts("}");
    return 0;
}
