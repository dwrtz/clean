/* External calls into the recorded object. Build this translation unit without LTO. */
#define _GNU_SOURCE
#include <inttypes.h>
#include <sched.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct { size_t *keys, *values; size_t cap; } Table;
extern bool table_put(Table *, size_t, size_t);
extern bool table_get(Table *, size_t, size_t *);
extern bool table_destroy(Table *);

_Static_assert(sizeof(size_t) == 8 && sizeof(Table) == 24, "LP64 layout");
#define CHECK(e) do { if (!(e)) { fprintf(stderr, "timing.c line %d: %s\n", __LINE__, #e); exit(1); } } while (0)
enum { HIT, MISS, UPDATE, BUILD, TRACE = 1024, LANES = 64, MAX_CAP = 4096 };
static size_t key[TRACE], word[TRACE], query[TRACE], payload[TRACE];
static size_t expected_keys[MAX_CAP], expected_words[MAX_CAP], positions[TRACE];
static const size_t marker = UINT64_C(0x72f3da185712ab81);
static uint64_t now(void)
{
    struct timespec ts;
    CHECK(clock_gettime(CLOCK_MONOTONIC_RAW, &ts) == 0);
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + ts.tv_nsec;
}

static uint64_t rnd(uint64_t *state)
{
    uint64_t x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return *state = x;
}

/* Populate equally deep lanes. Distinct high bits identify each key.
   The clock never includes trace shuffling or reference calculations. */
static size_t prepare(size_t n, size_t lanes, size_t op, uint64_t seed)
{
    const size_t first = seed % LANES;
    const size_t stride = (rnd(&seed) % LANES) | 1;
    memset(expected_keys, 0, sizeof expected_keys);
    memset(expected_words, 0, sizeof expected_words);
    for (size_t j=0; j<n; ++j) {
        size_t lane = (first + stride * (j % lanes)) % LANES;
        size_t pos = LANES * (j / lanes) + lane;
        CHECK(pos < MAX_CAP && expected_keys[pos] == 0);
        positions[j] = pos;
        key[j] = expected_keys[pos] = ((j+1) * LANES) + lane;
        word[j] = expected_words[pos] = rnd(&seed);
    }
    size_t perm[TRACE], sum = 0;
    for (size_t j=0; j<TRACE; ++j) perm[j] = j % n;
    for (size_t i=TRACE; i>1; --i) {
        size_t k = rnd(&seed) % i;
        size_t saved = perm[i-1];
        perm[i-1] = perm[k];
        perm[k] = saved;
    }
    for (size_t j=0; j<TRACE; ++j) {
        size_t k = perm[j];
        query[j] = key[k] + (op == MISS ? (size_t)1 << 32 : 0);
        payload[j] = ~word[k];
        sum += op == MISS ? marker : word[k];
    }
    return sum;
}

static void verify_destroy(Table *t, size_t cap)
{
    CHECK(t->cap == cap && t->keys && t->values && t->keys != t->values);
    CHECK(!memcmp(t->keys, expected_keys, cap*sizeof(size_t)));
    CHECK(!memcmp(t->values, expected_words, cap*sizeof(size_t)));
    CHECK(table_destroy(t) && !t->cap && !t->keys && !t->values);
}

static uint64_t hot(size_t op, size_t n, size_t cap, size_t reps, size_t expected)
{
    Table t = {0};
    for (size_t j=0; j<n; ++j) CHECK(table_put(&t,key[j],word[j]));
    CHECK(t.cap == cap);
    uintptr_t before_keys = (uintptr_t)t.keys, before_values = (uintptr_t)t.values;
    size_t ok = 0, sum = 0, out = marker;
    uint64_t elapsed;
    if (op == UPDATE) {
        uint64_t start = now();
        for (size_t i=0; i<reps; ++i)
            for (size_t j=0; j<TRACE; ++j)
                ok += table_put(&t,query[j],payload[j] ^ i);
        elapsed = now()-start;
        CHECK(ok == reps*TRACE);
        for (size_t j=0; j<n; ++j)
            expected_words[positions[j]] = ~word[j] ^ (reps-1);
    } else {
        uint64_t start = now();
        for (size_t i=0; i<reps; ++i)
            for (size_t j=0; j<TRACE; ++j) {
                ok += table_get(&t,query[j],&out);
                sum += out;
            }
        elapsed = now()-start;
        CHECK(ok == (op == HIT ? reps*TRACE : 0));
        CHECK(sum == reps*expected);
        if (op == MISS) CHECK(out == marker);
    }
    CHECK((uintptr_t)t.keys == before_keys && (uintptr_t)t.values == before_values);
    verify_destroy(&t,cap);
    return elapsed;
}

static uint64_t build(size_t n, size_t cap, size_t batch, size_t reps)
{
    Table *tables = calloc(batch,sizeof(*tables));
    CHECK(tables);
    uint64_t elapsed = 0;
    for (size_t i=0; i<reps; ++i) {
        size_t ok = 0;
        uint64_t start = now();
        for (size_t k=0; k<batch; ++k)
            for (size_t j=0; j<n; ++j)
                ok += table_put(tables+k,key[j],word[j]);
        elapsed += now()-start;
        CHECK(ok == batch*n);
        for (size_t k=0; k<batch; ++k) verify_destroy(tables+k,cap);
    }
    free(tables);
    return elapsed;
}

int main(void)
{
    size_t op,n,lanes,batch,reps,seed;
    while (scanf("%zu%zu%zu%zu%zu%zu",&op,&n,&lanes,&batch,&reps,&seed) == 6) {
        CHECK(n && n <= TRACE && TRACE%n == 0 && lanes && lanes <= LANES && n%lanes == 0);
        size_t cap = n / lanes * LANES;
        CHECK(cap <= MAX_CAP && op <= BUILD && seed && batch && batch <= 1024);
        CHECK(reps && reps <= (1u << 20) && (op == BUILD || batch == 1));
        int cpu = sched_getcpu();
        size_t expected = prepare(n,lanes,op,seed);
        uint64_t dt = op == BUILD ? build(n,cap,batch,reps) : hot(op,n,cap,reps,expected);
        size_t calls = reps * (op == BUILD ? batch*n : TRACE);
        CHECK(dt > 0);
        printf("%zu %zu %" PRIu64 " %d %d\n",seed,calls,dt,cpu,sched_getcpu());
        CHECK(fflush(stdout) == 0);
    }
    CHECK(feof(stdin));
    return 0;
}
