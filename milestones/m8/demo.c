/* Run with runtime/tracking.c for deterministic failure injection. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef struct { size_t *keys, *values, cap; } Table;
extern bool table_put(Table *, size_t, size_t);
extern bool table_get(Table *, size_t, size_t *);
extern bool table_destroy(Table *);
extern void cl_fail_at(size_t);
extern size_t cl_generation(const size_t *);
extern size_t cl_allocations(void), cl_releases(void), cl_live(void);

#define CHECK(x) do { if (!(x)) { fprintf(stderr, "check failed at line %d\n", __LINE__); return 1; } } while (0)

int main(void)
{
    Table t = {0};
    size_t keys[64], values[64], out = SIZE_MAX;
    CHECK(table_put(&t, 1, 9) && t.cap == 64);
    size_t left = cl_generation(t.keys), right = cl_generation(t.values);
    CHECK(left && right && left != right);
    memcpy(keys, t.keys, sizeof keys);
    memcpy(values, t.values, sizeof values);
    printf("insert 1 -> 9   cap=%zu   blocks=%zu,%zu\n", t.cap, left, right);

    /* 1 and 65 share a bucket. Its only slot is full. */
    const size_t failures[] = {1, 2, 2};
    for (size_t j = 0; j < sizeof failures / sizeof failures[0]; ++j) {
        size_t na = cl_allocations(), nr = cl_releases();
        cl_fail_at(failures[j]);
        CHECK(!table_put(&t, 65, 42));
        CHECK(t.cap == 64 && cl_generation(t.keys) == left && cl_generation(t.values) == right);
        CHECK(!memcmp(keys, t.keys, sizeof keys) && !memcmp(values, t.values, sizeof values));
        CHECK(cl_live() == 2 && cl_allocations()-na == failures[j]-1 && cl_releases()-nr == failures[j]-1);
        CHECK(table_get(&t, 1, &out) && out == 9);
        CHECK(!table_get(&t, 65, &out) && out == 9);
        printf("deny attempt %zu  cap=%zu   blocks=%zu,%zu   allocated=%zu freed=%zu   all words unchanged\n",
               failures[j], t.cap, left, right, cl_allocations()-na, cl_releases()-nr);
    }
    CHECK(table_put(&t, 65, 42) && t.cap == 128 && cl_live() == 2);
    CHECK(table_get(&t, 1, &out) && out == 9 && table_get(&t, 65, &out) && out == 42);
    printf("retry 65 -> 42  cap=%zu  blocks=%zu,%zu   both keys readable\n",
           t.cap, cl_generation(t.keys), cl_generation(t.values));
    CHECK(table_destroy(&t) && !t.keys && !t.values && !t.cap && !cl_live());
    printf("destroy         allocated=%zu freed=%zu live=%zu\n", cl_allocations(), cl_releases(), cl_live());
    return 0;
}
