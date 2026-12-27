/* Demonstrate a wraparound cluster at both capacities. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef struct { size_t *keys, *values, cap, used; } Table;
extern bool table_put(Table *, size_t, size_t);
extern bool table_get(Table *, size_t, size_t *);
extern bool table_destroy(Table *);
extern void cl_fail_at(size_t);
extern size_t cl_generation(const size_t *);
extern size_t cl_allocations(void), cl_releases(void), cl_live(void), cl_attempts(void);

#define CHECK(x) do { if (!(x)) { fprintf(stderr, "check failed at line %d\n", __LINE__); return 1; } } while (0)

static size_t key(size_t j) { return 464 + 465*j; }

static void show_slots(const Table *t)
{
    printf("capacity %zu, used %zu, occupied slots", t->cap, t->used);
    for (size_t i = 0; i < t->cap; ++i)
        if (t->keys[i]) printf(" %zu", i);
    puts("");
}

int main(void)
{
    Table t = {0};
    size_t keys[15], values[15], out = SIZE_MAX;
    for (size_t j = 0; j < 7; ++j) {
        CHECK(table_put(&t, key(j), j));
        CHECK(t.cap == 15 && t.keys[(14+j)%15] == key(j));
    }
    show_slots(&t);
    size_t left = cl_generation(t.keys), right = cl_generation(t.values);
    CHECK(left && right && left != right);
    size_t calls = cl_attempts();
    CHECK(table_put(&t, key(0), 42) && t.used == 7);
    CHECK(table_get(&t, key(0), &out) && out == 42);
    CHECK(table_put(&t, key(0), 0) && cl_attempts() == calls);
    puts("two updates at the growth threshold, no allocation attempts");
    memcpy(keys, t.keys, sizeof keys);
    memcpy(values, t.values, sizeof values);
    const size_t failures[] = {1, 2, 2};
    for (size_t j = 0; j < sizeof failures / sizeof failures[0]; ++j) {
        size_t na = cl_allocations(), nr = cl_releases();
        cl_fail_at(failures[j]);
        CHECK(!table_put(&t, key(7), 7));
        CHECK(t.cap == 15 && t.used == 7 && cl_generation(t.keys) == left && cl_generation(t.values) == right);
        CHECK(!memcmp(keys, t.keys, sizeof keys) && !memcmp(values, t.values, sizeof values));
        CHECK(cl_live() == 2 && cl_allocations()-na == failures[j]-1 && cl_releases()-nr == failures[j]-1);
        for (size_t k = 0; k < 7; ++k)
            CHECK(table_get(&t, key(k), &out) && out == k);
        CHECK(!table_get(&t, key(7), &out) && out == 6);
        printf("deny request %zu, blocks %zu and %zu unchanged, allocated %zu freed %zu\n",
               failures[j], left, right, cl_allocations()-na, cl_releases()-nr);
    }
    CHECK(table_put(&t, key(7), 7) && t.cap == 31 && t.used == 8 && cl_live() == 2);
    show_slots(&t);
    for (size_t j = 0; j < 8; ++j)
        CHECK(table_get(&t, key(j), &out) && out == j);
    CHECK(!table_get(&t, key(8), &out) && out == 7);
    puts("retry succeeded, all eight mappings readable");
    CHECK(table_destroy(&t) && !t.keys && !t.values && !t.cap && !t.used && !cl_live());
    printf("destroy, allocated %zu freed %zu live %zu\n", cl_allocations(), cl_releases(), cl_live());
    return 0;
}
