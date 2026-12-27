/* One process per object pair and workload. stdin: width owners batches nonce.
   Width 0 requests repeated in-place updates to one 256-word buffer. */
#define _GNU_SOURCE
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <sched.h>

typedef struct { size_t *bins; size_t width; } Counters;
extern size_t *cl_alloc(size_t);
extern bool bump(Counters *, size_t);
extern bool destroy(Counters *);

#define CHECK(c) do { if (!(c)) { fprintf(stderr, "timing check %d failed\n", __LINE__); exit(1); } } while (0)
_Static_assert(sizeof(size_t) == 8, "expected 64-bit words");

static uint64_t now(void)
{
    struct timespec ts;
    CHECK(clock_gettime(CLOCK_MONOTONIC_RAW, &ts) == 0);
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + ts.tv_nsec;
}

static size_t pattern(size_t seed, size_t k, size_t j)
{
    return (seed + 131071 * k + 65537 * j) & UINT32_MAX;
}

static uint64_t growth(size_t width, size_t owners, size_t batches, size_t seed)
{
    Counters *items = calloc(owners, sizeof(*items));
    CHECK(items);
    uint64_t elapsed = 0;
    for (size_t z = 0; z < batches; ++z) {
        for (size_t k = 0; k < owners; ++k) {
            items[k] = (Counters){cl_alloc(width), width};
            CHECK(items[k].bins);
            for (size_t j = 0; j < width; ++j)
                items[k].bins[j] = pattern(seed + z, k, j);
        }
        size_t successes = 0;
        uint64_t begin = now();
        for (size_t k = 0; k < owners; ++k)
            successes += bump(&items[k], width);
        elapsed += now() - begin;
        CHECK(successes == owners);
        for (size_t k = 0; k < owners; ++k) {
            CHECK(items[k].width == width + 1 && items[k].bins);
            CHECK(items[k].bins[width] == 1);
            for (size_t j = 0; j < width; ++j)
                CHECK(items[k].bins[j] == pattern(seed + z, k, j));
            CHECK(destroy(&items[k]) && !items[k].bins && !items[k].width);
        }
    }
    free(items);
    return elapsed;
}

static uint64_t in_place(size_t calls, size_t seed)
{
    CHECK(calls % 256 == 0);
    Counters c = {cl_alloc(256), 256};
    CHECK(c.bins);
    for (size_t j = 0; j < 256; ++j)
        c.bins[j] = pattern(seed, 0, j);
    size_t successes = 0;
    uint64_t begin = now();
    for (size_t j = 0; j < calls; ++j)
        successes += bump(&c, (seed + j) & 255);
    uint64_t elapsed = now() - begin;
    CHECK(successes == calls && c.width == 256 && c.bins);
    for (size_t j = 0; j < 256; ++j)
        CHECK(c.bins[j] == pattern(seed, 0, j) + calls/256);
    CHECK(destroy(&c) && !c.bins && !c.width);
    return elapsed;
}

int main(void)
{
    size_t n, count, batches, seed;
    while (scanf("%zu%zu%zu%zu", &n, &count, &batches, &seed) == 4) {
        CHECK(count > 0 && count <= (1u << 24) && n <= 65536 && batches > 0 && batches <= 128);
        CHECK(n ? n * count <= (1u << 20) : batches == 1);
        int cpu = sched_getcpu();
        uint64_t ns = n ? growth(n, count, batches, seed) : in_place(count, seed);
        CHECK(cpu >= 0 && cpu == sched_getcpu() && ns > 0);
        printf("%d %zu %zu %lu\n", cpu, seed, count * batches, (unsigned long)ns);
        CHECK(fflush(stdout) == 0);
    }
    CHECK(feof(stdin));
    return 0;
}
