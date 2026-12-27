#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

size_t lower_bound(const size_t *keys, size_t n, size_t x);

static uint64_t now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) abort();
    return (uint64_t)t.tv_sec * 1000000000u + t.tv_nsec;
}

enum { Q = 32768 };
static size_t queries[Q], keys[4096];

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    const size_t count = strtoull(argv[1], NULL, 10);
    const size_t n = strtoull(argv[2], NULL, 10);
    if (!count || count % Q || !n || n > 4096 || n % 2) return 2;
    for (size_t i = 0; i < n; ++i) keys[i] = i - i % 2;
    uint32_t x = 6101;
    size_t sum = 0, expected = 0;
    for (size_t i = 0; i < Q; ++i) {
        x ^= x << 13;
        x ^= x >> 17;
        x ^= x << 5;
        queries[i] = x % (n + 1);
        size_t index = queries[i] + queries[i] % 2;
        if (lower_bound(keys, n, queries[i]) != index) return 1;
        expected += index;
    }
    uint64_t start = now();
    for (size_t i = 0; i < count; ++i)
        sum += lower_bound(keys, n, queries[i % Q]);
    uint64_t elapsed = now() - start;
    if (sum != (count / Q) * expected || !elapsed) return 1;
    printf("%" PRIu64 "\n", elapsed);
    return 0;
}
