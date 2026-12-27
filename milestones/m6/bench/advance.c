#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

size_t advance(size_t pos, size_t cap);

static uint64_t now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) abort();
    return (uint64_t)t.tv_sec * 1000000000u + t.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    const size_t n = strtoull(argv[1], NULL, 10);
    const size_t cap = strtoull(argv[2], NULL, 10);
    if (!n || !cap) return 2;
    size_t pos = cap - 1;
    uint64_t start = now();
    for (size_t i = 0; i < n; ++i) pos = advance(pos, cap);
    uint64_t elapsed = now() - start;
    if (pos != (n - 1) % cap || !elapsed) return 1;
    printf("%" PRIu64 "\n", elapsed);
    return 0;
}
