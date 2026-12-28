#include <stdint.h>

uint64_t cl_service(uint64_t a, uint64_t b) {
    return a == 48ULL ? (b - 48ULL < 10ULL ? 1ULL : 0ULL) :
        (a == 49ULL ? (b - 48ULL < 6ULL ? 1ULL : 0ULL) : 0ULL);
}

uint64_t cl_ms(uint64_t a, uint64_t b, uint64_t c) {
    return a - 56ULL < 2ULL ?
        (b - 48ULL < 10ULL ? (c - 48ULL < 10ULL ? 1ULL : 0ULL) : 0ULL) : 0ULL;
}
