#include <stdint.h>

uint64_t cl_ge(uint64_t x, uint64_t threshold) {
    return x >= threshold ? 1ULL : 0ULL;
}

uint64_t cl_decimal(uint64_t x, uint64_t byte) {
    return x * 10ULL + (byte - 48ULL);
}
