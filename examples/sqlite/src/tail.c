#include <stdint.h>

uint64_t cl_step(uint64_t prev, uint64_t b) {
    return prev == 0ULL ? 1ULL :
        (b < 128ULL ? 1ULL : (b < 192ULL ? 0ULL : 1ULL));
}

uint64_t cl_skip(uint64_t high, uint64_t cont, uint64_t carry) {
    return cont & ((high + high) | carry);
}
