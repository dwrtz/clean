#include <stdint.h>

uint64_t cl_promote(uint64_t wall, uint64_t cpu, uint64_t worst, uint64_t wins) {
    return wall >= 10200ULL ?
        (cpu >= 10000ULL ?
            (worst >= 8500ULL ? (wins >= 53ULL ? 1ULL : 0ULL) : 0ULL)
        : 0ULL) : 0ULL;
}
