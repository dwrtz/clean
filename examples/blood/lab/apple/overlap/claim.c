#include <stdint.h>

uint64_t cl_lanes(uint64_t online) {
    return online == 0ULL ? 1ULL : (online > 4ULL ? 4ULL : online);
}

uint64_t cl_claim(uint64_t ready, uint64_t active) {
    return active < 4ULL ? (ready <= 64ULL ? (ready == 0ULL ? 0ULL :
        (ready <= 4ULL - active ? 1ULL :
        (ready >= 7ULL - active ? 4ULL : ready - (3ULL - active)))) : 0ULL) : 0ULL;
}
