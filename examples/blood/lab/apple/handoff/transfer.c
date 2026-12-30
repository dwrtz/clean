#include <stdint.h>

uint64_t cl_release(uint64_t active, uint64_t returning) {
    return returning == 0ULL ? active : (active > 0ULL ? active - 1ULL : 0ULL);
}

uint64_t cl_left(uint64_t ready, uint64_t taken) {
    return taken <= ready ? ready - taken : 0ULL;
}
