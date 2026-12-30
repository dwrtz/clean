#include <stdint.h>
uint64_t cl_legacy(uint64_t ready) {
    return ready == 0ULL ? 0ULL : (ready <= 64ULL ? (ready >= 7ULL ? (ready >= 8ULL ? (ready >= 9ULL ? 4ULL : 3ULL) : 2ULL) : 1ULL) : 0ULL);
}
