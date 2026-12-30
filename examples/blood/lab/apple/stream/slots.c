#include <stdint.h>

uint64_t cl_room(uint64_t used, uint64_t batch) {
    return used <= 64ULL ?
        (batch >= 1ULL ? (batch <= 4ULL ?
            (batch <= 64ULL - used ? 1ULL : 0ULL) : 0ULL) : 0ULL) : 0ULL;
}

uint64_t cl_slot(uint64_t head, uint64_t offset) {
    return head < 64ULL ? (offset < 64ULL ?
        (head + offset >= 64ULL ? head + offset - 64ULL : head + offset)
        : 64ULL) : 64ULL;
}
