#include <stdint.h>
uint64_t cl_room(uint64_t v0, uint64_t v1) { return ((v0 <= 64ULL) ? ((v1 >= 1ULL) ? ((v1 <= 4ULL) ? ((v1 <= (64ULL - v0)) ? 1ULL : 0ULL) : 0ULL) : 0ULL) : 0ULL); }
uint64_t cl_slot(uint64_t v0, uint64_t v1) { return ((v0 < 64ULL) ? ((v1 < 64ULL) ? (((v0 + v1) >= 64ULL) ? ((v0 + v1) - 64ULL) : (v0 + v1)) : 64ULL) : 64ULL); }
