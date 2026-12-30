#include <stdint.h>
uint64_t cl_release(uint64_t v0, uint64_t v1) { return ((v1 == 0ULL) ? v0 : ((v0 > 0ULL) ? (v0 - 1ULL) : 0ULL)); }
uint64_t cl_left(uint64_t v0, uint64_t v1) { return ((v1 <= v0) ? (v0 - v1) : 0ULL); }
