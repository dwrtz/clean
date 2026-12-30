#include <stdint.h>
uint64_t cl_lanes(uint64_t v0) { return ((v0 == 0ULL) ? 1ULL : ((v0 > 4ULL) ? 4ULL : v0)); }
uint64_t cl_claim(uint64_t v0, uint64_t v1) { return ((v1 < 4ULL) ? ((v0 <= 64ULL) ? ((v0 == 0ULL) ? 0ULL : ((v0 <= (4ULL - v1)) ? 1ULL : ((v0 >= (7ULL - v1)) ? 4ULL : (v0 - (3ULL - v1))))) : 0ULL) : 0ULL); }
