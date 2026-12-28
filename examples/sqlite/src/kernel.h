/* Input is an exact byte span. No padding or UTF-8 validity required. */
#include "lanes.h"
#include "Tail/checked.c"

static int clean_length(const unsigned char *z, int n) {
    uint64_t carry = 0;
    unsigned total = 0;
    CL_HINT
    while (n >= CL_WIDTH) {
        struct cl_masks m = cl_load(z);
        if (m.nul) break;
        uint64_t skip = cl_skip(m.high, m.cont, carry);
        carry = m.high >> (CL_WIDTH - 1);
        total += CL_WIDTH - __builtin_popcountll(skip);
        z += CL_WIDTH;
        n -= CL_WIDTH;
    }
#if CL_WIDTH == 64
    if (n > 0 && n < 64) {
        uint64_t live = (1ULL << n) - 1;
        struct cl_masks m = cl_load_tail(z, live);
        if (!m.nul) {
            uint64_t skip = cl_skip(m.high, m.cont, carry);
            total += n - __builtin_popcountll(skip);
            return (int)total;
        }
    }
#endif
    while (n > 0 && *z) {
        total += (unsigned)cl_step(carry, *z);
        carry = *z >> 7;
        ++z;
        --n;
    }
    return (int)total;
}
