#include <stdint.h>

struct cl_state {
    uint64_t cursor;
    uint64_t ok;
    uint64_t *codes;
    uint64_t *used;
};

static inline void cl_check_code(struct cl_state *s) {
    if (s->codes[s->cursor] < 3ULL) {
        if (s->used[s->codes[s->cursor]] == 0ULL) {
            s->used[s->codes[s->cursor]] = 1ULL;
        } else {
            s->ok = 0ULL;
        }
    } else {
        s->ok = 0ULL;
    }
}

static inline void cl_policy(struct cl_state *s) {
    s->ok = 1ULL;
    while (s->cursor != 0ULL) {
        s->cursor = (s->cursor - 1ULL);
        cl_check_code(s);
    }
}
