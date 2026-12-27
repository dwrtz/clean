#include <stdint.h>

struct cl_state {
    uint64_t left;
    uint64_t value;
    uint64_t *data;
};

static inline void cl_one(struct cl_state *s) {
    s->left = (s->left - 1ULL);
    s->data[s->left] = s->value;
}

static inline void cl_fill(struct cl_state *s) {
    while (s->left != 0ULL) {
        cl_one(s);
    }
}

static inline void cl_sample(struct cl_state *s) {
    if (s->left == 0ULL) {
        s->value = 0ULL;
    } else {
        s->value = s->data[(s->left - 1ULL)];
    }
}
