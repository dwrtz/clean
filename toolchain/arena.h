#ifndef CLEAN_ARENA_H
#define CLEAN_ARENA_H
#include <stdint.h>
#include <stddef.h>
#define CL_CAPACITY 512u

struct cl_record {
    uint64_t value;
    uint32_t x, y, z;
    uint16_t op;
    uint8_t condition, arity;
};
struct cl_arena {
    uint32_t used;
    struct cl_record nodes[CL_CAPACITY];
};

static inline void cl_reset(struct cl_arena *a) {
    a->used = 0u;
}

static inline uint32_t cl_store(struct cl_arena *a, struct cl_record n) {
    uint32_t i = a->used;
    if (i >= CL_CAPACITY || n.arity > 3u ||
        (n.arity >= 1u && n.x >= i) ||
        (n.arity >= 2u && n.y >= i) ||
        (n.arity >= 3u && n.z >= i)) return CL_CAPACITY;
    a->nodes[i] = n;
    a->used = i + 1u;
    return i;
}

static inline const struct cl_record *cl_get(const struct cl_arena *a, uint32_t i) {
    if (a->used > CL_CAPACITY || i >= a->used) return NULL;
    return &a->nodes[i];
}

typedef void (*cl_visit)(void *, const struct cl_record *, uint32_t);

static inline int cl_walk(const struct cl_arena *a, uint32_t i, uint32_t limit,
                          cl_visit visit, void *ctx) {
    if (i >= limit) return 0;
    const struct cl_record *n = cl_get(a, i);
    if (!n || n->arity > 3u) return 0;
    visit(ctx, n, 0u);
    if (n->arity >= 1u) {
        if (!cl_walk(a, n->x, i, visit, ctx)) return 0;
        visit(ctx, n, 1u);
    }
    if (n->arity >= 2u) {
        if (!cl_walk(a, n->y, i, visit, ctx)) return 0;
        visit(ctx, n, 2u);
    }
    if (n->arity >= 3u) {
        if (!cl_walk(a, n->z, i, visit, ctx)) return 0;
        visit(ctx, n, 3u);
    }
    return 1;
}

#define CL_WIDTH 64u
#define CL_ARGS 16u

struct cl_name { char text[CL_WIDTH]; };
struct cl_names {
    uint32_t used;
    struct cl_name items[CL_ARGS];
};

static inline int cl_put(struct cl_name *a, uint32_t i, char c) {
    if (i >= CL_WIDTH - 1u) return 0;
    a->text[i] = c;
    a->text[i + 1u] = 0;
    return 1;
}

static inline int cl_define(struct cl_names *a, struct cl_name n) {
    uint32_t i = a->used;
    if (i >= CL_ARGS) return 0;
    a->items[i] = n;
    a->used = i + 1u;
    return 1;
}

static inline const char *cl_lookup(const struct cl_names *a, uint32_t i) {
    if (a->used > CL_ARGS || i >= a->used) return NULL;
    return a->items[i].text;
}
#endif
