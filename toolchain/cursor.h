#ifndef CLEAN_CURSOR_H
#define CLEAN_CURSOR_H
#include <stddef.h>
#include <stdint.h>

#if SIZE_MAX != UINT64_MAX
#error CLean requires 64-bit size_t
#endif

struct cl_cursor {
    const unsigned char *data;
    size_t size, pos;
};

static inline unsigned cl_read(const struct cl_cursor *c, size_t ahead) {
    if (c->pos > c->size || ahead >= c->size - c->pos) return 0;
    return c->data[c->pos + ahead];
}

static inline int cl_advance(struct cl_cursor *c, size_t count) {
    if (!count || c->pos > c->size || count > c->size - c->pos) return 0;
    c->pos = c->pos + count;
    return 1;
}

static inline int cl_match(struct cl_cursor *c, const char *text, size_t count) {
    if (!count || c->pos > c->size || count > c->size - c->pos) return 0;
    for (size_t i = 0; i < count; ++i)
        if (c->data[c->pos + i] != (unsigned char)text[i]) return 0;
    return cl_advance(c, count);
}
#endif
