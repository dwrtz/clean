#ifndef CLV_VEC_H
#define CLV_VEC_H

#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>

typedef struct {
    uint32_t *data;
    size_t len;
    size_t cap;
} Vec;

uint32_t *alloc32(size_t count);
void release32(uint32_t *p);

void vec_init(Vec *v);
void vec_destroy(Vec *v);
bool vec_reserve(Vec *v, size_t count);
bool vec_resize(Vec *v, size_t count, uint32_t fill);
bool vec_push(Vec *v, uint32_t x);
bool vec_pop(Vec *v, uint32_t *out);

#endif
