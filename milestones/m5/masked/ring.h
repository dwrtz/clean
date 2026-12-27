#ifndef CLV_RING_H
#define CLV_RING_H

#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>

typedef struct {
    uint32_t *data;
    size_t head;
    size_t len;
    size_t cap;
} Ring;

uint32_t *alloc32(size_t count);
void release32(uint32_t *p);

#define RING_LIMIT ((size_t)1 << 61)
void ring_init(Ring *r);
void ring_destroy(Ring *r);
bool ring_reserve(Ring *r, size_t need);
bool ring_write(Ring *r, const uint32_t *src, size_t n);
bool ring_read(Ring *r, uint32_t *dst, size_t n);
bool ring_append(Ring *r, size_t offset, size_t n);

#endif
