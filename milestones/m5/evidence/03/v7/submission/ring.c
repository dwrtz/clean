#include "ring.h"

/*@ contract Ring.init_v1; @*/
void ring_init(Ring *r)
{
    r->data = NULL;
    r->head = 0;
    r->len = 0;
    r->cap = 0;
}

/*@ contract Ring.destroy_v1; @*/
void ring_destroy(Ring *r)
{
    if (r->data != NULL)
        release32(r->data);
    ring_init(r);
}

/*@ contract Ring.reserve_v1; @*/
bool ring_reserve(Ring *r, size_t need)
{
    if (need <= r->cap)
        return true;
    if (need > RING_LIMIT)
        return false;
    size_t cap = r->cap == 0 ? 4 : r->cap;
    while (cap < need)
        cap *= 2;
    uint32_t *p = alloc32(cap);
    if (p == NULL)
        return false;
    if (r->len >= 1024) {
        size_t first = r->cap - r->head;
        if (first > r->len)
            first = r->len;
        __builtin_memcpy(p, r->data + r->head, first * sizeof(uint32_t));
        if (r->len > first)
            __builtin_memcpy(p + first, r->data, (r->len - first) * sizeof(uint32_t));
    } else {
        for (size_t i = 0; i < r->len; ++i)
            p[i] = r->data[(r->head + i) & (r->cap - 1)];
    }
    if (r->data != NULL)
        release32(r->data);
    r->data = p;
    r->head = 0;
    r->cap = cap;
    return true;
}

/*@ contract Ring.write_v1; @*/
bool ring_write(Ring *r, const uint32_t *src, size_t n)
{
    if (n == 0)
        return true;
    if (n > RING_LIMIT - r->len)
        return false;
    if (!ring_reserve(r, r->len + n))
        return false;
    size_t tail = (r->head + r->len) & (r->cap - 1);
    if (n >= 1024) {
        size_t first = r->cap - tail;
        if (first > n)
            first = n;
        __builtin_memcpy(r->data + tail, src, first * sizeof(uint32_t));
        if (n > first)
            __builtin_memcpy(r->data, src + first, (n - first) * sizeof(uint32_t));
    } else {
        for (size_t i = 0; i < n; ++i)
            r->data[(tail + i) & (r->cap - 1)] = src[i];
    }
    r->len += n;
    return true;
}

/*@ contract Ring.read_v1; @*/
bool ring_read(Ring *r, uint32_t *dst, size_t n)
{
    if (n > r->len)
        return false;
    if (n == 0)
        return true;
    if (n >= 1024) {
        size_t first = r->cap - r->head;
        if (first > n)
            first = n;
        __builtin_memcpy(dst, r->data + r->head, first * sizeof(uint32_t));
        if (n > first)
            __builtin_memcpy(dst + first, r->data, (n - first) * sizeof(uint32_t));
    } else {
        for (size_t i = 0; i < n; ++i)
            dst[i] = r->data[(r->head + i) & (r->cap - 1)];
    }
    r->head = (r->head + n) & (r->cap - 1);
    r->len -= n;
    return true;
}

/*@ contract Ring.append_v1; @*/
bool ring_append(Ring *r, size_t offset, size_t n)
{
    if (offset > r->len || n > r->len - offset)
        return false;
    if (n > RING_LIMIT - r->len)
        return false;
    if (!ring_reserve(r, r->len + n))
        return false;
    for (size_t i = 0; i < n; ++i)
        r->data[(r->head + r->len + i) & (r->cap - 1)] =
            r->data[(r->head + offset + i) & (r->cap - 1)];
    r->len += n;
    return true;
}
