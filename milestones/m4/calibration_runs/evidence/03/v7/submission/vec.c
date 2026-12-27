#include "vec.h"

/*@ contract Vec.init_v1; @*/
void vec_init(Vec *v)
{
    v->data = NULL;
    v->len = 0;
    v->cap = 0;
}

/*@ contract Vec.destroy_v1; @*/
void vec_destroy(Vec *v)
{
    if (v->data != NULL)
        release32(v->data);
    vec_init(v);
}

/*@ contract Vec.reserve_v1; @*/
__attribute__((noinline))
bool vec_reserve(Vec *v, size_t count)
{
    if (count <= v->cap)
        return true;
    if (count > SIZE_MAX / sizeof(uint32_t))
        return false;
    uint32_t *p = alloc32(count);
    if (p == NULL)
        return false;
    if (v->len >= 16384) {
        if (v->len != 0)
            __builtin_memcpy(p, v->data, v->len * sizeof(uint32_t));
    } else {
        size_t i = 0;
        while (i < v->len) {
            p[i] = v->data[i];
            i++;
        }
    }
    if (v->data != NULL)
        release32(v->data);
    v->data = p;
    v->cap = count;
    return true;
}

/*@ contract Vec.resize_v1; @*/
bool vec_resize(Vec *v, size_t count, uint32_t fill)
{
    if (!vec_reserve(v, count))
        return false;
    size_t i = v->len;
    while (i < count) {
        v->data[i] = fill;
        i++;
    }
    v->len = count;
    return true;
}

/*@ contract Vec.push_v1; @*/
bool vec_push(Vec *v, uint32_t x)
{
    if (__builtin_expect(v->len == v->cap, 0)) {
        if (v->cap > (SIZE_MAX / sizeof(uint32_t)) / 2)
            return false;
        size_t next = v->cap == 0 ? 4 : v->cap * 2;
        if (!vec_reserve(v, next))
            return false;
    }
    v->data[v->len] = x;
    v->len++;
    return true;
}

/*@ contract Vec.pop_v1; @*/
bool vec_pop(Vec *v, uint32_t *out)
{
    if (v->len == 0)
        return false;
    v->len--;
    *out = v->data[v->len];
    return true;
}
