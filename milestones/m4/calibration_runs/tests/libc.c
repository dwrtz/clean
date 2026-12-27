/* Smoke test of the allocator bridge linked to the host malloc and free. */
#include "vec.h"
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
_Static_assert(CHAR_BIT == 8 && sizeof(uint32_t) == 4, "unexpected word size");
_Static_assert(sizeof(size_t) == 8 && sizeof(void*) == 8, "LP64 expected");
_Static_assert(sizeof(Vec) == 24 && offsetof(Vec, len) == 8 && offsetof(Vec, cap) == 16,
               "vector ABI mismatch");
#define CHECK(e) do { if (!(e)) { fprintf(stderr,"line %d: %s\n", __LINE__, #e); return 1; } } while (0)
int main(void)
{
    Vec v;
    vec_init(&v);
    uint32_t x = 99;
    CHECK(!vec_pop(&v, &x) && x == 99);
    CHECK(!alloc32(0) && !alloc32(SIZE_MAX));
    for (uint32_t i=0; i<65537; ++i)
        CHECK(vec_push(&v, i));
    CHECK(v.len == 65537 && v.cap == 131072);
    CHECK(vec_reserve(&v, 200000));
    CHECK(v.len == 65537 && v.cap == 200000);
    uint32_t *base = v.data;
    CHECK(!vec_resize(&v, SIZE_MAX/4 + 1, 0));
    CHECK(!vec_reserve(&v, SIZE_MAX));
    CHECK(v.data == base && v.len == 65537 && v.cap == 200000);
    CHECK(vec_resize(&v, 65535, 0));
    CHECK(vec_resize(&v, 220000, UINT32_MAX));
    CHECK(v.cap == 220000);
    while (v.len) {
        CHECK(vec_pop(&v, &x));
        CHECK(x == (v.len < 65535 ? v.len : UINT32_MAX));
    }
    vec_destroy(&v);
    vec_destroy(&v);
    CHECK(!v.len && !v.cap && !v.data);
    CHECK(vec_push(&v, 23) && vec_pop(&v,&x) && x==23);
    vec_destroy(&v);
    puts("{\"status\":\"pass\",\"max_length\":220000,\"passed_reuse\":true}");
}
