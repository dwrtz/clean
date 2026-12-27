#include "vec.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

/* The vector owns its allocation until cleanup, including on failure. */
int main(void)
{
    Vec v;
    vec_init(&v);
    int status = EXIT_FAILURE;
    uint32_t x;
    if (!vec_reserve(&v, 2) ||
        !vec_push(&v, 7) ||
        !vec_push(&v, 42) ||
        !vec_resize(&v, 5, 99))
        goto cleanup;

    while (vec_pop(&v, &x))
        printf("%" PRIu32 "\n", x);
    status = EXIT_SUCCESS;
cleanup:
    vec_destroy(&v);
    return status;
}
