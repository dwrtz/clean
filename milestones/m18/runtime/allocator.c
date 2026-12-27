/* Link this implementation for normal execution. All sizes count words. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

size_t *cl_alloc(size_t n)
{
    if (n == 0 || n > SIZE_MAX / sizeof(size_t))
        return NULL;
    return calloc(n, sizeof(size_t));
}

void cl_free(size_t *p)
{
    free(p);
}

void cl_copy(size_t *dst, const size_t *src, size_t n)
{
    /* The empty owner may have a null address. */
    if (n != 0)
        memcpy(dst, src, n * sizeof(size_t));
}
