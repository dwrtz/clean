#include <stddef.h>

/* Handwritten scalar C, using the disjoint-array guarantee. */
size_t serial_clip(const size_t *restrict src, size_t *restrict dst,
                   size_t n, size_t ceiling)
{
    size_t count = 0;
    for (size_t i = 0; i < n; ++i) {
        const size_t v = src[i];
        dst[i] = v < ceiling ? v : ceiling;
        count += v > ceiling;
    }
    return count;
}
