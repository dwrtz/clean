#include <stdint.h>

struct image {
    uint64_t base;
    uint32_t stride;
};

/* Byte offset in an image with one byte per pixel. The caller checks the row. */
uint64_t pixel_offset(const struct image *image, uint32_t row, uint32_t column) {
    if (column >= image->stride) return UINT64_MAX;
    return image->base + (uint64_t)row * image->stride + column;
}
