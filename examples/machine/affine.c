#include <stdint.h>

uint64_t cl_affine(uint64_t x, uint64_t scale, uint64_t offset) {
    return x * scale + offset;
}
