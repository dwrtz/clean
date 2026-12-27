#include <stdint.h>

uint64_t cl_min(uint64_t x, uint64_t y) {
    return x <= y ? x : y;
}
