#include "ring.h"
#include <stdlib.h>

uint32_t *alloc32(size_t count)
{
    if (count == 0 || count > SIZE_MAX / sizeof(uint32_t))
        return NULL;
    return malloc(count * sizeof(uint32_t));
}

void release32(uint32_t *p)
{
    free(p);
}
