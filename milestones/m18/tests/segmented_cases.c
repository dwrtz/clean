/* Check every migration slice, including overwrites between slices.
   All keys target shard zero. A power of two multiplier permutes the
   positions modulo the odd capacities, so no probe encounters a collision.
   Collision-heavy cases run separately in segmented_stress.c. */
#include "segmented_map.h"
#include <stdlib.h>
#include <stdio.h>

static size_t cleared, scanned, copied, mirrored, published, reserved, attached;
static void check(bool ok) { if (!ok) abort(); }

void cm_hook(unsigned event, size_t key)
{
    switch (event) {
    case 5: ++published; break;
    case 11: ++cleared; break;
    case 12: ++scanned; break;
    case 13: ++mirrored; break;
    case 14: reserved=key; break;
    case 15: ++copied; break;
    case 16: attached=key+1; break;
    default: break;
    }
}

int main(void)
{
    for (size_t width=1; width<=256; width*=2) {
        CMap *map=cm_create(width);
        check(map != NULL);
        size_t expected[1025]={0};
        for (size_t u=0; u<1024; ++u) {
            const size_t indices[3]={u+1,1,u+1};
            for (size_t j=0;j<3;++j) {
                cleared=scanned=copied=mirrored=published=reserved=attached=0;
                size_t index=indices[j],value=3*u+j;
                check(cm_put(map,index*width,value));
                expected[index]=value;
                size_t out=1000;
                check(cm_get(map,index*width,&out) && out==value);
                printf("%zu %zu %zu %zu %zu %zu %zu %zu %zu %zu\n",
                       width,u,j,reserved,attached,cleared,scanned,copied,mirrored,published);
            }
            for (size_t k=1;k<=u+1;++k) {
                size_t out=1000;
                check(cm_get(map,k*width,&out) && out==expected[k]);
            }
            cm_collect(map);
        }
        cm_destroy(map);
    }
    return 0;
}
