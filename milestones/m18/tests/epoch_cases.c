/* Every subset of guards spanning the first six epochs. The linked
   release object reports counts. A second build checks each freed tag. */
#include "epoch_map.h"
#include <stdio.h>
#include <stdlib.h>

static void check(bool ok) { if (!ok) abort(); }

#ifdef CM_TEST_HOOKS
static unsigned seen;
void cm_hook(unsigned event, size_t x)
{
    if (event == 9) {
        check(x >= 1 && x <= 5);
        const unsigned bit = 1u << (x-1);
        check(!(seen & bit));
        seen |= bit;
    }
}
#endif

int main(void)
{
    for (unsigned mask = 0; mask < 64; ++mask) {
        CMap *map = cm_create(1);
        check(map != NULL);
        CMGuard *g[6] = {0};
        size_t k = 1;
        for (unsigned i = 0; i < 6; ++i) {
            const size_t end = i ? ((size_t)4 << i) : 7;
            for (; k <= end; ++k)
                check(cm_put(map,k,3*k));
            if (mask & (1u << i)) {
                g[i] = cm_pin(map);
                check(g[i] != NULL);
            }
        }
        unsigned total = 0;
#ifdef CM_TEST_HOOKS
        seen = 0;
#endif
        for (unsigned phase = 0; phase <= 6; ++phase) {
            if (phase) {
                cm_unpin(g[phase-1]);
                g[phase-1] = NULL;
            }
            unsigned safe = 0;
            while (safe < 5 && !g[safe])
                ++safe;
            size_t freed = cm_collect(map);
            check(total + freed == safe);
            total = safe;
#ifdef CM_TEST_HOOKS
            check(seen == (1u << safe) - 1);
#endif
            check(cm_collect(map) == 0);
            for (unsigned i = 0; i < 6; ++i) {
                if (!g[i]) continue;
                size_t x = 7;
                check(cm_lookup(g[i],128,&x) && x == 384);
                check(!cm_lookup(g[i],129,&x) && x == 384);
            }
            printf("%u %u %zu %u\n",mask,phase,freed,total);
        }
        check(total == 5);
        cm_destroy(map);
    }
    return 0;
}
