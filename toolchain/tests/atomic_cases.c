/* Replay every pair of root and terminal load positions shown by Reader.html.
   Writer commits on this thread simulate a paused reader. No hook is
   included in the production object. The stress suite also uses real threads. */
#include "atomic_map.h"
#include <stdio.h>
#include <stdlib.h>
#define CHECK(ok) do { if (!(ok)) abort(); } while (0)

static unsigned clock_step, stop, event;
static CMap *map;

static void advance(unsigned last)
{
    while (clock_step < last) {
        ++clock_step;
        if (clock_step == 1) CHECK(cm_put(map,44,441));
        if (clock_step == 2) CHECK(cm_put(map,59,590));
        if (clock_step == 3) CHECK(cm_put(map,44,442));
    }
}

void cm_hook(unsigned where, size_t key)
{
    (void)key;
    if (where == event) {
        event = 0;
        advance(stop);
    }
}

int main(void)
{
    const size_t keys[] = {14,29,44,6,7,8,9};
    for (size_t key = 44; key <= 59; key += 15)
        for (unsigned root = 0; root <= 3; ++root)
            for (stop = root; stop <= 3; ++stop) {
                map = cm_create(1);
                CHECK(map);
                clock_step = 0;
                for (unsigned i = 0; i < 7; ++i)
                    CHECK(cm_put(map,keys[i],keys[i]*10));
                advance(root);
                const bool hit = key == 44 || root >= 2;
                /* On a miss the intervening commits precede the entire
                   collision scan. None changes the old generation's keys. */
                event = hit ? 4 : 1;
                size_t x = 900;
                bool found = cm_get(map,key,&x);
                CHECK(!event && clock_step == stop && found == hit);
                printf("%zu %u %u %d %zu\n",key,root,stop,found,x);
                advance(3);
                CHECK(cm_collect(map) == 1);
                cm_destroy(map);
            }
}
