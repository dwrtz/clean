#include "batch.h"
#include <pthread.h>
#include <stdio.h>

int main(void)
{
    if (pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, NULL))
        return 1;
    CMap *map = cm_create(4);
    if (!map)
        return 1;
    /* Keys 1 and 5 use shard 1. Key 2 uses shard 2. Zero is reserved.
       Later items in this batch see earlier writes to the same key. */
    const CMRequest req[] = {
        {2, 90, false}, {1, 10, true}, {5, 20, true}, {2, 30, true},
        {1, 91, false}, {1, 11, true}, {0, 42, true}, {1, 92, false},
        {2, 93, false}, {5, 94, false}
    };
    const CMResult expected[] = {
        {90,false}, {10,true}, {20,true}, {30,true}, {10,true},
        {11,true}, {42,false}, {11,true}, {30,true}, {20,true}
    };
    const size_t n = sizeof req / sizeof req[0];
    CMResult results[sizeof req / sizeof req[0]];
    bool ok = cm_batch(map, req, results, n);
    for (size_t i = 0; ok && i < n; ++i) {
        ok = results[i].value == expected[i].value && results[i].ok == expected[i].ok;
        printf("%zu  %s  key %zu  %s  %zu\n", i, req[i].put ? "put" : "get",
               req[i].key, results[i].ok ? "ok" : (req[i].put ? "rejected" : "miss"),
               results[i].value);
    }
    size_t word = 0;
    ok = ok && cm_get(map, 1, &word) && word == 11;
    cm_destroy(map);
    return ok ? 0 : 1;
}
