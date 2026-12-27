/* Four clients share one map. Each owns a different set of keys and
   accesses all sixteen shards. Each client also updates key 1 through
   the public API, whose winner is intentionally unspecified. */
#include "cmap.h"
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>

enum { CLIENTS = 4, PER_CLIENT = 4096 };
typedef struct {
    CMap *map;
    size_t id;
    bool passed;
} Client;

static void *worker(void *arg)
{
    Client *client = arg;
    if (pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, NULL) != 0)
        return NULL;
    for (size_t i = 0; i < PER_CLIENT; ++i) {
        const size_t key = 2 + PER_CLIENT * client->id + i;
        size_t out = 0;
        if (!cm_put(client->map, key, key * 3) ||
            !cm_get(client->map, key, &out) || out != key * 3 ||
            !cm_put(client->map, 1, client->id + 1) ||
            !cm_get(client->map, 1, &out) || out < 1 || out > CLIENTS)
            return NULL;
    }
    client->passed = true;
    return NULL;
}

int main(void)
{
    if (pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, NULL) != 0)
        return 1;
    CMap *map = cm_create(16);
    if (!map)
        return 1;
    pthread_t threads[CLIENTS];
    Client clients[CLIENTS];
    size_t count = 0;
    for (; count < CLIENTS; ++count) {
        clients[count] = (Client){map, count, false};
        if (pthread_create(&threads[count], NULL, worker, &clients[count]) != 0)
            break;
    }
    bool ok = count == CLIENTS;
    for (size_t i = 0; i < count; ++i) {
        if (pthread_join(threads[i], NULL) != 0)
            abort();
        ok = ok && clients[i].passed;
    }
    /* No outstanding user may retain access when the map is destroyed. */
    for (size_t i = 2; ok && i < 2 + CLIENTS * PER_CLIENT; ++i) {
        size_t value = 0;
        ok = cm_get(map, i, &value) && value == i * 3;
    }
    size_t old = 77;
    ok = ok && !cm_get(map, 999999, &old) && old == 77 && !cm_put(map, 0, 1);
    cm_destroy(map);
    if (!ok)
        return 1;
    printf("%d clients, 16 shards, %d private keys and 1 contended key checked.\n",
           CLIENTS, CLIENTS * PER_CLIENT);
    return 0;
}
