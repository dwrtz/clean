#include "channel.h"
#include <pthread.h>
#include <stdio.h>
#include <unistd.h>

enum { ITEMS=200000 };
static struct channel fifo;
static const uint64_t origin=UINT64_MAX-3;

/* A rejected operation preserves the queued values and the consumer's
   output. Both cursors cross zero on the first fill and drain. */
static int boundaries(void) {
    channel_init(&fifo,origin);
    uint64_t x=99;
    if (channel_pop(&fifo,&x) || x!=99) return 1;
    for (uint64_t i=0;i<CHANNEL_CAP;++i)
        if (!channel_push(&fifo,i)) return 1;
    if (channel_push(&fifo,99)) return 1;
    for (uint64_t i=0;i<CHANNEL_CAP;++i)
        if (!channel_pop(&fifo,&x) || x!=i) return 1;
    return channel_pop(&fifo,&x) || x!=CHANNEL_CAP-1;
}

static void *producer(void *unused) {
    (void)unused;
    for (uint64_t i=0;i<ITEMS;++i)
        while (!channel_push(&fifo,i)) {}
    return NULL;
}

int main(void) {
    alarm(20);
    if (boundaries()) return 1;
    channel_init(&fifo,origin);
    pthread_t thread;
    if (pthread_create(&thread,NULL,producer,NULL)) return 1;
    uint64_t x=0;
    for (uint64_t i=0;i<ITEMS;++i) {
        while (!channel_pop(&fifo,&x)) {}
        if (x!=i) return 1;
    }
    if (pthread_join(thread,NULL) || channel_pop(&fifo,&x)) return 1;
    if (atomic_load(&fifo.read)!=origin+ITEMS || atomic_load(&fifo.write)!=origin+ITEMS) return 1;
    alarm(0);
    puts("SPSC rollover and 200000 ordered transfers passed");
    return 0;
}
