#ifndef EXAMPLE_CHANNEL_H
#define EXAMPLE_CHANNEL_H
#include <stdatomic.h>
#include <stdint.h>

#define CHANNEL_CAP 8ULL

/* One producer owns write, one consumer owns read. Each is on a
   separate cache line on machines with 64-byte lines. */
struct channel {
    _Alignas(64) _Atomic uint64_t write;
    _Alignas(64) _Atomic uint64_t read;
    _Alignas(64) uint64_t slots[CHANNEL_CAP];
};

static inline void channel_init(struct channel *c,uint64_t position) {
    atomic_init(&c->write,position);
    atomic_init(&c->read,position);
}

static inline int channel_push(struct channel *c,uint64_t value) {
    uint64_t w=atomic_load_explicit(&c->write,memory_order_relaxed);
    uint64_t r=atomic_load_explicit(&c->read,memory_order_acquire);
    if (w-r < CHANNEL_CAP) {
        uint64_t index=w % CHANNEL_CAP;
        c->slots[index]=value;
        uint64_t next=w+1ULL;
        atomic_store_explicit(&c->write,next,memory_order_release);
        return 1;
    }
    return 0;
}

static inline int channel_pop(struct channel *c,uint64_t *value) {
    uint64_t r=atomic_load_explicit(&c->read,memory_order_relaxed);
    uint64_t w=atomic_load_explicit(&c->write,memory_order_acquire);
    if (w-r != 0ULL) {
        uint64_t index=r % CHANNEL_CAP;
        *value=c->slots[index];
        uint64_t next=r+1ULL;
        atomic_store_explicit(&c->read,next,memory_order_release);
        return 1;
    }
    return 0;
}
#endif
