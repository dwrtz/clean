#ifndef CLEAN_DISPATCH_H
#define CLEAN_DISPATCH_H
#include "batch.h"
#include <stdint.h>

/* All times use one monotonic uint64_t nanosecond clock. A policy is valid
   for cap in [1,64]. An age of zero requests immediate service. */
typedef struct {
    size_t cap;
    uint64_t age_ns;
} CMPolicy;

typedef enum { CM_INVALID, CM_IDLE, CM_WAIT, CM_FULL, CM_AGE, CM_DRAIN } CMTrigger;

typedef struct {
    size_t take;        /* Number completed, zero for invalid, idle or wait. */
    uint64_t delay_ns;  /* Relative to now, positive only for CM_WAIT. */
    CMTrigger trigger;
} CMDecision;

/* The owner supplies the number of arrived requests and the timestamp of
   the first unconsumed one. A wakeup or a new arrival should prompt a new
   poll. Keep the original oldest time even when a wakeup is late. */
CMDecision cm_decide(CMPolicy policy, size_t ready, uint64_t oldest,
                     uint64_t now, bool drain);

/* One synchronous poll of a caller-owned FIFO. The first min(ready, cap)
   entries must be contiguous and private, with distinct output storage.
   Only advance by the returned take. See batch.h for item semantics.
   Re-poll with a fresh now while draining or while a backlog remains. */
CMDecision cm_dispatch(CMap *map, const CMRequest *req, CMResult *res,
                       size_t ready, uint64_t oldest, uint64_t now,
                       CMPolicy policy, bool drain);
#endif
