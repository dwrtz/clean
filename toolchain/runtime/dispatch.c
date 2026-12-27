#include "dispatch.h"

static inline CMDecision decide(CMPolicy p, size_t ready, uint64_t oldest,
                                uint64_t now, bool drain)
{
    if (p.cap == 0 || p.cap > CM_BATCH_MAX)
        return (CMDecision){0, 0, CM_INVALID};
    if (ready == 0)
        return (CMDecision){0, 0, CM_IDLE};
    if (now < oldest)
        return (CMDecision){0, 0, CM_INVALID};
    if (ready >= p.cap)
        return (CMDecision){p.cap, 0, CM_FULL};
    if (drain)
        return (CMDecision){ready, 0, CM_DRAIN};

    /* Saturate the deadline without adding timestamps or wrapping. */
    const uint64_t room = UINT64_MAX - oldest;
    const uint64_t limit = p.age_ns < room ? p.age_ns : room;
    const uint64_t elapsed = now - oldest;
    if (elapsed >= limit)
        return (CMDecision){ready, 0, CM_AGE};
    return (CMDecision){0, limit - elapsed, CM_WAIT};
}

CMDecision cm_decide(CMPolicy policy, size_t ready, uint64_t oldest,
                     uint64_t now, bool drain)
{
    return decide(policy, ready, oldest, now, drain);
}

CMDecision cm_dispatch(CMap *map, const CMRequest *req, CMResult *res,
                       size_t ready, uint64_t oldest, uint64_t now,
                       CMPolicy policy, bool drain)
{
    if (ready && (!map || !req || !res))
        return (CMDecision){0, 0, CM_INVALID};

    const CMDecision d = decide(policy, ready, oldest, now, drain);
    if (d.take && !cm_batch(map, req, res, d.take))
        return (CMDecision){0, 0, CM_INVALID};
    return d;
}
