#ifndef CL48_ASYNC_H
#define CL48_ASYNC_H
#include "cl48.h"

#ifdef __cplusplus
extern "C" {
#endif

typedef struct cl48_async cl48_async;

typedef struct {
    unsigned channels, threads, flags;
    cl48_quality quality;
    unsigned capacity;    /* power of two, in 48 kHz input frames */
    unsigned target;      /* desired depth just before a playback pull */
    unsigned max_pull;    /* 1..4096 output frames, bounds scratch and minimum target */
    double max_ppm;       /* 0 fixes the ratio, otherwise <=2000 */
    double slew_ppm_s;    /* maximum change per second of playback */
    double filter_s;      /* occupancy filter time constant */
    double kp, ki;        /* ppm per input frame, ppm per input frame-second */
} cl48_async_config;

typedef enum {
    CL48_ASYNC_INVALID=-1, CL48_ASYNC_AUDIO=0, CL48_ASYNC_PRIMING=1,
    CL48_ASYNC_UNDERRUN=2, CL48_ASYNC_OVERRUN=3
} cl48_async_result;

typedef struct {
    unsigned before, after;       /* current pull, excluding concurrent new arrivals */
    int playing;
    double filtered_fill, ppm;     /* positive consumes input faster */
    uint64_t phase, step;          /* units of 1/(147*2^32) input frame */
    uint64_t consumed, rendered, concealed, discarded, rejected;
    uint64_t underruns, overruns;  /* discontinuities serviced by the consumer */
    cl48_stats helpers;
} cl48_async_stats;

cl48_async_config cl48_async_defaults(unsigned channels);
cl48_async *cl48_async_create(const cl48_async_config *config);
void cl48_async_destroy(cl48_async *s);
void cl48_async_reset(cl48_async *s); /* both endpoints must be stopped */
size_t cl48_async_bytes(const cl48_async *s);
const char *cl48_async_backend(const cl48_async *s);

/* Exactly one capture producer and one playback consumer may run concurrently.
   Push copies an entire packet or returns 0 and marks a discontinuity if full.
   CL48_ERROR reports invalid input without changing the stream. Caller storage
   can be reused immediately after push returns. */
size_t cl48_async_push(cl48_async *s, const float *io, size_t n);
size_t cl48_async_push_planar(cl48_async *s, const float *const planes[], size_t n);

/* A valid pull writes exactly m frames, including during startup and recovery.
   m may be zero. Planes are disjoint. Use the same caller storage after a
   completed push to operate in place, with room for max(n,m) frames.
   Only the consumer calls stats while streaming. */
cl48_async_result cl48_async_pull(cl48_async *s, float *io, size_t m);
cl48_async_result cl48_async_pull_planar(cl48_async *s, float *const planes[], size_t m);
cl48_async_stats cl48_async_status(const cl48_async *s);

#ifdef __cplusplus
}
#endif
#endif
