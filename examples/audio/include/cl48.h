#ifndef CL48_H
#define CL48_H
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define CL48_MAX_CHANNELS 64u
#define CL48_MAX_THREADS 32u
#define CL48_TILE 512u
#define CL48_ERROR SIZE_MAX
typedef struct cl48 cl48;
typedef enum { CL48_FAST, CL48_HIFI, CL48_LINEAR } cl48_quality;
enum {
    CL48_SCALAR = 1, CL48_AVX2 = 2, CL48_AVX512 = 4, /* or 0 for automatic */
    CL48_SPIN = 8,  /* dedicate the helper CPUs, no semaphore posts in process */
    CL48_FTZ = 16   /* x86 only: flush denormals during filtering, then restore */
};
typedef struct {
    /* completed counts jobs from which at least one result was used.
       recomputed counts entirely local fallback for dispatched jobs.
       busy counts skipped offers. Sample counts quantify partial reuse. */
    uint64_t dispatched, completed, recomputed, busy;
    uint64_t offered_samples, used_samples;
} cl48_stats;

/* Startup and shutdown run outside audio callbacks. Threads includes the
   caller. Each instance has one calling thread at a time. Use separate
   instances for independent streams. No concurrent reconfiguration.
   Keep the same FP rounding and denormal modes across creation and calls. */
cl48 *cl48_create(unsigned channels, unsigned threads, cl48_quality quality, unsigned flags);
void cl48_destroy(cl48 *s);
void cl48_reset(cl48 *s);
size_t cl48_bytes(const cl48 *s);    /* allocation incl. scratch, excludes stacks and static FIRs */
unsigned cl48_taps(const cl48 *s);
const char *cl48_backend(const cl48 *s);
cl48_stats cl48_counters(const cl48 *s);

/* Predict without advancing. The next call returns exactly this many
   frames (never more than n), or CL48_ERROR on an invalid argument.
   t=0 is the first output time. A short call needs no padding. */
size_t cl48_predict(const cl48 *s, size_t n);

/* Replace the prefix of the same float32 array(s), leaving the rest
   untouched. n counts input frames, not channel samples. Planes must be
   pairwise disjoint and writable. No clipping, normalization or dither.
   No allocation during processing. n=0 is a no-op and may use NULL. */
size_t cl48_planar(cl48 *s, float *const planes[], size_t n);
size_t cl48_interleaved(cl48 *s, float *io, size_t n);

#ifdef __cplusplus
}
#endif
#endif
