#define _POSIX_C_SOURCE 200809L
#include "cl48.h"
#include <errno.h>
#include <pthread.h>
#include <semaphore.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>
#include "kernels.h"
#include "async_kernels.h"
#include "transfers.h"
#include "cl48_async.h"
#include <math.h>

#define FRAME_UNIT (UINT64_C(147)<<32)
#define STEP_NOMINAL (UINT64_C(160)<<32)
#define ASYNC_TILE 256u
typedef struct { uint64_t r, step; } timeline;

_Static_assert(sizeof(float)==4 && ATOMIC_INT_LOCK_FREE==2, "requires float32 and lock-free int");
_Static_assert(CL48_TILE<=512 && ASYNC_TILE<=512 && CL48_MAX_CHANNELS<=64,
               "tile or stride exceeds the transfer contracts");
enum { IDLE, OFFERED, DONE };
typedef struct {
    _Alignas(64) atomic_uint state;
    atomic_uint stop;
    unsigned rank, flags, taps;
    kernel_fn kernel;
    union { pair_fn pair; async_fn variable; };
    pthread_t tid;
    sem_t bell;
    float *input, *result;
    unsigned first, end, m;
    timeline clock;
} worker;

struct cl48 {
    unsigned channels, threads, taps, flags, pitch, r;
    size_t bytes;
    const char *name;
    kernel_fn kernel;
    pair_fn pair;
    float *buffer;
    worker *workers;
    cl48_stats stats;
    async_fn variable;
};

static inline unsigned enter_fp(unsigned flags) {
#if CL48_X86
    if (flags & CL48_FTZ) {
        unsigned saved=_mm_getcsr();
        _mm_setcsr(saved | 0x8040u);
        return saved;
    }
#else
    (void)flags;
#endif
    return 0;
}
static inline void leave_fp(unsigned flags, unsigned saved) {
#if CL48_X86
    if (flags & CL48_FTZ) _mm_setcsr(saved);
#else
    (void)flags; (void)saved;
#endif
}

#ifdef CL48_TEST
extern void cl48_test_hook(unsigned rank);
#endif

static inline unsigned smaller(unsigned a, unsigned b) { return a<b ? a : b; }

/* A job is a range in channel-major order. Only the exact FIR window
   of each channel slice is published. The helper has no stream pointers. */
static unsigned span(uint64_t t, uint64_t step, unsigned count, unsigned taps) {
    return (unsigned)((t+step*(count-1))/FRAME_UNIT - t/FRAME_UNIT) + taps;
}

static void *serve(void *arg) {
    worker *w=arg;
    enter_fp(w->flags);
    for (;;) {
        if (!(w->flags & CL48_SPIN)) {
            while (sem_wait(&w->bell)!=0) if (errno!=EINTR) return NULL;
        }
        if (atomic_load_explicit(&w->stop,memory_order_acquire)) break;
        if (atomic_load_explicit(&w->state,memory_order_acquire)!=OFFERED) {
            relax_cpu();
            continue;
        }
#ifdef CL48_TEST
        cl48_test_hook(w->rank);
#endif
        const float *x=w->input;
        for (unsigned i=w->first;i<w->end;) {
            unsigned j=i%w->m, len=smaller(w->m-j,w->end-i);
            uint64_t t=w->clock.r+w->clock.step*j;
            unsigned words=span(t,w->clock.step,len,w->taps);
            float *out=w->result+(i-w->first);
            if (!w->kernel) {
                w->variable(out,1,x,t%FRAME_UNIT,w->clock.step,len);
                x+=words;
                i+=len;
            } else if (!j && w->end-i>=2*w->m) {
                w->pair(out,out+len,1,x,words,(unsigned)(t>>32)%147,len);
                x+=2*words;
                i+=2*len;
            } else {
                w->kernel(out,1,x,(unsigned)(t>>32)%147,len);
                x+=words;
                i+=len;
            }
        }
        atomic_store_explicit(&w->state,DONE,memory_order_release);
    }
    return NULL;
}

void cl48_destroy(cl48 *s) {
    if (!s) return;
    for (unsigned k=0;k+1<s->threads;k++) {
        worker *w=s->workers+k;
        atomic_store_explicit(&w->stop,1,memory_order_release);
        if (!(s->flags & CL48_SPIN)) sem_post(&w->bell);
    }
    for (unsigned k=0;k+1<s->threads;k++) {
        worker *w=s->workers+k;
        pthread_join(w->tid,NULL);
        if (!(s->flags & CL48_SPIN)) sem_destroy(&w->bell);
    }
    free(s);
}

static size_t round64(size_t n) { return (n+63u)&~(size_t)63u; }

static int stream_settings(unsigned channels, unsigned threads, cl48_quality quality,
                           unsigned flags) {
    return channels && channels<=CL48_MAX_CHANNELS && threads && threads<=CL48_MAX_THREADS &&
           (unsigned)quality<=CL48_LINEAR &&
           !(flags & ~(CL48_SCALAR|CL48_AVX2|CL48_AVX512|CL48_SPIN|CL48_FTZ)) &&
           (CL48_X86 || !(flags & CL48_FTZ));
}

static cl48 *create_stream(unsigned channels, unsigned threads, cl48_quality quality,
                           unsigned flags, unsigned async_tile) {
    if (!stream_settings(channels,threads,quality,flags)) return NULL;
    const char *name=NULL;
    pair_fn pair=NULL;
    kernel_fn kernel=select_kernel(flags,quality,&name,&pair);
    if (!kernel) return NULL;
    unsigned taps=quality==CL48_FAST ? SRC_FAST_TAPS :
                  quality==CL48_HIFI ? SRC_HIFI_TAPS : SRC_LINEAR_TAPS;
    unsigned bound=async_tile ? 162 : 160;
    unsigned max_in=async_tile ? (bound*async_tile+146)/147 : CL48_TILE;
    unsigned pitch=(max_in+taps-1+15)/16*16;
    /* Each rank spans <= ceil(C/W)+1 channels. The last window advances
       by at most floor(bound*L/147) in a slice of L outputs. */
    unsigned max_out=async_tile ? async_tile : (CL48_TILE*147+159)/160;
    unsigned capacity=(channels*max_out+threads-1)/threads;
    unsigned windows=(channels+threads-1)/threads+1;
    size_t in_bytes=round64((bound*capacity/147+windows*taps)*sizeof(float));
    size_t slot_bytes=in_bytes+round64(capacity*sizeof(float));
    size_t metadata=round64(sizeof(cl48))+(threads-1)*sizeof(worker);
    size_t storage=channels*pitch*sizeof(float);
    size_t size=metadata+storage+(threads-1)*slot_bytes;
    unsigned char *p=aligned_alloc(64,size);
    if (!p) return NULL;
    memset(p,0,size);
    cl48 *s=(cl48 *)p;
    s->bytes=size;
    s->channels=channels;
    s->threads=1;
    s->taps=taps;
    s->pitch=pitch;
    s->flags=flags;
    s->kernel=kernel;
    s->pair=pair;
    if (async_tile) s->variable=select_async(kernel);
    else s->variable=NULL;
    s->name=name;
    s->workers=(worker *)(p+round64(sizeof(cl48)));
    s->buffer=(float *)(p+metadata);
    p+=metadata+storage;
    for (unsigned k=0;k+1<threads;k++,p+=slot_bytes) {
        worker *w=s->workers+k;
        atomic_init(&w->state,IDLE);
        atomic_init(&w->stop,0);
        w->input=(float *)p;
        w->result=(float *)(p+in_bytes);
        if (async_tile) {
            w->kernel=NULL;
            w->variable=s->variable;
        } else {
            w->kernel=kernel;
            w->pair=pair;
        }
        w->taps=taps;
        w->flags=flags;
        w->rank=k;
        if (!(flags & CL48_SPIN) && sem_init(&w->bell,0,0)!=0) goto fail;
        if (pthread_create(&w->tid,NULL,serve,w)!=0) {
            if (!(flags & CL48_SPIN)) sem_destroy(&w->bell);
            goto fail;
        }
        ++s->threads;
    }
    return s;
fail:
    cl48_destroy(s);
    return NULL;
}

cl48 *cl48_create(unsigned channels, unsigned threads, cl48_quality quality, unsigned flags) {
    return create_stream(channels,threads,quality,flags,0);
}

void cl48_reset(cl48 *s) {
    if (!s) return;
    s->r=0;
    s->stats=(cl48_stats){0};
    memset(s->buffer,0,s->channels*s->pitch*sizeof(float));
    /* An old job can finish after reset. Only jobs dispatched in the
       current tile can be collected, so its result will be discarded. */
}
size_t cl48_bytes(const cl48 *s) { return s ? s->bytes : 0; }
unsigned cl48_taps(const cl48 *s) { return s ? s->taps : 0; }
const char *cl48_backend(const cl48 *s) { return s ? s->name : NULL; }
cl48_stats cl48_counters(const cl48 *s) { return s ? s->stats : (cl48_stats){0}; }
size_t cl48_predict(const cl48 *s, size_t n) {
    if (!s || n>SIZE_MAX/sizeof(float)/s->channels) return CL48_ERROR;
    return 147*(n/160)+(147*(n%160)+159-s->r)/160;
}

static int offer(cl48 *s, worker *w, unsigned lo, unsigned hi, unsigned m, timeline clock) {
    if (atomic_load_explicit(&w->state,memory_order_acquire)==OFFERED) {
        ++s->stats.busy;
        return 0;
    }
    float *dst=w->input;
    for (unsigned i=lo;i<hi;) {
        unsigned c=i/m, j=i%m, len=smaller(m-j,hi-i);
        uint64_t t=clock.r+clock.step*j;
        unsigned words=span(t,clock.step,len,s->taps);
        memcpy(dst,s->buffer+c*s->pitch+t/FRAME_UNIT,words*sizeof(float));
        dst+=words;
        i+=len;
    }
    w->first=lo;
    w->end=hi;
    w->m=m;
    w->clock=clock;
    atomic_store_explicit(&w->state,OFFERED,memory_order_release);
    if (!(s->flags & CL48_SPIN) && sem_post(&w->bell)!=0) {
        atomic_store_explicit(&w->state,IDLE,memory_order_relaxed);
        ++s->stats.busy;
        return 0;
    }
    ++s->stats.dispatched;
    s->stats.offered_samples+=hi-lo;
    return 1;
}

static void emit_range(cl48 *s, float *const dst[], unsigned stride, unsigned m,
                       timeline clock, unsigned lo, unsigned hi, const float *result) {
    for (unsigned i=lo;i<hi;) {
        unsigned c=i/m, j=i%m, len=smaller(m-j,hi-i);
        float *out=dst[c]+j*stride;
        if (result) {
            if (stride==1) memcpy(out,result,len*sizeof(float));
            else cl_scatter(out,result,len,stride);
            result+=len;
        } else if (s->variable) {
            s->variable(out,stride,s->buffer+c*s->pitch,clock.r+clock.step*j,clock.step,len);
        } else if (!j && hi-i>=2*m) {
            s->pair(out,dst[c+1],stride,s->buffer+c*s->pitch,s->pitch,s->r,len);
            i+=len;
        } else {
            s->kernel(out,stride,s->buffer+c*s->pitch,s->r+160*j,len);
        }
        i+=len;
    }
}

static void parallel(cl48 *s, float *const dst[], unsigned stride, unsigned m, timeline clock) {
    unsigned total=s->channels*m, count=s->threads;
    /* The caller has no wakeup or cache handoff cost. Leave it a
       little more work so a healthy helper can finish on the first try. */
    unsigned reserve=smaller(total/4,64+total/16)/((count+1)/2);
    unsigned split=total-reserve;
    unsigned char sent[CL48_MAX_THREADS];
    for (unsigned k=0;k<count-1;k++)
        sent[k]=(unsigned char)offer(s,s->workers+k,split*k/count,split*(k+1)/count,m,clock);
    emit_range(s,dst,stride,m,clock,split*(count-1)/count,total,NULL);
    for (unsigned k=0;k<count-1;k++)
        if (!sent[k]) emit_range(s,dst,stride,m,clock,split*k/count,split*(k+1)/count,NULL);
    for (unsigned k=0;k<count-1;k++) {
        if (!sent[k]) continue;
        worker *w=s->workers+k;
        unsigned lo=split*k/count, hi=split*(k+1)/count, i=lo;
        /* Every failed probe makes forward progress locally. A late helper
           can still contribute the untouched suffix of this same job. */
        while (i<hi) {
            if (atomic_load_explicit(&w->state,memory_order_acquire)==DONE) {
                emit_range(s,dst,stride,m,clock,i,hi,w->result+(i-lo));
                s->stats.used_samples+=hi-i;
                ++s->stats.completed;
                break;
            }
            unsigned next=smaller(hi,i+64);
            emit_range(s,dst,stride,m,clock,i,next,NULL);
            i=next;
        }
        if (i==hi) ++s->stats.recomputed;
    }
}

static inline void stereo(float *restrict a, float *restrict b, const float *restrict in, unsigned n) {
    cl_stereo(a,b,in,n);
}

/* One bounded snapshot, independent of stream length or caller block
   size. Input and output may share storage because produced <= consumed. */
static size_t process(cl48 *s, float *io, float *const planes[], size_t frames) {
    if (!s || frames>SIZE_MAX/sizeof(float)/s->channels) return CL48_ERROR;
    if (!frames) return 0;
    unsigned C=s->channels, stride=io ? C : 1, H=s->taps-1;
    if (!io) {
        if (!planes) return CL48_ERROR;
        for (unsigned c=0;c<C;c++) if (!planes[c]) return CL48_ERROR;
    }
    unsigned saved=enter_fp(s->flags);
    size_t produced=0, consumed=0;
    float *dst[CL48_MAX_CHANNELS];
    while (consumed<frames) {
        unsigned n=frames-consumed>CL48_TILE ? CL48_TILE : (unsigned)(frames-consumed);
        unsigned m=(147*n+159-s->r)/160;
        if (stride==2) {
            stereo(s->buffer+H,s->buffer+s->pitch+H,io+consumed*2,n);
            dst[0]=io+produced*2;
            dst[1]=dst[0]+1;
        } else for (unsigned c=0;c<C;c++) {
            const float *in=io ? io+consumed*C+c : planes[c]+consumed;
            dst[c]=io ? io+produced*C+c : planes[c]+produced;
            float *x=s->buffer+c*s->pitch+H;
            if (stride==1) memcpy(x,in,n*sizeof(float));
            else cl_gather(x,in,n,stride);
        }
        if (s->threads>1 && C*m*s->taps >= s->threads*((s->flags&CL48_SPIN) ? 8192u : 65536u))
            parallel(s,dst,stride,m,(timeline){(uint64_t)s->r<<32,STEP_NOMINAL});
        else {
            unsigned c=0;
            for (;c+1<C;c+=2)
                s->pair(dst[c],dst[c+1],stride,s->buffer+c*s->pitch,s->pitch,s->r,m);
            if (c<C) s->kernel(dst[c],stride,s->buffer+c*s->pitch,s->r,m);
        }
        for (unsigned c=0;c<C;c++) {
            float *x=s->buffer+c*s->pitch;
            memmove(x,x+n,H*sizeof(float));
        }
        s->r+=160*m;
        s->r-=147*n;
        consumed+=n;
        produced+=m;
    }
    leave_fp(s->flags,saved);
    return produced;
}

size_t cl48_interleaved(cl48 *s, float *io, size_t n) { return process(s,io,NULL,n); }
size_t cl48_planar(cl48 *s, float *const planes[], size_t n) { return process(s,NULL,planes,n); }

#include "async_stream.inc"
