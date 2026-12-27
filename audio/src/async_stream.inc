/* Shared translation unit with cl48.c so both APIs reuse the kernels,
   coefficient banks, scratch allocation and non-waiting worker protocol. */
_Static_assert(ATOMIC_LLONG_LOCK_FREE==2, "requires lock-free rejection counter");

struct cl48_async {
    cl48_async_config cfg;
    cl48 *dsp;
    float *ring;
    size_t bytes;
    /* Exactly one writer per cursor. The producer also raises lost.
       Playback acknowledges only after flushing all pre-gap frames. */
    _Alignas(64) _Atomic uint32_t written;
    atomic_uint lost;
    atomic_ullong rejected;
    _Alignas(64) _Atomic uint32_t read;
    cl48_async_stats stats;
    double integral;
    unsigned fade_in;
    float last[CL48_MAX_CHANNELS];
};

cl48_async_config cl48_async_defaults(unsigned channels) {
    return (cl48_async_config){
        .channels=channels,.threads=1,.quality=CL48_HIFI,
        .capacity=256,.target=96,.max_pull=32,.max_ppm=1000.0,
        .slew_ppm_s=500.0,.filter_s=0.2,.kp=24.0,.ki=7.0
    };
}

static uint64_t step_for(double ppm) {
    return (uint64_t)((double)STEP_NOMINAL*(1.0+ppm*1e-6)+0.5);
}

static int valid_async(const cl48_async_config *c) {
    if (!c || !stream_settings(c->channels,c->threads,c->quality,c->flags) ||
        !c->max_pull || c->max_pull>4096 || c->capacity<8 ||
        c->capacity>1048576 || (c->capacity & (c->capacity-1)) ||
        c->target>=c->capacity ||
        !(c->max_ppm>=0 && c->max_ppm<=2000) ||
        !(c->slew_ppm_s>0 && c->slew_ppm_s<=1e7) ||
        !(c->filter_s>=0 && c->filter_s<=60) ||
        !(c->kp>=0 && c->kp<=1e6) || !(c->ki>=0 && c->ki<=1e6)) return 0;
    uint64_t max_advance=(c->max_pull*step_for(c->max_ppm)+FRAME_UNIT-1)/FRAME_UNIT;
    const char *name=NULL;
    pair_fn pair=NULL;
    return c->target>=max_advance && select_kernel(c->flags,c->quality,&name,&pair)!=NULL;
}

cl48_async *cl48_async_create(const cl48_async_config *cfg) {
    if (!valid_async(cfg)) return NULL;
    size_t size=round64(sizeof(cl48_async)+cfg->channels*cfg->capacity*sizeof(float));
    cl48_async *s=aligned_alloc(64,size);
    if (!s) return NULL;
    memset(s,0,size);
    s->cfg=*cfg;
    s->ring=(float *)(s+1);
    s->dsp=create_stream(cfg->channels,cfg->threads,cfg->quality,cfg->flags,
                         smaller(ASYNC_TILE,cfg->max_pull));
    if (!s->dsp) { free(s); return NULL; }
    s->bytes=size+cl48_bytes(s->dsp);
    atomic_init(&s->read,0);
    atomic_init(&s->written,0);
    atomic_init(&s->lost,0);
    atomic_init(&s->rejected,0);
    s->stats.step=STEP_NOMINAL;
    s->stats.filtered_fill=cfg->target;
    return s;
}

void cl48_async_destroy(cl48_async *s) {
    if (s) {
        cl48_destroy(s->dsp);
        free(s);
    }
}

void cl48_async_reset(cl48_async *s) {
    if (!s) return;
    cl48_reset(s->dsp);
    atomic_store_explicit(&s->read,0,memory_order_relaxed);
    atomic_store_explicit(&s->written,0,memory_order_relaxed);
    atomic_store_explicit(&s->lost,0,memory_order_relaxed);
    atomic_store_explicit(&s->rejected,0,memory_order_relaxed);
    s->stats=(cl48_async_stats){.step=STEP_NOMINAL,.filtered_fill=s->cfg.target};
    s->integral=0;
    s->fade_in=0;
    memset(s->last,0,sizeof(s->last));
}

size_t cl48_async_bytes(const cl48_async *s) { return s ? s->bytes : 0; }
const char *cl48_async_backend(const cl48_async *s) { return s ? s->dsp->name : NULL; }
cl48_async_stats cl48_async_status(const cl48_async *s) {
    if (!s) return (cl48_async_stats){0};
    cl48_async_stats st=s->stats;
    st.rejected=atomic_load_explicit(&s->rejected,memory_order_relaxed);
    st.helpers=cl48_counters(s->dsp);
    return st;
}

static size_t enqueue(cl48_async *s, const float *io, const float *const planes[], size_t frames) {
    if (!s || frames>s->cfg.capacity) return CL48_ERROR;
    if (!frames) return 0;
    unsigned channels=s->cfg.channels, cap=s->cfg.capacity, n=(unsigned)frames;
    if (!io) {
        if (!planes) return CL48_ERROR;
        for (unsigned c=0;c<channels;c++) if (!planes[c]) return CL48_ERROR;
    }
    if (atomic_load_explicit(&s->lost,memory_order_acquire)) {
        atomic_fetch_add_explicit(&s->rejected,n,memory_order_relaxed);
        return 0;
    }
    uint32_t w=atomic_load_explicit(&s->written,memory_order_relaxed);
    uint32_t r=atomic_load_explicit(&s->read,memory_order_acquire);
    if (n>cap-(uint32_t)(w-r)) {
        atomic_fetch_add_explicit(&s->rejected,n,memory_order_relaxed);
        atomic_store_explicit(&s->lost,1,memory_order_release);
        return 0;
    }
    unsigned pos=w&(cap-1), first=smaller(n,cap-pos);
    if (io && channels==2) {
        stereo(s->ring+pos,s->ring+cap+pos,io,first);
        if (first<n) stereo(s->ring,s->ring+cap,io+2*first,n-first);
    } else for (unsigned c=0;c<channels;c++) {
        float *dst=s->ring+c*cap;
        if (!io || channels==1) {
            const float *p=io ? io : planes[c];
            memcpy(dst+pos,p,first*sizeof(float));
            if (first<n) memcpy(dst,p+first,(n-first)*sizeof(float));
        } else {
            for (unsigned i=0;i<n;i++) dst[(pos+i)&(cap-1)]=io[i*channels+c];
        }
    }
    atomic_store_explicit(&s->written,w+n,memory_order_release);
    return frames;
}
size_t cl48_async_push(cl48_async *s, const float *io, size_t n) { return enqueue(s,io,NULL,n); }
size_t cl48_async_push_planar(cl48_async *s, const float *const p[], size_t n) {
    return enqueue(s,NULL,p,n);
}

static double clamp_abs(double x, double max) { return x>max ? max : x< -max ? -max : x; }

/* Integral state is in ppm. Positive error raises input frames per output.
   Fractional cursor compensation removes the one-frame quantization ramp.
   Control time comes from the playback sample count. */
static void track(cl48_async *s, unsigned m) {
    const cl48_async_config *c=&s->cfg;
    cl48_async_stats *z=&s->stats;
    double dt=m/44100.0;
    double fill=z->before-(double)z->phase/FRAME_UNIT;
    z->filtered_fill+=dt/(c->filter_s+dt)*(fill-z->filtered_fill);
    double e=z->filtered_fill-c->target;
    double p=c->kp*e;
    double change=c->slew_ppm_s*dt;
    double candidate=clamp_abs(s->integral+e*c->ki*dt,c->max_ppm);
    double request=p+candidate;
    /* Conditional integration at both amplitude and slew limits. Allow
       unwinding whenever the error is driving back toward feasibility. */
    if (!((e>0 && (request>c->max_ppm || request>z->ppm+change)) ||
          (e<0 && (request< -c->max_ppm || request<z->ppm-change))))
        s->integral=candidate;
    double goal=clamp_abs(p+s->integral,c->max_ppm);
    z->ppm=clamp_abs(z->ppm+clamp_abs(goal-z->ppm,change),c->max_ppm);
    z->step=step_for(z->ppm);
}

/* The consumer snapshots only the input actually retired. Releasing the
   read cursor after the copy lets capture refill the ring during filtering. */
static void render_async(cl48_async *s, float *const out[], unsigned stride,
                         unsigned frames, uint32_t read) {
    cl48 *d=s->dsp;
    unsigned channels=d->channels, cap=s->cfg.capacity, h=d->taps-1;
    unsigned saved=enter_fp(d->flags);
    float *dst[CL48_MAX_CHANNELS];
    timeline clock={s->stats.phase,s->stats.step};
    for (unsigned offset=0;offset<frames;) {
        unsigned m=smaller(frames-offset,ASYNC_TILE);
        uint64_t end=clock.r+clock.step*m;
        unsigned n=(unsigned)(end/FRAME_UNIT);
        unsigned pos=read&(cap-1), first=smaller(n,cap-pos);
        for (unsigned c=0;c<channels;c++) {
            const float *src=s->ring+c*cap;
            float *x=d->buffer+c*d->pitch+h;
            memcpy(x,src+pos,first*sizeof(float));
            if (first<n) memcpy(x+first,src,(n-first)*sizeof(float));
            dst[c]=out[c]+offset*stride;
        }
        read+=n;
        atomic_store_explicit(&s->read,read,memory_order_release);
        if (d->threads>1 && channels*m*d->taps>=d->threads*((d->flags&CL48_SPIN)?4096u:32768u))
            parallel(d,dst,stride,m,clock);
        else for (unsigned c=0;c<channels;c++)
            d->variable(dst[c],stride,d->buffer+c*d->pitch,clock.r,clock.step,m);
        for (unsigned c=0;c<channels;c++) {
            float *x=d->buffer+c*d->pitch;
            memmove(x,x+n,h*sizeof(float));
        }
        clock.r=end%FRAME_UNIT;
        offset+=m;
    }
    s->stats.phase=clock.r;
    leave_fp(d->flags,saved);
}

enum { RAMP=32 };
static void conceal(cl48_async *s, float *const out[], unsigned stride, unsigned m) {
    unsigned count=smaller(m,RAMP);
    for (unsigned c=0;c<s->cfg.channels;c++) {
        for (unsigned i=0;i<count;i++)
            out[c][i*stride]=s->last[c]*((float)(count-1-i)/count);
        for (unsigned i=count;i<m;i++) out[c][i*stride]=0;
        s->last[c]=0;
    }
    s->stats.concealed+=m;
}
static void discontinuity(cl48_async *s, uint32_t w) {
    cl48_async_stats *z=&s->stats;
    atomic_store_explicit(&s->read,w,memory_order_release);
    z->discarded+=z->before;
    z->after=0;
    z->phase=0;
    z->step=STEP_NOMINAL;
    z->ppm=s->integral=0;
    z->filtered_fill=s->cfg.target;
    z->playing=0;
    s->fade_in=RAMP;
    memset(s->dsp->buffer,0,s->dsp->channels*s->dsp->pitch*sizeof(float));
}

static cl48_async_result dequeue(cl48_async *s, float *io, float *const planes[], size_t frames) {
    if (!s || frames>s->cfg.max_pull) return CL48_ASYNC_INVALID;
    if (!frames) return s->stats.playing ? CL48_ASYNC_AUDIO : CL48_ASYNC_PRIMING;
    unsigned channels=s->cfg.channels, stride=io ? channels : 1, m=(unsigned)frames;
    float *out[CL48_MAX_CHANNELS];
    if (!io && !planes) return CL48_ASYNC_INVALID;
    for (unsigned c=0;c<channels;c++) {
        out[c]=io ? io+c : planes[c];
        if (!out[c]) return CL48_ASYNC_INVALID;
    }
    cl48_async_stats *z=&s->stats;
    int lost=atomic_load_explicit(&s->lost,memory_order_acquire);
    uint32_t r=atomic_load_explicit(&s->read,memory_order_relaxed);
    uint32_t w=atomic_load_explicit(&s->written,memory_order_acquire);
    z->before=z->after=(uint32_t)(w-r);
    if (lost) {
        ++z->overruns;
        discontinuity(s,w);
        atomic_store_explicit(&s->lost,0,memory_order_release);
        conceal(s,out,stride,m);
        return CL48_ASYNC_OVERRUN;
    }
    if (!z->playing && z->before<s->cfg.target) {
        conceal(s,out,stride,m);
        return CL48_ASYNC_PRIMING;
    }
    z->playing=1;
    track(s,m);
    unsigned n=(unsigned)((z->phase+z->step*m)/FRAME_UNIT);
    if (n>z->before) {
        ++z->underruns;
        discontinuity(s,w);
        conceal(s,out,stride,m);
        return CL48_ASYNC_UNDERRUN;
    }
    render_async(s,out,stride,m,r);
    z->after-=n;
    z->consumed+=n;
    z->rendered+=m;
    unsigned count=smaller(s->fade_in,m);
    for (unsigned c=0;c<channels;c++) {
        for (unsigned i=0;i<count;i++)
            out[c][i*stride]*=(float)(RAMP-s->fade_in+i+1)/RAMP;
        s->last[c]=out[c][(m-1)*stride];
    }
    s->fade_in-=count;
    return CL48_ASYNC_AUDIO;
}
cl48_async_result cl48_async_pull(cl48_async *s, float *io, size_t m) {
    return dequeue(s,io,NULL,m);
}
cl48_async_result cl48_async_pull_planar(cl48_async *s, float *const p[], size_t m) {
    return dequeue(s,NULL,p,m);
}

#ifdef CL48_TEST
void cl48_async_test_wrap(cl48_async *s, uint32_t value) {
    atomic_store(&s->read,value);
    atomic_store(&s->written,value);
}
#endif
