/* Deterministic calls on real pthreads. In the audit build linker wrappers
   inject failures without modifying either submitted C object. */
#define _POSIX_C_SOURCE 200809L
#include "parallel_clip.h"
#include <errno.h>
#include <inttypes.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(x) do { if (!(x)) { fprintf(stderr,"failed at stress.c line %d (%s)\n", __LINE__, #x); abort(); } } while (0)
enum { LANES = 17, BORDER = 16, MAX_N = 2097161, JOB_BYTES = 48 };
enum Mode { NATURAL, EAGER, GATE };
static size_t input[MAX_N + 2*BORDER], output[MAX_N + 2*BORDER], original[MAX_N];
static size_t calls, words, clipped;
static uint64_t rng = UINT64_C(0xd101add50c012345);
static uint64_t digest = UINT64_C(0xd0a010a0cafefeed);

static uint64_t next_random(void)
{
    rng ^= rng << 13;
    rng ^= rng >> 7;
    rng ^= rng << 17;
    return rng;
}

static void mix(size_t word)
{
    digest = (digest ^ word) * UINT64_C(0x100000001b3);
}

#ifdef AUDIT
extern void *__real_malloc(size_t);
extern void __real_free(void *);
extern int __real_pthread_create(pthread_t *, const pthread_attr_t *, void *(*)(void *), void *);
extern int __real_pthread_join(pthread_t, void **);
extern size_t __real_clip_chunk(const size_t *, size_t *, size_t, size_t);

typedef struct {
    void *(*entry)(void *);
    void *arg;
    pthread_t id;
    size_t offset, len;
    int called;
    atomic_bool finished;
} Lane;
static Lane lanes[LANES];
static pthread_barrier_t ready;
static _Thread_local size_t child = SIZE_MAX;
/* Fixed before the first launch, read-only until the last join. */
static const size_t *src;
static size_t *dst;
static size_t threshold, width, prefix, fail_at;
static int deny_malloc;
static enum Mode mode;
/* Accessed only by the parent thread. Each lane instead writes its own
   called field, read by the parent after the corresponding join. */
static void *block;
static size_t allocations, frees, attempts, spawned, joined;
static size_t launches, joins, allocated, released, alloc_denials, thread_denials;
static size_t partial, gate_calls, eager_calls, activated, max_lanes, failure_mask;
static int watching;

void *__wrap_malloc(size_t bytes)
{
    if (child != SIZE_MAX || !watching) return __real_malloc(bytes);
    CHECK(width > 1 && !allocations && !block);
    CHECK(bytes == JOB_BYTES * (width-1));
    ++allocations;
    if (deny_malloc) {
        ++alloc_denials;
        return NULL;
    }
    block = __real_malloc(bytes);
    CHECK(block);
    ++allocated;
    return block;
}

void __wrap_free(void *p)
{
    if (child != SIZE_MAX || !watching) {
        __real_free(p);
        return;
    }
    CHECK(p && p == block && !frees);
    CHECK(spawned == prefix && joined == spawned && lanes[prefix].called);
    ++frees;
    ++released;
    __real_free(p);
    block = NULL;
}

static void *trampoline(void *token)
{
    Lane *lane = token;
    child = (size_t)(lane - lanes);
    void *r = lane->entry(lane->arg);
    atomic_store_explicit(&lane->finished, 1, memory_order_release);
    return r;
}

int __wrap_pthread_create(pthread_t *tid, const pthread_attr_t *attrs,
                          void *(*entry)(void *), void *arg)
{
    CHECK(child == SIZE_MAX && watching && block && !joined && attempts == spawned);
    CHECK(attempts < width-1 && attrs == NULL);
    CHECK(arg == (unsigned char *)block + JOB_BYTES * attempts);
    CHECK((void *)tid == arg);
    if (++attempts == fail_at) {
        ++thread_denials;
        partial += spawned > 0;
        failure_mask |= (size_t)1 << (attempts-1);
        return EAGAIN;
    }
    CHECK(spawned < prefix);
    Lane *lane = &lanes[spawned];
    lane->entry = entry;
    lane->arg = arg;
    CHECK(!__real_pthread_create(tid, attrs, trampoline, lane));
    lane->id = *tid;
    ++spawned;
    ++launches;
    if (mode == EAGER) {
        while (!atomic_load_explicit(&lane->finished, memory_order_acquire)) sched_yield();
    }
    return 0;
}

int __wrap_pthread_join(pthread_t tid, void **result)
{
    CHECK(child == SIZE_MAX && watching && block && spawned == prefix && joined < spawned);
    CHECK(lanes[prefix].called && pthread_equal(tid, lanes[joined].id));
    int rc = __real_pthread_join(tid, result);
    CHECK(rc == 0);
    CHECK(atomic_load_explicit(&lanes[joined].finished, memory_order_acquire));
    CHECK(lanes[joined].called);
    ++joined;
    ++joins;
    return rc;
}

size_t __wrap_clip_chunk(const size_t *in, size_t *out, size_t n, size_t ceiling)
{
    size_t id = child == SIZE_MAX ? prefix : child;
    CHECK(id <= prefix && id < LANES);
    Lane *lane = &lanes[id];
    CHECK(!lane->called && lane->len == n && n > 0 && threshold == ceiling);
    CHECK(in == src + lane->offset && out == dst + lane->offset);
    lane->called = 1;
    if (mode == GATE) {
        int rc = pthread_barrier_wait(&ready);
        CHECK(!rc || rc == PTHREAD_BARRIER_SERIAL_THREAD);
    }
    size_t answer = __real_clip_chunk(in, out, n, ceiling);
    CHECK(answer <= n);
    return answer;
}
#endif

static void trial(size_t n, size_t request, size_t ceiling, int nomem,
                  size_t fail, enum Mode scheduling, int null_empty)
{
    CHECK(n <= MAX_N);
    const size_t left = UINT64_C(0x4cddcdcdeedadfb0);
    const size_t right = UINT64_C(0x9de9be9bebadd999);
    size_t *in = input + BORDER, *out = output + BORDER;
    for (size_t j = 0; j < BORDER; ++j) {
        input[j] = output[j] = left;
        in[n+j] = out[n+j] = right;
    }
    size_t expected = 0;
    for (size_t j = 0; j < n; ++j) {
        size_t x = next_random();
        switch ((calls+j)%9) {
        case 0: x = 0; break;
        case 1: x = SIZE_MAX; break;
        case 2: x = ceiling; break;
        case 3: x = ceiling ? ceiling-1 : 0; break;
        case 4: x = ceiling < SIZE_MAX ? ceiling+1 : SIZE_MAX; break;
        default: break;
        }
        in[j] = original[j] = x;
        expected += x > ceiling;
        out[j] = ~(x > ceiling ? ceiling : x);
    }
    CHECK(!null_empty || !n);
#ifdef AUDIT
    src = in;
    dst = out;
    threshold = ceiling;
    width = request == 0 ? 1 : request;
    if (width > n) width = n;
    CHECK(width <= LANES);
    CHECK(!nomem || (width > 1 && !fail));
    CHECK(!fail || fail < width);
    fail_at = fail;
    deny_malloc = nomem;
    prefix = width <= 1 || nomem ? 0 : fail ? fail - 1 : width - 1;
    mode = scheduling;
    CHECK(!block);
    allocations = frees = attempts = spawned = joined = 0;
    size_t offset = 0;
    for (size_t j = 0; j <= prefix; ++j) {
        Lane *lane = &lanes[j];
        lane->called = 0;
        atomic_init(&lane->finished, 0);
        lane->offset = offset;
        /* Consume one chunk at a time, independently of the runtime's cut formula. */
        lane->len = j == prefix ? n - offset : n/width + (j < n%width);
        offset += lane->len;
    }
    CHECK(offset == n);
    if (mode == GATE) {
        CHECK(prefix && !pthread_barrier_init(&ready,NULL,(unsigned)(prefix+1)));
        ++gate_calls;
    }
    if (mode == EAGER) {
        CHECK(prefix);
        ++eager_calls;
    }
    watching = 1;
#else
    CHECK(!fail && !nomem && scheduling == NATURAL);
#endif
    size_t answer = parallel_clip(null_empty ? NULL : in, null_empty ? NULL : out,
                                  n, ceiling, request);
#ifdef AUDIT
    watching = 0;
    if (mode == GATE) CHECK(!pthread_barrier_destroy(&ready));
    CHECK(!block && allocations == (width > 1) && frees == (width > 1 && !nomem));
    CHECK(spawned == prefix && joined == prefix && attempts == prefix + (fail != 0));
    for (size_t j = 0; j <= prefix; ++j) {
        CHECK(lanes[j].called == (n != 0));
        activated += lanes[j].called;
    }
    if (n && prefix+1 > max_lanes) max_lanes = prefix+1;
#endif
    CHECK(answer == expected);
    words += n;
    clipped += answer;
    ++calls;
    mix(n);
    mix(request);
    mix(answer);
    for (size_t j = 0; j < n; ++j) {
        CHECK(in[j] == original[j]);
        CHECK(out[j] == (original[j] > ceiling ? ceiling : original[j]));
        mix(out[j]);
    }
    for (size_t j = 0; j < BORDER; ++j) {
        CHECK(input[j] == left && output[j] == left);
        CHECK(in[n+j] == right && out[n+j] == right);
    }
}

#define LEN(xs) (sizeof(xs)/sizeof((xs)[0]))
static void report(void)
{
    printf("{\"calls\":%zu,\"words\":%zu,\"clipped\":%zu,\"digest\":\"%016" PRIx64 "\"}",
           calls, words, clipped, digest);
}

int main(void)
{
    CHECK(!pthread_setcancelstate(PTHREAD_CANCEL_DISABLE,NULL));
    const size_t sizes[] = {0,1,2,3,4,5,7,8,9,13,15,16,17,18,23,31,32,33,63,64,65,127,
                            255,256,257,511,1000,1024,4099,32777};
    const size_t workers[] = {0,1,2,3,4,5,7,8,9,13,16,17,SIZE_MAX};
    const size_t caps[] = {0,1,2,15,UINT32_MAX,SIZE_MAX/2,SIZE_MAX-1,SIZE_MAX};
    for (size_t i = 0; i < LEN(sizes); ++i)
        for (size_t j = 0; j < LEN(workers); ++j) {
            if (workers[j] > LANES && sizes[i] > LANES) continue;
            trial(sizes[i],workers[j],caps[(i+j)%LEN(caps)],0,0,NATURAL,0);
            if (!sizes[i]) trial(0,workers[j],0,0,0,NATURAL,1);
        }
    for (size_t j = 0; j < 160; ++j) {
        size_t n = next_random() % 33333, w = next_random() % (LANES+1);
        size_t ceiling = next_random();
        trial(n,w,ceiling,0,0,NATURAL,0);
    }
    trial(MAX_N,1,SIZE_MAX,0,0,NATURAL,0);
    trial(MAX_N,9,SIZE_MAX/2,0,0,NATURAL,0);
    printf("{\"ordinary\":");
    report();
#ifdef AUDIT
    for (size_t w = 2; w <= LANES; ++w) {
        size_t n = 257;
        trial(n,w,next_random(),1,0,NATURAL,0);
        for (size_t fail = 1; fail < w; ++fail) {
            trial(n,w,next_random(),0,fail,NATURAL,0);
            if (fail > 1) {
                trial(n,w,next_random(),0,fail,EAGER,0);
                trial(n,w,next_random(),0,fail,GATE,0);
            }
        }
        trial(n,w,next_random(),0,0,GATE,0);
        trial(n,w,next_random(),0,0,EAGER,0);
    }
    trial(MAX_N,9,0,0,8,GATE,0);
    trial(17,SIZE_MAX,123,1,0,NATURAL,0);
    trial(17,SIZE_MAX,456,0,16,EAGER,0);
    CHECK(launches == joins && allocated == released);
    CHECK(failure_mask == ((size_t)1 << (LANES-1))-1);
    printf(",\"all\":");
    report();
    printf(",\"pthread_create_ok\":%zu,\"pthread_join_ok\":%zu,\"malloc_ok\":%zu,\"free_ok\":%zu,"
           "\"malloc_denied\":%zu,\"create_denied\":%zu,\"partial_denied\":%zu,"
           "\"denied_ordinals\":[1,%d],\"workers_tested_up_to\":%zu,\"slices\":%zu,"
           "\"gated\":%zu,\"eager\":%zu",launches,joins,allocated,released,alloc_denials,
           thread_denials,partial,LANES-1,max_lanes,activated,gate_calls,eager_calls);
#endif
    puts("}");
    return 0;
}
