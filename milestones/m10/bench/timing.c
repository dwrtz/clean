#define _GNU_SOURCE
#include <pthread.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define REQUIRE(x) do { if (!(x)) { fprintf(stderr, "line %d failed %s\n", __LINE__, #x); exit(1); } } while (0)
_Static_assert(sizeof(size_t) == 8, "64-bit words required");
extern size_t serial_clip(const size_t *, size_t *, size_t, size_t);
extern size_t parallel_clip(const size_t *, size_t *, size_t, size_t, size_t);
extern size_t manual_clip(const size_t *, size_t *, size_t, size_t, size_t);
typedef size_t (*Clip)(const size_t *, size_t *, size_t, size_t, size_t);

/* Only the caller spawns threads in either implementation. Count successful
   creates to reject any timing block containing fallback. */
static size_t spawned;
extern int __real_pthread_create(pthread_t *, const pthread_attr_t *, void *(*)(void *), void *);
int __wrap_pthread_create(pthread_t *id, const pthread_attr_t *attr, void *(*fn)(void *), void *ctx)
{
    int err = __real_pthread_create(id, attr, fn, ctx);
    if (!err) ++spawned;
    return err;
}

static size_t serial_adapter(const size_t *src, size_t *dst, size_t n, size_t lim, size_t w)
{
    (void)w;
    return serial_clip(src, dst, n, lim);
}

static uint64_t clock_ns(void)
{
    struct timespec t;
    REQUIRE(clock_gettime(CLOCK_MONOTONIC_RAW, &t) == 0);
    return (uint64_t)t.tv_sec*1000000000 + t.tv_nsec;
}

static uint64_t next_word(uint64_t *state)
{
    uint64_t x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return *state = x;
}

static void pin(int width, const cpu_set_t *allowed)
{
    cpu_set_t selected;
    CPU_ZERO(&selected);
    for (int i=0; i<CPU_SETSIZE && CPU_COUNT(&selected)<width; ++i)
        if (CPU_ISSET(i,allowed)) CPU_SET(i,&selected);
    REQUIRE(CPU_COUNT(&selected)==width);
    REQUIRE(sched_setaffinity(0,sizeof selected,&selected)==0);
}

int main(void)
{
    cpu_set_t allowed;
    REQUIRE(sched_getaffinity(0,sizeof allowed,&allowed)==0);
    pin(1,&allowed);
    const size_t max_n = 4194304, ceiling = SIZE_MAX/2;
    size_t *src = aligned_alloc(64,max_n*sizeof *src);
    size_t *dst = aligned_alloc(64,max_n*sizeof *dst);
    REQUIRE(src && dst);
    uint64_t state = 927651025;
    for (size_t i = 0; i < max_n; ++i) src[i] = next_word(&state);
    src[0] = 0; src[1] = ceiling; src[2] = ceiling+1; src[3] = SIZE_MAX;
    memset(dst, 0, max_n*sizeof *dst);
    const Clip alg[] = {serial_adapter, manual_clip, parallel_clip};
    int impl, w;
    size_t n, reps;
    while (scanf("%d %zu %d %zu",&impl,&n,&w,&reps)==4) {
        REQUIRE(0<=impl && impl<=2 && 1<=w && w<=9 && (impl || w==1));
        REQUIRE(4<=n && n<=max_n && reps>0 && reps<=1000000);
        pin(w,&allowed);
        Clip call = alg[impl];
        memset(dst, 0xff, n*sizeof *dst);
        spawned = 0;
        size_t count = 0;
        int first = sched_getcpu();
        uint64_t start = clock_ns();
        for (size_t rep = 0; rep < reps; ++rep)
            count += call(src,dst,n,ceiling,(size_t)w);
        uint64_t elapsed = clock_ns()-start;
        int last = sched_getcpu();
        REQUIRE(elapsed>0 && spawned==reps*(w-1));
        size_t expected = 0, checksum = 0;
        for (size_t i = 0; i < n; ++i) {
            size_t x = src[i];
            if (x > ceiling) { ++expected; x = ceiling; }
            REQUIRE(dst[i]==x);
            checksum += dst[i];
        }
        REQUIRE(expected*reps==count);
        printf("%zu %zu %zu %zu %d %d\n",(size_t)elapsed,spawned,expected,checksum,first,last);
        fflush(stdout);
    }
    REQUIRE(feof(stdin));
    free(src);
    free(dst);
    return 0;
}
