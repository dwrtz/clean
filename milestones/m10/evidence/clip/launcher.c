/* Generated from the CLean fork-join profile. Lengths count size_t words.
   The input, output and private metadata are distinct live objects. */
#include <pthread.h>
#include <stdint.h>
#include <stdlib.h>

extern size_t clip_chunk(const size_t *, size_t *, size_t, size_t);

typedef struct {
    pthread_t thread;
    const size_t *src;
    size_t *dst;
    size_t len;
    size_t param;
    size_t result;
} Job;
_Static_assert(sizeof(size_t) == 8 && sizeof(Job) == 48, "unsupported ABI");

static void *run_job(void *arg)
{
    Job *job = arg;
    job->result = clip_chunk(job->src, job->dst, job->len, job->param);
    return NULL;
}

size_t parallel_clip(const size_t *src, size_t *dst, size_t n,
               size_t param, size_t workers)
{
    if (n == 0)
        return 0;
    size_t w = workers == 0 ? 1 : workers;
    if (w > n)
        w = n;
    if (w == 1 || w - 1 > SIZE_MAX / sizeof(Job))
        return clip_chunk(src, dst, n, param);

    Job *jobs = malloc((w - 1) * sizeof(Job));
    if (!jobs)
        return clip_chunk(src, dst, n, param);

    const size_t q = n / w, r = n % w;
    size_t s = 0, base = 0;
    while (s < w - 1) {
        const size_t next = (s+1) * q + ((s+1) < r ? (s+1) : r);
        Job *job = &jobs[s];
        job->src = src + base;
        job->dst = dst + base;
        job->len = next - base;
        job->param = param;
        if (pthread_create(&job->thread, NULL, run_job, job) != 0)
            break;
        base = next;
        ++s;
    }
    /* The caller covers its own slice plus every unstarted slice. */
    size_t total = clip_chunk(src + base, dst + base, n - base, param);
    for (size_t j = 0; j < s; ++j) {
        if (pthread_join(jobs[j].thread, NULL) != 0)
            abort();
        total += jobs[j].result;
    }
    free(jobs);
    return total;
}
