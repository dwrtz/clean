#include <stddef.h>
#include <stdlib.h>
#include <pthread.h>

extern size_t serial_clip(const size_t *, size_t *, size_t, size_t);

/* Independent per-call pthread implementation. Only timed valid launches
   are admitted. A refused launch or allocation invalidates the timing run. */
typedef struct {
    const size_t *src;
    size_t *dst;
    size_t len, ceiling, count;
    pthread_t thread;
} Job;

static void *clip_thread(void *ctx)
{
    Job *job = ctx;
    job->count = serial_clip(job->src, job->dst, job->len, job->ceiling);
    return NULL;
}

size_t manual_clip(const size_t *src, size_t *dst, size_t n,
                   size_t ceiling, size_t workers)
{
    if (workers <= 1 || n < 2)
        return serial_clip(src, dst, n, ceiling);
    if (workers > n) workers = n;
    Job *jobs = malloc((workers - 1) * sizeof *jobs);
    if (!jobs) abort();
    size_t pos = 0;
    const size_t chunk = n / workers, remainder = n % workers;
    for (size_t i = 0; i < workers - 1; ++i) {
        size_t length = chunk + (i < remainder);
        jobs[i].src = src + pos;
        jobs[i].dst = dst + pos;
        jobs[i].len = length;
        jobs[i].ceiling = ceiling;
        if (pthread_create(&jobs[i].thread, NULL, clip_thread, &jobs[i]))
            abort();
        pos += length;
    }
    size_t total = serial_clip(src + pos, dst + pos, n - pos, ceiling);
    for (size_t i = 0; i < workers - 1; ++i) {
        if (pthread_join(jobs[i].thread, NULL)) abort();
        total += jobs[i].count;
    }
    free(jobs);
    return total;
}
