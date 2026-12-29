/* Single-owner event loop with a scripted request source. Each new burst
   starts after the previous burst completes. Idle periods block on an
   absolute monotonic deadline, including when there is no next arrival. */
#define _POSIX_C_SOURCE 200809L
#include "dispatch.h"
#include <errno.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#define CHECK(test) do { if (!(test)) { fprintf(stderr, "check failed: %s\n", #test); exit(1); } } while (0)

static const uint64_t sec = UINT64_C(1000000000);
static const CMPolicy policy = {4, 2000000}; /* 4 entries or 2 ms. */

static uint64_t clock_ns(void)
{
    struct timespec t;
    CHECK(clock_gettime(CLOCK_MONOTONIC, &t) == 0);
    return (uint64_t)t.tv_sec * sec + (uint64_t)t.tv_nsec;
}

static void sleep_until(uint64_t wake)
{
#ifdef __APPLE__
    for (;;) {
        uint64_t now = clock_ns();
        if (now >= wake) return;
        uint64_t left = wake - now;
        const struct timespec t = {(time_t)(left / sec), (long)(left % sec)};
        CHECK(nanosleep(&t, NULL) == 0 || errno == EINTR);
    }
#else
    const struct timespec t = {(time_t)(wake / sec), (long)(wake % sec)};
    int rc;
    do {
        rc = clock_nanosleep(CLOCK_MONOTONIC, TIMER_ABSTIME, &t, NULL);
    } while (rc == EINTR);
    CHECK(rc == 0);
#endif
}

/* One FIFO for this owner. A production source could register the same
   absolute wakeup alongside its input descriptor in an event loop. */
static const CMRequest requests[] = {
    {7, 11, true}, {0, 90, true}, {7, 0, false}, {8, 22, true},
    {8, 0, false},                       /* No new arrivals until expiry. */
    {7, 33, true}, {7, 0, false},        /* Second item arrives mid-wait. */
    {9, 55, false}, {7, 0, false}        /* End of input, drain immediately. */
};
static const CMResult expected[] = {
    {11, true}, {90, false}, {11, true}, {22, true},
    {22, true}, {33, true}, {33, true}, {55, false}, {33, true}
};
enum { N = sizeof requests / sizeof requests[0] };

int main(void)
{
    CHECK(pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, NULL) == 0);
    CMap *map = cm_create(4);
    CHECK(map);
    CMResult results[N];
    uint64_t arrived[N];
    size_t head = 0, tail = 0;

    while (head < N) {
        const uint64_t now = clock_ns();
        if (head == tail) {
            /* Admit the next burst. Its first timestamp is also the poll
               timestamp, so a quiet partial batch always arms its timer. */
            const size_t burst = head == 0 ? 4 : head == 7 ? 2 : 1;
            for (size_t i = 0; i < burst; ++i)
                arrived[tail++] = now;
        }
        if (tail == 6 && now >= arrived[5] + policy.age_ns / 4)
            arrived[tail++] = now;

        const uint64_t oldest = arrived[head];
        CMDecision d = cm_dispatch(map, requests + head, results + head,
                                   tail - head, oldest, now, policy, tail == N);
        if (d.trigger == CM_WAIT) {
            CHECK(d.take == 0 && d.delay_ns > 0);
            uint64_t wake = now + d.delay_ns;
            /* Even when a new request joins, the first deadline stays put. */
            CHECK(wake == oldest + policy.age_ns);
            if (tail == 6)
                wake = arrived[5] + policy.age_ns / 4;
            sleep_until(wake);
            continue; /* A late wakeup simply uses a fresh now. */
        }

        const CMTrigger reason = head == 0 ? CM_FULL : head == 7 ? CM_DRAIN : CM_AGE;
        CHECK(d.trigger == reason && d.take == tail - head && d.delay_ns == 0);
        printf("%s  %zu completed\n", reason == CM_FULL ? "full" :
               reason == CM_DRAIN ? "drain" : "age", d.take);
        for (size_t i = head; i < head + d.take; ++i) {
            const CMResult r = results[i];
            CHECK(r.ok == expected[i].ok && r.value == expected[i].value);
            printf("  %s %zu  %s  %zu\n", requests[i].put ? "put" : "get",
                   requests[i].key, r.ok ? "ok" : requests[i].put ? "denied" : "miss", r.value);
        }
        head += d.take;
    }
    cm_destroy(map);
    return 0;
}
