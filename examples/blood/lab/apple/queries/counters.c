/* Separate, instrumented executable. Never substituted for a timed binary. */
#define main run_query
#include UNIT
#undef main
#include <libproc.h>
#include <sys/resource.h>
#include <inttypes.h>
#include <time.h>

static void read_counters(struct rusage_info_v4 *r) {
    if (proc_pid_rusage(getpid(),RUSAGE_INFO_V4,(rusage_info_t *)r)) {
        perror("proc_pid_rusage");
        exit(2);
    }
}

int main(int argc,char **argv) {
    struct rusage_info_v4 a,b;
    read_counters(&a);
    uint64_t start=clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW);
    int status=run_query(argc,argv);
    uint64_t elapsed=clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW)-start;
    read_counters(&b);
    fprintf(stderr,"%"PRIu64",%"PRIu64",%"PRIu64",%"PRIu64",%"PRIu64"\n",
            elapsed,b.ri_cycles-a.ri_cycles,b.ri_instructions-a.ri_instructions,
            b.ri_user_time-a.ri_user_time,b.ri_system_time-a.ri_system_time);
    return status;
}
