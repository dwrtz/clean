/* Diagnostics only. No two workers write to the same row. Record elapsed
   time inside the calls and preserve readdir's errno contract. */
#include <time.h>
enum operation { SUBDIR, STREAM, ENTRY, DUPLICATE, FINISH, OPEN_FILE, READ_FILE, CLOSE_FILE, NOPS };
struct measurement { unsigned long long ns,calls; };
static struct measurement measurements[TREE_THREADS+1][NOPS];
static atomic_int next_row;
static _Thread_local int row_id;

static unsigned long long stamp(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC_RAW,&t)) abort();
    return t.tv_sec*1000000000ULL+t.tv_nsec;
}

#define MEASURE(op,expr) ({                                  \
    int saved_errno=errno;                                   \
    unsigned long long start_ns=stamp();                     \
    errno=saved_errno;                                       \
    __auto_type answer=(expr);                              \
    saved_errno=errno;                                       \
    unsigned long long elapsed_ns=stamp()-start_ns;          \
    measurements[row_id][op].ns+=elapsed_ns;                 \
    ++measurements[row_id][op].calls;                        \
    errno=saved_errno;                                       \
    answer;                                                  \
})

static void dump_calls(int workers) {
    fprintf(stderr,"%d",workers);
    for (int j=0;j<NOPS;++j) {
        unsigned long long sum=0,n=0;
        for (int i=0;i<=workers;++i) {
            sum+=measurements[i][j].ns;
            n+=measurements[i][j].calls;
        }
        fprintf(stderr,",%llu,%llu",sum,n);
    }
    fputc('\n',stderr);
}
