/* Score complete, paired CLI processes. Run in build/ with a fresh job
   directory. The only timing inputs to the holdout stage are two frozen
   executables. The judge also works offline on the saved CSV files. */
#include "../lab/command.h"
#include "workloads.h"
#include <math.h>
#ifdef REPLAY
#include "../policy.c"
#else
#include "Policy/checked.c"
#endif

enum { NCASE = 4, SCREEN = 6, RACE = 14, HOLDOUT = 24 };
static const char columns[] =
    "workload,pair,first,base_ns,candidate_ns,base_cpu_us,candidate_cpu_us,stdout_bytes\n";

static int order(int i, int r) { return (i+r)%2; }

static void oracle_path(char *path, size_t cap, const char *dir, const char *id) {
    int n = snprintf(path, cap, "%s/%s.stdout", dir, id);
    require(n > 0 && (size_t)n < cap, "oracle path");
}

/* Only profile runs consume an instrumented executable. No holdout
   command may be passed to the profile generator. */
static void prepare(const struct workload *cases, const char *binary,
                    const char *dir, int profile) {
    set_cpu();
    for (int i = 0; i < NCASE; ++i) {
        struct observation o = execute(&cases[i], binary, profile, observed);
        require(o.bytes > 0, "empty reference or profile output");
        if (!profile) {
            char path[4096];
            oracle_path(path, sizeof path, dir, cases[i].id);
            FILE *f = fopen(path,"wb");
            require(f && fwrite(observed,1,o.bytes,f) == o.bytes && !fclose(f), "oracle write");
        }
    }
}

static void sample(const struct workload *cases, int pairs, const char *dir,
                   const char *baseline, const char *candidate) {
    set_cpu();
    fputs(columns,stdout);
    for (int i = 0; i < NCASE; ++i) {
        const struct workload *w = &cases[i];
        char path[4096];
        oracle_path(path, sizeof path, dir, w->id);
        FILE *f = fopen(path,"rb");
        require(f != NULL, "oracle missing");
        size_t bytes = fread(reference,1,CAP,f);
        require(bytes && bytes < CAP && !ferror(f) && !fclose(f), "oracle read");
        for (int r = -2; r < pairs; ++r) {
            struct observation pair[2];
            int first = order(i,r+2);
            for (int pos = 0; pos < 2; ++pos) {
                int t = first ^ pos;
                pair[t] = execute(w, t ? candidate : baseline, 1, observed);
                if (pair[t].bytes != bytes || memcmp(reference,observed,bytes)) {
                    fprintf(stderr,"%s: wrong output from %s, pair %d\n",
                            w->id,t ? candidate : baseline,r);
                    exit(1);
                }
            }
            if (r >= 0)
                printf("%s,%d,%d,%"PRIu64",%"PRIu64",%"PRIu64",%"PRIu64",%zu\n",
                       w->id,r,first,pair[0].wall_ns,pair[1].wall_ns,
                       pair[0].cpu_us,pair[1].cpu_us,bytes);
        }
    }
}

static int cmp(const void *x, const void *y) {
    double a = *(const double *)x, b = *(const double *)y;
    return (a>b)-(a<b);
}

static double median(double *sample, int n) {
    qsort(sample,(size_t)n,sizeof *sample,cmp);
    return (sample[n/2-1]+sample[n/2])/2;
}

static uint64_t bp(double ratio) {
    require(isfinite(ratio) && ratio > 0 && ratio < 1e10, "invalid ratio");
    /* Avoid rounding down an exact integer through exp(log(x)). */
    return (uint64_t)floor(10000.0 * ratio + 1e-8);
}

static void judge(const struct workload *cases, int pairs, int verbose) {
    char line[320];
    require(fgets(line,sizeof line,stdin) && !strcmp(line,columns), "sample header");
    double log_wall = 0, log_cpu = 0, worst = INFINITY;
    unsigned wins = 0;
    for (int i = 0; i < NCASE; ++i) {
        double wall[HOLDOUT], cpu_time[HOLDOUT], base[HOLDOUT], trial[HOLDOUT];
        size_t expected = 0;
        int hits = 0;
        for (int r = 0; r < pairs; ++r) {
            char id[48], end;
            unsigned index, first;
            uint64_t a,b,x,y;
            size_t bytes;
            require(fgets(line,sizeof line,stdin) && !strstr(line,",-"),
                    "truncated sample");
            require(sscanf(line,"%47[^,],%u,%u,%"SCNu64",%"SCNu64",%"SCNu64",%"SCNu64",%zu%c",
                           id,&index,&first,&a,&b,&x,&y,&bytes,&end) == 9 && end == '\n' &&
                    !strcmp(id,cases[i].id) && index == (unsigned)r &&
                    first == (unsigned)order(i,r) && a && b && x && y &&
                    bytes && bytes < CAP && (!expected || bytes == expected), "invalid sample");
            expected = bytes;
            base[r] = (double)a;
            trial[r] = (double)b;
            wall[r] = (double)a/b;
            cpu_time[r] = (double)x/y;
            hits += b < a;
        }
        double w = median(wall,pairs), c = median(cpu_time,pairs);
        log_wall += log(w);
        log_cpu += log(c);
        if (w < worst) worst = w;
        wins += hits;
        if (verbose) printf("%-16s %8.3f %8.3f %7.3fx %7.3fx %2d/%d\n",
                            cases[i].id,median(base,pairs)/1e6,median(trial,pairs)/1e6,w,c,hits,pairs);
    }
    require(getchar() == EOF && !ferror(stdin),"extra sample");
    double wall = exp(log_wall/NCASE), cpu_ratio = exp(log_cpu/NCASE);
    int accept = pairs == HOLDOUT && cl_promote(bp(wall),bp(cpu_ratio),bp(worst),wins);
    if (verbose)
        printf("Overall %.3fx wall, %.3fx CPU, %.3fx worst, %u/%d wins, %s\n",
               wall,cpu_ratio,worst,wins,NCASE*pairs,accept ? "PROMOTE" : "KEEP");
    else printf("%.9f %.9f %.9f %u %s\n",wall,cpu_ratio,worst,wins,
                pairs != HOLDOUT ? "TRAIN" : accept ? "PROMOTE" : "KEEP");
}

/* New queries for checking agent-directed tree optimizations. Keep them
   out of both the compiler profiles and the single-file plan search. */
static const struct workload trees[NCASE] = {
    {"structures", TREE, {"-n", "pub struct ", "corpus/compiler"}},
    {"unreachable", TREE, {"-n", "unreachable", "corpus/compiler"}},
    {"returns", TREE, {"-c", "return ", "corpus/compiler"}},
    {"tiny-common", TREE, {"-c", "gamma ", "corpus/tree"}}
};

/* The worker experiment runs in a private directory. Only screening
   sees the compiler corpus. Each confirmation topology gets a new
   tree generated after the binary pair has been frozen. */
static const struct workload queues[2][NCASE] = {
    {
        {"public", TREE, {"-n", "pub fn", "compiler"}},
        {"rare", TREE, {"-n", "VM_MAX_BYTES", "compiler"}},
        {"flat", TREE, {"-n", "pub fn", "flat"}},
        {"skew", TREE, {"-n", "pub fn", "skew"}}
    },
    {
        {"wide", TREE, {"-n", "pub fn", "wide"}},
        {"nested", TREE, {"-n", "VM_MAX_BYTES", "nested"}},
        {"flat", TREE, {"-n", "Lineage", "flat"}},
        {"skew", TREE, {"-n", "pub struct ", "skew"}}
    }
};

int main(int argc, char **argv) {
    require(argc >= 4, "expected action, tool, phase");
    int jq = !strcmp(argv[2],"cjq");
    int tree = !strcmp(argv[2],"tree");
    int queue = !strcmp(argv[2],"queue");
    require(tree || queue || jq || !strcmp(argv[2],"cgrep"), "tool");
    int n = !strcmp(argv[3],"screen") ? SCREEN : !strcmp(argv[3],"race") ? RACE :
            !strcmp(argv[3],"holdout") ? HOLDOUT : 0;
    require(n && (!tree || n == HOLDOUT), "phase");
    const char *set = getenv("TUNE_SET");
    int latest = !set || !strcmp(set,"latest");
    require(latest || !strcmp(set,"initial"), "TUNE_SET");
    const struct workload *cases = jq && latest ? refined[n == HOLDOUT] : tasks[n == HOLDOUT][jq];
    if (tree) cases = trees;
    if (queue) cases = queues[n == HOLDOUT];
    if (!strcmp(argv[1],"profile") && n == SCREEN && argc == 5)
        prepare(cases,argv[4],NULL,1);
    else if (!strcmp(argv[1],"oracle") && argc == 6)
        prepare(cases,argv[4],argv[5],0);
    else if (!strcmp(argv[1],"sample") && argc == 7)
        sample(cases,n,argv[4],argv[5],argv[6]);
    else if (!strcmp(argv[1],"judge") && argc == 4)
        judge(cases,n,0);
    else if (!strcmp(argv[1],"report") && n == HOLDOUT && argc == 4)
        judge(cases,n,1);
    else require(0,"action or argument count");
    require(fflush(stdout) == 0, "write output");
    return 0;
}
