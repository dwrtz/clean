/* Paired SQL benchmark on one Linux CPU. Prepare, populate, bind, validate
   and calibrate outside the trials. Each timed query includes step through
   SQLITE_DONE, the returned integer and reset. No private SQLite entry points. */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <inttypes.h>
#include <limits.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "sqlite3.h"

enum { PAIRS=12, TARGET_NS=100000000, MIB=1024*1024 };
enum workload { SOURCE_8K, SOURCE_LINES, MULTILINGUAL, TINY, BOUND_1M, BLOB_CONTROL, API_FILTER };
static const char *const labels[]={
    "source_8k","source_lines","multilingual","tiny","bound_1m","blob_control","api_filter"
};

#define API(X) X(libversion_number) X(open) X(close) X(errmsg) X(exec) \
    X(prepare_v2) X(bind_text) X(bind_blob) X(step) X(reset) X(finalize) \
    X(column_type) X(column_int64)

struct engine {
    const char *name;
    void *handle;
    sqlite3 *db;
    sqlite3_stmt *stmt;
#define FIELD(f) __typeof__(sqlite3_##f) *f;
    API(FIELD)
#undef FIELD
};

struct dataset {
    uint64_t rows,bytes;
    sqlite3_int64 expected;
};

static _Noreturn void fail(const char *where,const char *why) {
    fprintf(stderr,"%s: %s\n",where,why);
    exit(EXIT_FAILURE);
}

static int pin(void) {
#ifdef __APPLE__
    return -1;
#else
    cpu_set_t allowed,one;
    if (sched_getaffinity(0,sizeof allowed,&allowed)) {
        perror("sched_getaffinity");
        exit(EXIT_FAILURE);
    }
    for (int cpu=0;cpu<CPU_SETSIZE;++cpu) {
        if (!CPU_ISSET(cpu,&allowed)) continue;
        CPU_ZERO(&one);
        CPU_SET(cpu,&one);
        if (sched_setaffinity(0,sizeof one,&one)) {
            perror("sched_setaffinity");
            exit(EXIT_FAILURE);
        }
        return cpu;
    }
    fail("affinity","no allowed CPU");
#endif
}

static uint64_t now(clockid_t clock) {
    struct timespec t;
    if (clock_gettime(clock,&t)) fail("clock_gettime","clock unavailable");
    return (uint64_t)t.tv_sec*1000000000 + (uint64_t)t.tv_nsec;
}

static char *read_source(const char *file,size_t *len) {
    FILE *f=fopen(file,"rb");
    if (!f || fseek(f,0,SEEK_END)) fail(file,"cannot open or seek");
    long n=ftell(f);
    if (n<=0 || n>INT_MAX) fail(file,"expected a nonempty source file up to INT_MAX bytes");
    rewind(f);
    char *p=malloc((size_t)n+1);
    if (!p || fread(p,1,(size_t)n,f)!=(size_t)n || ferror(f) || fclose(f))
        fail(file,"cannot read source");
    if (memchr(p,0,(size_t)n)) fail(file,"embedded NUL in source");
    p[n]=0;
    *len=(size_t)n;
    return p;
}

static void load(struct engine *e,const char *file) {
    e->name=file;
    e->handle=dlopen(file,RTLD_LOCAL|RTLD_NOW);
    if (!e->handle) fail(file,dlerror());
#define LOAD(f) do { \
    void *addr=dlsym(e->handle,"sqlite3_" #f); \
    if (!addr) fail(file,"missing sqlite3_" #f); \
    _Static_assert(sizeof e->f==sizeof addr,"unsupported dlsym ABI"); \
    memcpy(&e->f,&addr,sizeof addr); \
} while (0);
    API(LOAD)
#undef LOAD
    if (e->libversion_number()!=SQLITE_VERSION_NUMBER)
        fail(file,"library version differs from sqlite3.h");
}

static void check(struct engine *e,int rc) {
    if (rc!=SQLITE_OK) fail(e->name,e->db ? e->errmsg(e->db) : "cannot open database");
}

static void prepare(struct engine *e,const char *sql) {
    check(e,e->prepare_v2(e->db,sql,-1,&e->stmt,NULL));
}

/* Expected SQL results are computed independently of either DSO. SQLite
   skips a run of continuation bytes after any byte with the high bit set. */
static size_t characters(const char *text,size_t n) {
    const unsigned char *s=(const unsigned char *)text;
    size_t result=0;
    for (size_t i=0;i<n && s[i];) {
        ++result;
        if (s[i++]>=128) while (i<n && (s[i]&0xc0)==0x80) ++i;
    }
    return result;
}

static void row(struct engine *pair,struct dataset *data,enum workload kind,
                const char *text,size_t n) {
    if (n>INT_MAX) fail("row","text too long");
    int blob=kind==BLOB_CONTROL;
    ++data->rows;
    data->bytes+=n;
    size_t length=blob ? n : characters(text,n);
    data->expected+=kind==API_FILTER ? (length>=512) : (sqlite3_int64)length;
    for (struct engine *e=pair;e<pair+2;++e) {
        int rc=blob ? e->bind_blob(e->stmt,1,text,(int)n,SQLITE_TRANSIENT)
                    : e->bind_text(e->stmt,1,text,(int)n,SQLITE_TRANSIENT);
        check(e,rc);
        if (kind==BOUND_1M) continue;
        if (e->step(e->stmt)!=SQLITE_DONE) fail(e->name,e->errmsg(e->db));
        check(e,e->reset(e->stmt));
    }
}

/* Keep complete UTF-8 sequences together at fixed-size cuts. Source lines
   retain their line terminators, so both source layouts cover every byte. */
static size_t cut(const char *s,size_t n,size_t target) {
    if (target>=n) return n;
    while (target && ((unsigned char)s[target]&0xc0)==0x80) --target;
    if (!target) fail("source","cannot cut at a UTF-8 boundary");
    return target;
}

static struct dataset setup(struct engine *pair,enum workload kind,const char *src,size_t n) {
    struct dataset data={0};
    for (struct engine *e=pair;e<pair+2;++e) {
        check(e,e->open(":memory:",&e->db));
        if (kind==BOUND_1M) prepare(e,"SELECT length(?1)");
        else {
            check(e,e->exec(e->db,"CREATE TABLE corpus(v); BEGIN",NULL,NULL,NULL));
            prepare(e,"INSERT INTO corpus VALUES(?1)");
        }
    }
    if (kind==BOUND_1M) {
        row(pair,&data,kind,src,cut(src,n,MIB));
    } else if (kind==API_FILTER) {
        /* One complete API reference comment per document, including both
           delimiters and all formatting, without the following newline. */
        const char *p=src;
        while ((p=strstr(p,"/*\n** CAPI3REF:"))) {
            const char *end=strstr(p+2,"*/");
            if (!end) fail("sqlite3.h","unterminated API reference comment");
            row(pair,&data,kind,p,(size_t)(end+2-p));
            p=end+2;
        }
        if (!data.expected || (uint64_t)data.expected==data.rows)
            fail("sqlite3.h","expected documents on both sides of the length filter");
    } else if (kind==MULTILINGUAL) {
        static const char *const parts[]={
            "The last train arrives tonight. ", "यह मेरी पहली यात्रा है। ",
            "明日の朝、海まで歩きます。", "السماء صافية هذا المساء. ",
            "¿Dónde está la estación? ", "Καλημέρα σε όλους! ",
            "새로운 도시를 탐험해요. ", "Пойдём домой пешком. ", "🌦️ 🚲 🌍 "
        };
        uint32_t seed=17;
        for (unsigned i=0;i<8192;++i) {
            char buffer[1024];
            size_t used=0,goal=256+i%640;
            while (used<goal) {
                seed=1664525u*seed+1013904223u;
                const char *s=parts[seed%(sizeof parts/sizeof *parts)];
                size_t len=strlen(s);
                if (len>sizeof buffer-used) fail("multilingual","row overflow");
                memcpy(buffer+used,s,len);
                used+=len;
            }
            row(pair,&data,kind,buffer,used);
        }
    } else if (kind==TINY) {
        static const char sample[]="alpha.beta-1234";
        for (unsigned i=0;i<131072;++i) row(pair,&data,kind,sample,i%sizeof sample);
    } else {
        for (size_t i=0;i<n;) {
            size_t len;
            if (kind==SOURCE_LINES) {
                const char *nl=memchr(src+i,'\n',n-i);
                len=nl ? (size_t)(nl-(src+i))+1 : n-i;
            } else len=cut(src+i,n-i,8192);
            row(pair,&data,kind,src+i,len);
            i+=len;
        }
    }
    if (kind!=BOUND_1M) {
        for (struct engine *e=pair;e<pair+2;++e) {
            check(e,e->finalize(e->stmt));
            check(e,e->exec(e->db,"COMMIT",NULL,NULL,NULL));
            prepare(e,kind==API_FILTER ? "SELECT count(*) FROM corpus WHERE length(v) >= 512"
                                       : "SELECT sum(length(v)) FROM corpus");
        }
    }
    return data;
}

struct duration { uint64_t wall,cpu; };

static struct duration measure(struct engine *e,unsigned reps,sqlite3_int64 expected) {
    uint64_t cpu=now(CLOCK_THREAD_CPUTIME_ID),start=now(CLOCK_MONOTONIC);
    for (unsigned i=0;i<reps;++i) {
        if (e->step(e->stmt)!=SQLITE_ROW) fail(e->name,e->errmsg(e->db));
        if (e->column_type(e->stmt,0)!=SQLITE_INTEGER || e->column_int64(e->stmt,0)!=expected)
            fail(e->name,"incorrect SQL checksum or type");
        if (e->step(e->stmt)!=SQLITE_DONE) fail(e->name,"expected exactly one row");
        check(e,e->reset(e->stmt));
    }
    uint64_t elapsed=now(CLOCK_MONOTONIC)-start;
    uint64_t running=now(CLOCK_THREAD_CPUTIME_ID)-cpu;
    if (!elapsed || !running) fail("benchmark","zero elapsed time");
    return (struct duration){elapsed,running};
}

/* Warm each engine and fix repetitions per half-sample for the entire
   case. Take the shortest of three probes to avoid shrinking the timing
   window after a scheduler interruption. No measured trials are dropped. */
static unsigned calibrate(struct engine *e,sqlite3_int64 expected) {
    measure(e,1,expected);
    for (unsigned reps=1;reps<=1u<<24;reps*=2) {
        uint64_t ns=measure(e,reps,expected).wall;
        if (ns<TARGET_NS/8) continue;
        for (int i=0;i<2;++i) {
            uint64_t probe=measure(e,reps,expected).wall;
            if (probe<ns) ns=probe;
        }
        if (ns<TARGET_NS/8) continue;
        uint64_t target=((uint64_t)(TARGET_NS/2)*reps+ns/2)/ns;
        return target ? (unsigned)target : 1;
    }
    fail("benchmark","calibration limit reached");
}

static int compare(const void *a,const void *b) {
    double x=*(const double *)a,y=*(const double *)b;
    return (x>y)-(x<y);
}

static double median(double values[PAIRS]) {
    qsort(values,PAIRS,sizeof *values,compare);
    return (values[PAIRS/2-1]+values[PAIRS/2])/2;
}

static void bench(struct engine *pair,enum workload kind,const char *src,size_t n) {
    struct dataset d=setup(pair,kind,src,n);
    unsigned reps[2];
    double costs[2][PAIRS],ratios[PAIRS],cpu_ratios[PAIRS];
    for (int i=0;i<2;++i) reps[i]=calibrate(&pair[i],d.expected);
    for (int i=0;i<PAIRS;++i) {
        int first=i%2;
        /* ABBA, then BAAB. Each arm spends equal time at the edges and
           in the middle across successive trials. */
        struct duration ns[2]={{0}};
        int order[]={first,1-first,1-first,first};
        for (int k=0;k<4;++k) {
            int j=order[k];
            struct duration sample=measure(&pair[j],reps[j],d.expected);
            ns[j].wall+=sample.wall;
            ns[j].cpu+=sample.cpu;
        }
        for (int j=0;j<2;++j) costs[j][i]=(double)ns[j].wall/(2*reps[j]);
        ratios[i]=costs[0][i]/costs[1][i];
        cpu_ratios[i]=((double)ns[0].cpu/reps[0])/((double)ns[1].cpu/reps[1]);
        printf("%s,%d,%s,%" PRIu64 ",%" PRIu64 ",%" PRId64 ",%u,%u,%" PRIu64
               ",%" PRIu64 ",%.3f,%.3f,%.6f,%" PRIu64 ",%" PRIu64 ",%.6f\n",
               labels[kind],i+1,first ? "candidate" : "upstream",d.rows,d.bytes,
               (int64_t)d.expected,2*reps[0],2*reps[1],ns[0].wall,ns[1].wall,
               costs[0][i],costs[1][i],ratios[i],ns[0].cpu,ns[1].cpu,cpu_ratios[i]);
    }
    double speedup=median(ratios);
    fprintf(stderr,"%-15s %7" PRIu64 " rows  %8" PRIu64 " bytes  %10.1f -> %10.1f ns/query"
                   "  paired median %.3fx  range %.3f..%.3fx  CPU %.3fx\n",
            labels[kind],d.rows,d.bytes,median(costs[0]),median(costs[1]),
            speedup,ratios[0],ratios[PAIRS-1],median(cpu_ratios));
    if (fflush(stdout)) fail("CSV","write failed");
    for (struct engine *e=pair;e<pair+2;++e) {
        check(e,e->finalize(e->stmt));
        check(e,e->close(e->db));
        e->db=NULL;
    }
}

int main(int argc,char **argv) {
    if (argc!=5) fail("usage","bench UPSTREAM.so CANDIDATE.so sqlite3.c sqlite3.h");
    int cpu=pin();
    struct engine pair[2]={0};
    load(&pair[0],argv[1]);
    load(&pair[1],argv[2]);
    size_t n,header_len;
    char *src=read_source(argv[3],&n);
    if (n<MIB) fail(argv[3],"expected an amalgamation of at least 1 MiB");
    char *header=read_source(argv[4],&header_len);
    fprintf(stderr,"SQLite %s, CPU %d, %d ABBA/BAAB pairs per case, target %d ms per arm\n"
                   "upstream %s, candidate %s\n",
            SQLITE_VERSION,cpu,PAIRS,TARGET_NS/1000000,argv[1],argv[2]);
    puts("case,pair,first,rows,bytes,checksum,upstream_reps,candidate_reps,"
         "upstream_ns,candidate_ns,upstream_ns_per_query,candidate_ns_per_query,paired_speedup,"
         "upstream_cpu_ns,candidate_cpu_ns,paired_cpu_speedup");
    for (int k=SOURCE_8K;k<=BLOB_CONTROL;++k) bench(pair,(enum workload)k,src,n);
    bench(pair,API_FILTER,header,header_len);
    free(header);
    free(src);
    for (int i=0;i<2;++i) if (dlclose(pair[i].handle)) fail(pair[i].name,dlerror());
    return 0;
}
