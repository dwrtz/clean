/* Generate the finite search space, then successively halve the eligible
   field. Timing never touches the SQLite benchmark inputs. */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <inttypes.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { LIMIT = 12, TRIALS = 9 };
typedef int (*kernel)(const unsigned char *,int);

struct entry {
    int width, unroll;
    char name[32];
    void *handle;
    kernel scan;
    uint64_t samples[TRIALS], median;
};

static void fail(const char *message) {
    fprintf(stderr,"%s\n",message);
    exit(1);
}

static int available(int width) {
    switch (width) {
#ifdef __AVX512BW__
    case 64: return 1;
#endif
#ifdef __AVX2__
    case 32: return 1;
#endif
#if defined(__SSE2__) || defined(__aarch64__)
    case 16: return 1;
#endif
    default: return 0;
    }
}

static void emit(struct entry *e) {
    char file[64];
    snprintf(file,sizeof file,"%s.h",e->name);
    FILE *f=fopen(file,"w");
    if (!f) fail("cannot create candidate");
    if (fprintf(f,"#define CL_WIDTH %d\n#define CL_HINT _Pragma(\"GCC unroll %d\")\n"
                  "#include \"kernel.h\"\n#undef CL_HINT\n#undef CL_WIDTH\n",
                e->width,e->unroll)<0 || fclose(f)) fail("cannot write candidate");
}

static void load(struct entry *e) {
    char file[64];
    snprintf(file,sizeof file,"./%s.so",e->name);
    e->handle=dlopen(file,RTLD_NOW|RTLD_LOCAL);
    if (!e->handle) fail(dlerror());
    void *p=dlsym(e->handle,"measure");
    if (!p) fail("missing measure");
    _Static_assert(sizeof p==sizeof e->scan,"unexpected dlsym ABI");
    memcpy(&e->scan,&p,sizeof p);
}

/* Non-zero ASCII and 2/3/4-byte UTF-8, with 64 different start offsets
   and remainders. Every batch includes cache-resident and streaming spans. */
static unsigned char data[2][524288+128];
static const int sizes[]={8,256,4096,524288};
static const int repeats[]={1024,512,128,2};
static uint64_t bytes;

static void prepare(void) {
    static const unsigned char mix[]="Caf\xc3\xa9 \xe6\x9d\xb1\xe4\xba\xac \xf0\x9f\x8c\x8d ";
    for (size_t i=0;i<sizeof data[0];++i) {
        data[0][i]=' '+i%95;
        data[1][i]=mix[i%(sizeof mix-1)];
    }
    for (size_t i=0;i<sizeof sizes/sizeof *sizes;++i)
        for (int j=0;j<repeats[i];++j)
            bytes+=2*(sizes[i]+(j%64));
}

static uint64_t batch(kernel f,int seed) {
    uint64_t sum=0;
    for (int k=0;k<2;++k)
        for (size_t i=0;i<sizeof sizes/sizeof *sizes;++i)
            for (int j=0;j<repeats[i];++j)
                sum+=f(data[k]+((seed+17*j)&63),sizes[i]+j%64);
    return sum;
}

static int reference(const unsigned char *p,int n) {
    int i=0,total=0;
    while (i<n && p[i]) {
        ++total;
        if (p[i++]>=128)
            while (i<n && (p[i]&192)==128) ++i;
    }
    return total;
}

static uint64_t now(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID,&ts)) fail("no thread CPU clock");
    return (uint64_t)ts.tv_sec*1000000000+ts.tv_nsec;
}

static int compare(const void *a,const void *b) {
    uint64_t x=*(const uint64_t *)a,y=*(const uint64_t *)b;
    return (x>y)-(x<y);
}

static int rank(const void *a,const void *b) {
    const struct entry *x=a,*y=b;
    int delta=compare(&x->median,&y->median);
    return delta ? delta : strcmp(x->name,y->name);
}

static void search(struct entry *field,int n,const char *output) {
#ifdef __APPLE__
    int cpu=-1; /* macOS does not expose Linux CPU affinity */
#else
    cpu_set_t set;
    if (sched_getaffinity(0,sizeof set,&set)) fail("cannot read affinity");
    int cpu=0;
    while (cpu<CPU_SETSIZE && !CPU_ISSET(cpu,&set)) ++cpu;
    if (cpu==CPU_SETSIZE) fail("no allowed CPU");
    CPU_ZERO(&set);
    CPU_SET(cpu,&set);
    if (sched_setaffinity(0,sizeof set,&set)) fail("cannot pin tuner");
#endif
    prepare();
    uint64_t expected[64];
    for (int i=0;i<64;++i) expected[i]=batch(reference,i);
    for (int i=0;i<n;++i)
        for (int j=0;j<64;++j)
            if (batch(field[i].scan,j)!=expected[j]) fail("warmup mismatch");

    puts("round,candidate,trial,batches,bytes,thread_ns,checksum");
    for (int r=1;;++r) {
        int batches=1<<(r+1);
        for (int t=0;t<TRIALS;++t) {
            for (int j=0;j<n;++j) {
                struct entry *e=&field[(j+t)%n];
                uint64_t sum=0,check=0;
                int seed=7*t+3*r;
                for (int b=0;b<batches;++b) check+=expected[(seed+b)&63];
                uint64_t start=now();
                for (int b=0;b<batches;++b) sum+=batch(e->scan,seed+b);
                e->samples[t]=now()-start;
                if (sum!=check) fail("timing checksum mismatch");
                printf("%d,%s,%d,%d,%"PRIu64",%"PRIu64",%"PRIu64"\n",
                       r,e->name,t,batches,bytes*batches,e->samples[t],sum);
            }
        }
        for (int i=0;i<n;++i) {
            qsort(field[i].samples,TRIALS,sizeof(uint64_t),compare);
            field[i].median=field[i].samples[TRIALS/2];
        }
        qsort(field,n,sizeof *field,rank);
        fprintf(stderr,"round %d, %d candidates, best %s at %.2f GB/s on CPU %d\n",
                r,n,field->name,(double)bytes*batches/field->median,cpu);
        if (n<=2) break;
        n=(n+1)/2;
    }
    if (fflush(stdout)) fail("cannot save samples");
    FILE *f=fopen(output,"w");
    if (!f || fprintf(f,"%s\n",field->name)<0 || fclose(f)) fail("cannot save choice");
}

int main(int argc,char **argv) {
    if (argc!=2) fail("usage: tune --emit | --list | winner.txt");
    int emit_all=!strcmp(argv[1],"--emit"),list=!strcmp(argv[1],"--list");
    struct entry field[LIMIT]={0};
    int n=0;
    for (int w=16;w<=64;w*=2) {
        if (!emit_all && !available(w)) continue;
        for (int u=1;u<=8;u*=2) {
            if (n==LIMIT) fail("too many variants");
            struct entry *e=&field[n++];
            e->width=w;
            e->unroll=u;
            snprintf(e->name,sizeof e->name,"v%du%d",w,u);
            if (emit_all) emit(e);
            else if (list) puts(e->name);
            else load(e);
        }
    }
    if (!n) fail("requires NEON or SSE2");
    if (!emit_all && !list) {
        search(field,n,argv[1]);
        for (int i=0;i<n;++i) dlclose(field[i].handle);
    }
    return 0;
}
