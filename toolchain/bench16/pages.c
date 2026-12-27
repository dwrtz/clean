/* Separate, single-threaded diagnostic for page faults and post-collection
   storage. No changes to either compiled provider. Use the same key trace
   and linker wrappers as race.c, with an optional page-touch policy. */
#define _GNU_SOURCE
#include <stdbool.h>
#include <stddef.h>
#include <sys/resource.h>
#include <unistd.h>

static bool touch;
extern void *__real_malloc(size_t);
static void *instrumented(size_t);
#define __real_malloc instrumented
#define main race_main
#include "race.c"
#undef main
#undef __real_malloc

static void *instrumented(size_t size) {
    void *p=__real_malloc(size);
    CHECK(p);
    /* Fault in pages on the allocating thread before the implementation
       constructs or publishes this generation. Count this in the call. */
    if (touch) {
        volatile unsigned char *data=p;
        for (size_t i=0;i<size;i+=4096) data[i]=0;
        data[size-1]=0;
    }
    return p;
}

static long faults(void) {
    struct rusage usage;
    CHECK(!getrusage(RUSAGE_THREAD,&usage) && !usage.ru_majflt);
    return usage.ru_minflt;
}

static void profile(int memory) {
    static u64 faults_while[END];
    size_t (*sweep)(CMap *)=impl==M15 ? old_collect : cm_collect;
    bool (*put)(CMap *,size_t,size_t)=impl==M15 ? old_put : cm_put;
    bool (*get)(CMap *,size_t,size_t *)=impl==M15 ? old_get : cm_get;
    (void)reference();
    track=true;
    map=(impl==M15 ? old_create : cm_create)(width);
    CHECK(map);
    for (unsigned i=0;i<PRE;++i)
        CHECK(put(map,pairs[i].key,pairs[i].value));
    sweep(map);
    if (memory) {
        printf("%u %lu\n",PRE,bytes);
        for (unsigned i=PRE;i<END;++i) {
            CHECK(put(map,pairs[i].key,pairs[i].value));
            if (!(i&(i-1)) || !(i&(i+1)) || i+1==END) {
                sweep(map);
                printf("%u %lu\n",i+1,bytes);
            }
        }
    } else {
        /* Reserve output pages before taking deltas. */
        for (size_t j=0;j<END;j+=128) {
            ((volatile u64 *)cost)[j]=0;
            ((volatile u64 *)faults_while)[j]=0;
        }
        (void)now(); (void)faults();
        for (unsigned i=PRE;i<END;++i) {
            long a=faults();
            u64 t=now();
            CHECK(put(map,pairs[i].key,pairs[i].value));
            u64 elapsed=now()-t;
            long b=faults();
            CHECK(b>=a && elapsed);
            faults_while[i]=(u64)(b-a);
            cost[i]=elapsed;
        }
        /* Distributions grouped by phase and by presence of a fault. */
        static u64 group[END];
        for (unsigned p=0;p<PHASES;++p)
            for (unsigned f=0;f<2;++f) {
                size_t n=0;
                u64 total=0;
                for (unsigned i=PRE;i<END;++i) {
                    if (phase[i]==p && !!faults_while[i]==f) {
                        group[n++]=cost[i];
                        total+=faults_while[i];
                    }
                }
                qsort(group,n,sizeof *group,cmp);
                printf("%lu %lu",total,n ? group[n-1] : 0);
                for (size_t i=0;i<n;) {
                    size_t j=i+1;
                    while (j<n && group[i]==group[j]) ++j;
                    printf(" %lu %lu",group[i],j-i);
                    i=j;
                }
                putchar('\n');
            }
    }
    sweep(map);
    CHECK(alloc_events==allocated-1 && !memcmp(actual,expected,alloc_events*sizeof *actual));
    for (unsigned i=0;i<END;++i) {
        size_t v=0;
        CHECK(get(map,pairs[i].key,&v) && v==pairs[i].value);
    }
    (impl==M15 ? old_destroy : cm_destroy)(map);
    CHECK(!count && !bytes && allocated==released);
}

int main(int argc,char **argv) {
    CHECK(argc==5 && sysconf(_SC_PAGESIZE)==4096);
    cpu_set_t allowed;
    CHECK(!sched_getaffinity(0,sizeof allowed,&allowed));
    for (int i=0;i<CPU_SETSIZE;++i)
        if (CPU_ISSET(i,&allowed)) { bind_cpu(i); break; }
    CHECK(!pthread_setcancelstate(PTHREAD_CANCEL_DISABLE,NULL));
    width=atoi(argv[1]);
    impl=atoi(argv[2]);
    touch=atoi(argv[3]);
    CHECK((width==1 || width==16) && impl<=M16);
    for (unsigned i=0;i<END;++i)
        pairs[i]=(Op){mix(i+1),mix(i+1+END)};
    profile(atoi(argv[4]));
    return 0;
}
