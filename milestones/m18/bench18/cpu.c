/* Reuse the exact stream, guard code and exported symbols of the growth test. */
#define main growth_main
#include "race.c"
#undef main

static u64 thread_time(void) {
    struct timespec stamp;
    CHECK(!clock_gettime(CLOCK_THREAD_CPUTIME_ID,&stamp));
    return (u64)stamp.tv_sec*1000000000+stamp.tv_nsec;
}
static __attribute__((always_inline)) inline void measure(unsigned which) {
    CMap *table=FN(which,create)(width);
    CHECK(table);
    for(unsigned i=0;i<PRE;++i)
        CHECK(FN(which,put)(table,pairs[i].key,pairs[i].value));
    FN(which,collect)(table);
    Op input[PERIOD];
    for(u64 j=0;j<PERIOD;++j)
        input[j]=mix(j+2*STREAM)%20 ? pairs[mix(j+5*STREAM)%limit] : (Op){mix(j+8*STREAM),0};
    u64 s=now(),a=thread_time();
    for(unsigned i=PRE;i<limit;++i)
        CHECK(FN(which,put)(table,pairs[i].key,pairs[i].value));
    u64 b=thread_time(),u=now();
    FN(which,collect)(table);
    CHECK(!FN(which,collect)(table));
    u64 h=0;
    for(unsigned i=0;i<limit;++i){
        size_t v=0;
        CHECK(FN(which,get)(table,pairs[i].key,&v)&&v==pairs[i].value);
        h=mix(h^v^pairs[i].key);
    }
    u64 t=now(),c=thread_time();
    for (unsigned n=0;n<READS;n+=GROUP) {
        CMGuard *g=FN(which,pin)(table);
        CHECK(g);
        const Op *block=&input[n%PERIOD];
        for(unsigned j=0;j<GROUP;++j){
            size_t v=0;
            bool ok=FN(which,lookup)(g,block[j].key,&v);
            CHECK(ok==(block[j].value!=0)&&v==block[j].value);
        }
        FN(which,unpin)(g);
    }
    u64 e=thread_time(),v=now();
    FN(which,destroy)(table);
    printf("%u %u %u %lu %lu %lu %lu %lu\n",width,limit,which,b-a,e-c,u-s,v-t,h);
}
int main(void) {
    for (unsigned i=0;i<END;++i) pairs[i]=(Op){mix(i+1),mix(i+1+STREAM)};
    while(scanf("%u%u%u",&width,&limit,&impl)==3){
        CHECK((width==16 && limit==STREAM)||(width==1 && limit==END));
        switch(impl){
        case M15:measure(M15);break;
        case M16:measure(M16);break;
        case M17:measure(M17);break;
        case FAST:measure(FAST);break;
        case SMALL:measure(SMALL);break;
        case M18:measure(M18);break;
        default:abort();
        }
    }
    CHECK(feof(stdin));
    return 0;
}
