/* Quiescent footprint audit. Count requested allocation bytes by symbol
   interposition on the same compiled map objects used for timings. */
#include "atomic_map.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern CMap *m13_create(size_t);
extern bool m13_get(CMap *,size_t,size_t *);
extern bool m13_put(CMap *,size_t,size_t);
extern void m13_destroy(CMap *);

extern void *__real_malloc(size_t);
extern void *__real_calloc(size_t,size_t);
extern void *__real_aligned_alloc(size_t,size_t);
extern void __real_free(void *);

#define CHECK(x) do { if (!(x)) { fprintf(stderr,"growth.c:%d %s\n",__LINE__,#x); abort(); } } while (0)
typedef struct { void *ptr; size_t bytes; } Block;
static Block blocks[4096];
static size_t live,bytes,peak,allocs,frees;
static bool tracking;

static void *record(void *ptr,size_t n) {
    if (!tracking) return ptr;
    CHECK(ptr && n && live < sizeof blocks/sizeof blocks[0]);
    for (size_t i=0;i<live;++i) CHECK(blocks[i].ptr!=ptr);
    blocks[live++]=(Block){ptr,n};
    ++allocs;
    bytes+=n;
    if (bytes>peak) peak=bytes;
    return ptr;
}
void *__wrap_malloc(size_t n) { return record(__real_malloc(n),n); }
void *__wrap_calloc(size_t count,size_t n) { return record(__real_calloc(count,n),count*n); }
void *__wrap_aligned_alloc(size_t a,size_t n) { return record(__real_aligned_alloc(a,n),n); }
void __wrap_free(void *ptr) {
    if (ptr && tracking) {
        size_t i=0;
        while (i<live && blocks[i].ptr!=ptr) ++i;
        CHECK(i<live && bytes>=blocks[i].bytes);
        bytes-=blocks[i].bytes;
        --live;
        blocks[i]=blocks[live];
        ++frees;
    }
    __real_free(ptr);
}
static uint64_t mix(uint64_t x) {
    x=(x^(x>>30))*UINT64_C(0xbf58476d1ce4e5b9);
    x=(x^(x>>27))*UINT64_C(0x94d049bb133111eb);
    return x^(x>>31);
}
static void mark(const char *stage, size_t count, size_t released) {
    tracking=false;
    CHECK(live==allocs-frees);
    printf("%s %zu %zu %zu %zu %zu %zu %zu\n",stage,count,live,bytes,peak,allocs,frees,released);
    tracking=true;
    peak=bytes;
}

static void audit(size_t width,unsigned modern) {
    CHECK(!live && !bytes);
    peak=allocs=frees=0;
    tracking=true;
    CMap *m=(modern ? cm_create : m13_create)(width);
    CHECK(m);
    bool (*get)(CMap *,size_t,size_t *)=modern ? cm_get : m13_get;
    bool (*put)(CMap *,size_t,size_t)=modern ? cm_put : m13_put;
    mark("empty",0,0);
    for (size_t i=1;i<=98304;++i) {
        CHECK(put(m,mix(i),i));
        if (i==7 || i==8 || i==1024) mark("insert",i,0);
        if (i!=49152 && i!=98304) continue;
        mark("grown",i,0);
        size_t removed=modern ? cm_collect(m) : 0;
        mark("compact",i,removed);
        CHECK(!modern || cm_collect(m)==0);
        size_t before=allocs;
        for (size_t j=1;j<=i;++j) {
            size_t value=0;
            CHECK(get(m,mix(j),&value) && value==j);
            CHECK(put(m,mix(j),~j) && get(m,mix(j),&value) && value==~j);
            CHECK(put(m,mix(j),j));
        }
        CHECK(allocs==before);
        mark("reused",i,0);
    }
    (modern ? cm_destroy : m13_destroy)(m);
    CHECK(!live && !bytes && allocs==frees);
    mark("destroy",0,0);
    tracking=false;
}

int main(void) {
    const size_t widths[]={1,16,256};
    for (unsigned w=0;w<3;++w)
        for (unsigned modern=0;modern<2;++modern) audit(widths[w],modern);
    return 0;
}
