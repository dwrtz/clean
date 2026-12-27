/* Independent linear FIFO oracle, checked allocator and deterministic failures.
   Link only the ring object. The two functions here replace the production allocator. */
#include "ring.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { OWNERS=4, LIMIT=4096, RANDOM_STEPS=50000 };
enum Op { INIT, DESTROY, RESERVE, WRITE, READ, APPEND, OPS };
static const char *const names[]={"init","destroy","reserve","write","read","append"};
static Ring rings[OWNERS];
static struct Oracle {
    uint32_t *owned, values[LIMIT];
    size_t head,len,cap;
} ref[OWNERS];
static struct Plan {
    unsigned owner;
    enum Op op;
    size_t k,n,request;
    bool fail,called,release;
    uint32_t *fresh;
} plan;
static unsigned operations, counts[OPS], oom[OPS], allocated, released, live, peak;
static unsigned wrapped_reads, wrapped_writes, wrapped_growth, wrapped_appends;
static unsigned append_growth, append_inplace, invalid, null_zero, oversize;
#define SEED UINT32_C(0x5413ab15)
#define CHECK(c) do { if (!(c)) { \
    fprintf(stderr,"op %u %s owner %u k=%zu n=%zu requested=%zu inject=%u line %d: %s\n", \
        operations,names[plan.op],plan.owner,plan.k,plan.n,plan.request, \
        (unsigned)plan.fail,__LINE__,#c); exit(1); } } while (0)
static uint32_t state=SEED;
static uint32_t draw(void)
{
    state^=state<<13;
    state^=state>>17;
    state^=state<<5;
    return state;
}

uint32_t *alloc32(size_t n)
{
    CHECK(n && n==plan.request && !plan.called && n<=RING_LIMIT);
    plan.called=true;
    if (plan.fail) {
        ++oom[plan.op];
        return NULL;
    }
    CHECK(n<=LIMIT);
    uint32_t *p=malloc(n*sizeof(*p));
    CHECK(p);
    memset(p,(int)(allocated%251)+1,n*sizeof(*p));
    plan.fresh=p;
    ++allocated;
    if (++live>peak) peak=live;
    return p;
}

void release32(uint32_t *p)
{
    struct Oracle *m=&ref[plan.owner];
    CHECK(p && plan.release && live && p==m->owned);
    if (plan.op!=DESTROY) {
        CHECK(plan.called && !plan.fail && plan.fresh);
        CHECK(!memcmp(plan.fresh,m->values,m->len*sizeof(*p)));
    }
    plan.release=false;
    m->owned=NULL;
    --live;
    ++released;
    free(p);
}

static void check_all(void)
{
    unsigned owners=0;
    for (unsigned j=0;j<OWNERS;j++) {
        const Ring *r=&rings[j];
        const struct Oracle *m=&ref[j];
        CHECK(r->data==m->owned && r->head==m->head && r->len==m->len && r->cap==m->cap);
        CHECK(r->len<=r->cap && (r->cap==0)==(r->data==NULL));
        if (!r->data) continue;
        CHECK(r->head<r->cap);
        ++owners;
        for (unsigned k=0;k<j;k++) CHECK(ref[k].owned!=r->data);
        size_t first=r->cap-r->head;
        if (first>r->len) first=r->len;
        CHECK(!memcmp(r->data+r->head,m->values,first*sizeof(uint32_t)));
        CHECK(!memcmp(r->data,m->values+first,(r->len-first)*sizeof(uint32_t)));
    }
    CHECK(live==owners && live+released==allocated);
}

static uint32_t source[LIMIT+2], expected_src[LIMIT+2], output[LIMIT+2], expected_dst[LIMIT+2];
static uint32_t saved[LIMIT];

static void apply(unsigned j,enum Op op,size_t k,size_t n,bool fail)
{
    struct Oracle *m=&ref[j];
    Ring *r=&rings[j];
    plan=(struct Plan){.owner=j,.op=op,.k=k,.n=n,.fail=fail};
    ++operations;
    ++counts[op];
    size_t need=0;
    bool bad=false;
    if (op==RESERVE) {
        need=n;
        bad=n>RING_LIMIT;
    } else if (op==APPEND || op==WRITE) {
        bad=n>RING_LIMIT-m->len || (op==APPEND && (k>m->len || n>m->len-k));
        if (!bad) need=m->len+n;
    } else if (op==READ) bad=n>m->len;
    if (bad) {
        ++invalid;
        if (n>RING_LIMIT || (op==WRITE && n>RING_LIMIT-m->len)) ++oversize;
    }
    if (!bad && need>m->cap) {
        plan.request=4;
        while (plan.request<need) plan.request*=2;
    }
    bool grow=plan.request && !fail;
    bool expected=!bad && !(plan.request && fail);
    plan.release=m->owned && (op==DESTROY || grow);
    if (!expected && m->owned) memcpy(saved,m->owned,m->cap*sizeof(*saved));
    if (op==WRITE && n<=LIMIT) {
        for (size_t h=0;h<n;h++) source[1+h]=draw();
        memcpy(expected_src,source,sizeof(source));
    }
    if (op==READ) {
        memset(output,0xb6,sizeof(output));
        memcpy(expected_dst,output,sizeof(output));
        if (expected) memcpy(expected_dst+1,m->values,n*sizeof(*output));
    }

    bool ok=true;
    switch (op) {
        case INIT: {
            CHECK(!m->owned);
            uint32_t dummy=37;
            *r=(Ring){&dummy,0,1,1};
            ring_init(r);
            CHECK(dummy==37 && !r->data && !r->head && !r->len && !r->cap);
            break;
        }
        case DESTROY: ring_destroy(r); break;
        case RESERVE: ok=ring_reserve(r,n); break;
        case WRITE:
            CHECK(n<=LIMIT || bad);
            ok=ring_write(r,n ? source+1 : NULL,n);
            if (n<=LIMIT) CHECK(!memcmp(expected_src,source,sizeof(source)));
            break;
        case READ:
            CHECK(n<=LIMIT || bad);
            ok=ring_read(r,n ? output+1 : NULL,n);
            CHECK(!memcmp(output,expected_dst,sizeof(output)));
            break;
        case APPEND: ok=ring_append(r,k,n); break;
        default: CHECK(false);
    }
    CHECK(ok==expected && !plan.release && plan.called==(plan.request!=0));
    if (!expected && m->owned) CHECK(!memcmp(saved,m->owned,m->cap*sizeof(*saved)));
    if (ok && !n && (op==WRITE || op==READ)) ++null_zero;
    if (grow) {
        CHECK(!m->owned && plan.fresh);
        if (m->head+m->len>m->cap) ++wrapped_growth;
        m->cap=plan.request;
        m->head=0;
        m->owned=plan.fresh;
    }
    if (ok && op==DESTROY) m->len=m->head=m->cap=0;
    if (ok && op==READ && n) {
        if (m->head+n>m->cap) ++wrapped_reads;
        m->head=(m->head+n)%m->cap;
        m->len-=n;
        memmove(m->values,m->values+n,m->len*sizeof(*output));
    }
    if (ok && n && (op==WRITE || op==APPEND)) {
        CHECK(m->len+n<=m->cap && m->cap<=LIMIT);
        const bool split=(m->head+m->len)%m->cap+n>m->cap;
        if (op==APPEND) {
            if (grow) ++append_growth; else ++append_inplace;
            if (split || (m->head+k)%m->cap+n>m->cap) ++wrapped_appends;
            memcpy(m->values+m->len,m->values+k,n*sizeof(*output));
        } else {
            if (split) ++wrapped_writes;
            memcpy(m->values+m->len,source+1,n*sizeof(*output));
        }
        m->len+=n;
    }
    check_all();
}

static void boundaries(void)
{
    for (unsigned j=0;j<OWNERS;j++) {
        apply(j,INIT,0,0,false);
        apply(j,WRITE,0,0,false);
        apply(j,READ,0,0,false);
        apply(j,READ,0,1,false);
        apply(j,APPEND,0,0,false);
        apply(j,APPEND,1,0,false);
        apply(j,RESERVE,0,0,false);
        apply(j,RESERVE,0,1,true);
        apply(j,WRITE,0,7,true);
        apply(j,WRITE,0,7,false);
        apply(j,READ,0,5,false);
        apply(j,WRITE,0,5,false);
    }
    for (unsigned j=0;j<OWNERS;j++) {
        apply(j,APPEND,3,5,false);
        apply(j,APPEND,SIZE_MAX,0,false);
        apply(j,APPEND,1,SIZE_MAX,false);
        apply(j,APPEND,7,0,true);
        apply(j,READ,0,8,false);
        apply(j,WRITE,0,RING_LIMIT,false);
        apply(j,WRITE,0,SIZE_MAX,false);
        apply(j,RESERVE,0,RING_LIMIT,true);
        apply(j,RESERVE,0,RING_LIMIT+1,false);
        apply(j,RESERVE,0,SIZE_MAX,false);
        apply(j,WRITE,0,2,true);
        apply(j,APPEND,1,5,true);
        apply(j,APPEND,1,5,false);
        apply(j,READ,0,12,false);
        apply(j,APPEND,0,1,false);
        apply(j,WRITE,0,8,false);
        apply(j,APPEND,0,8,false);
        apply(j,READ,0,16,false);
        apply(j,DESTROY,0,0,false);
        apply(j,DESTROY,0,0,false);
    }
    for (size_t cap=4;cap<=LIMIT;cap*=2) {
        apply(0,RESERVE,0,cap,false);
        apply(0,WRITE,0,cap-1,false);
        apply(0,READ,0,cap-1,false);
        apply(0,WRITE,0,cap,false);
        apply(0,READ,0,cap,false);
    }
    apply(0,DESTROY,0,0,false);
}

int main(void)
{
    boundaries();
    for (unsigned t=0;t<RANDOM_STEPS;t++) {
        unsigned j=draw()%OWNERS;
        size_t len=ref[j].len;
        unsigned choice=draw()%100;
        enum Op op=choice<28 ? WRITE : choice<57 ? READ : choice<82 ? APPEND :
                   choice<94 ? RESERVE : DESTROY;
        size_t k=len ? draw()%(len+1) : 0;
        size_t n=draw()%65;
        if (op==APPEND && draw()%3!=0) n=draw()%(len-k+1);
        if (op==READ && draw()%2) n=draw()%(len+1);
        if (op==RESERVE) n=draw()%513;
        if (len+n>LIMIT) op=DESTROY;
        bool inject=(draw()%4u)==0;
        apply(j,op,k,n,inject);
    }
    for (unsigned j=0;j<OWNERS;j++) apply(j,DESTROY,0,0,false);
    CHECK(!live && allocated==released && peak==OWNERS+1);
    CHECK(wrapped_reads && wrapped_writes && wrapped_appends && wrapped_growth);
    CHECK(oom[WRITE] && oom[APPEND] && oom[RESERVE] && append_growth && append_inplace);
    printf("{\"status\":\"pass\",\"seed\":%u,\"owners\":%u,\"operations\":%u,"
           "\"random_steps\":%u,\"allocations\":%u,\"releases\":%u,\"live_blocks\":%u,"
           "\"peak_blocks\":%u,\"oversize_rejections\":%u,\"invalid_requests\":%u,"
           "\"null_zero\":%u,\"wrapped_reads\":%u,\"wrapped_writes\":%u,"
           "\"wrapped_appends\":%u,\"wrapped_growth\":%u,\"append_growth\":%u,"
           "\"append_inplace\":%u,\"injected_failures\":%u,\"failure_counts\":"
           "{\"write\":%u,\"reserve\":%u,\"append\":%u},\"operation_counts\":{",
           (unsigned)SEED,OWNERS,operations,RANDOM_STEPS,allocated,released,live,peak,
           oversize,invalid,null_zero,wrapped_reads,wrapped_writes,wrapped_appends,wrapped_growth,
           append_growth,append_inplace,oom[WRITE]+oom[RESERVE]+oom[APPEND],
           oom[WRITE],oom[RESERVE],oom[APPEND]);
    for (unsigned i=0;i<OPS;i++) printf("%s\"%s\":%u",i?",":"",names[i],counts[i]);
    puts("}}");
    return 0;
}
