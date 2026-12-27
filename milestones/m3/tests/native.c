/* Test allocator and independent reference sequences. Link with vec.o alone.
   This file deliberately overrides both allocation functions. */
#include "vec.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { OWNERS = 4, LIMIT = 8192, STEPS = 50000 };
#define MAX_ELEMS (SIZE_MAX / sizeof(uint32_t))
#define SEED UINT32_C(0x4d330001)
enum Op { INIT, DESTROY, RESERVE, RESIZE, PUSH, POP, OPS };
static const char *const names[OPS] = {"init","destroy","reserve","resize","push","pop"};
static Vec actual[OWNERS];
static struct oracle {
    size_t len, cap;
    uint32_t values[LIMIT];
    uint32_t *live;
} ref[OWNERS];
static struct plan {
    enum Op op;
    size_t owner, count, request;
    bool inject, called, release_due;
    uint32_t *fresh;
} plan;
static unsigned operations, steps[OPS], allocations, releases, live, peak;
static unsigned injected[OPS], oversized, empty_pops;
static uint32_t rng = SEED;

static void fail(const char *condition, int line)
{
    fprintf(stderr,"step %u, owner %zu, %s(%zu), requested capacity %zu, injection %d, "
                   "line %d: %s\n",operations,plan.owner,names[plan.op],plan.count,
                   plan.request,(int)plan.inject,line,condition);
    exit(EXIT_FAILURE);
}
#define CHECK(c) do { if (!(c)) fail(#c, __LINE__); } while (0)

static uint32_t draw(void)
{
    rng ^= rng << 13;
    rng ^= rng >> 17;
    rng ^= rng << 5;
    return rng;
}

/* With ASan use exact payload sizes so even a one-word overread is visible.
   Other builds surround each payload with sentinels to catch stray writes. */
#ifndef __has_feature
#define __has_feature(x) 0
#endif
#if defined(__SANITIZE_ADDRESS__) || __has_feature(address_sanitizer)
enum { PAD = 0 };
#else
enum { PAD = 8 };
#endif
#define SENTINEL UINT32_C(0xc17deadc)
static void edges(const uint32_t *p, size_t cap)
{
    for (int k=0; k<PAD; ++k) {
        CHECK(p[k-PAD] == SENTINEL);
        CHECK(p[cap+(size_t)k] == SENTINEL);
    }
}

uint32_t *alloc32(size_t count)
{
    CHECK(!plan.called && count && count == plan.request && count <= MAX_ELEMS);
    plan.called = true;
    if (plan.inject) {
        injected[plan.op]++;
        return NULL;
    }
    CHECK(count <= LIMIT);
    uint32_t *base = malloc((count+2*PAD) * sizeof(*base));
    CHECK(base);
    for (int k=0; k<PAD; ++k)
        base[k] = base[count+PAD+(size_t)k] = SENTINEL;
    plan.fresh = base+PAD;
    /* Differing poison on successive allocations helps catch missed copies. */
    memset(plan.fresh, (int)(allocations%251)+1, count*sizeof(*base));
    allocations++;
    if (++live > peak) peak = live;
    return plan.fresh;
}

void release32(uint32_t *p)
{
    struct oracle *m = &ref[plan.owner];
    CHECK(plan.release_due && p && p == m->live && live);
    edges(p,m->cap);
    if (plan.op != DESTROY) {
        /* The old owner must remain valid until its entire prefix is copied. */
        CHECK(plan.fresh && plan.called && !plan.inject);
        CHECK(memcmp(plan.fresh,m->values,m->len*sizeof(*p)) == 0);
    }
    m->live = NULL;
    plan.release_due = false;
    releases++;
    --live;
    free(p-PAD);
}

static void compare_all(void)
{
    unsigned owned = 0;
    for (unsigned j=0;j<OWNERS;j++) {
        const Vec *v = &actual[j];
        const struct oracle *m = &ref[j];
        CHECK(v->len == m->len && v->cap == m->cap && v->len <= v->cap);
        CHECK(v->data == m->live && (!v->data) == (v->cap == 0));
        if (m->live) {
            owned++;
            edges(m->live, m->cap);
            CHECK(memcmp(m->live,m->values,m->len*sizeof(uint32_t)) == 0);
            for (unsigned k=0;k<j;k++) CHECK(m->live != ref[k].live);
        }
    }
    CHECK(owned == live && allocations == releases+live);
}

static void perform(unsigned owner, enum Op op, size_t count, uint32_t x, bool inject)
{
    Vec *v = &actual[owner];
    struct oracle *m = &ref[owner];
    operations++;
    steps[op]++;
    plan = (struct plan){.op=op, .owner=owner, .count=count, .inject=inject};
    bool invalid = false;
    if (op==RESERVE || op==RESIZE) {
        invalid = count>MAX_ELEMS;
        if (!invalid && count>m->cap) plan.request=count;
    } else if (op==PUSH && m->len==m->cap) {
        invalid = m->cap>MAX_ELEMS/2;
        if (!invalid) plan.request=m->cap ? 2*m->cap : 4;
    }
    if (invalid) oversized++;
    const bool grow = plan.request && !inject;
    const bool empty = op==POP && !m->len;
    const bool expected = !invalid && !(plan.request && inject) && !empty;
    plan.release_due = m->live && (op==DESTROY || grow);
    uint32_t got = x;
    bool ok = true;
    switch (op) {
        case INIT: {
            CHECK(!m->live);
            uint32_t dummy = x;
            *v = (Vec){&dummy,1,1};
            vec_init(v);
            CHECK(dummy == x && !v->data && !v->len && !v->cap);
            break;
        }
        case DESTROY: vec_destroy(v); break;
        case RESERVE: ok=vec_reserve(v,count); break;
        case RESIZE: ok=vec_resize(v,count,x); break;
        case PUSH: ok=vec_push(v,x); break;
        case POP: ok=vec_pop(v,&got); break;
        default: fail("bad operation",__LINE__);
    }
    CHECK(ok == expected && !plan.release_due);
    CHECK(plan.called == (plan.request != 0));
    if (empty) { CHECK(got == x); empty_pops++; }
    if (grow) {
        CHECK(plan.fresh && !m->live);
        m->live=plan.fresh;
        m->cap=plan.request;
    }
    if (expected) {
        switch (op) {
            case DESTROY: m->len=m->cap=0; break;
            case RESIZE:
                CHECK(count <= LIMIT);
                for (size_t j=m->len;j<count;j++) m->values[j]=x;
                m->len=count;
                break;
            case PUSH:
                CHECK(m->len < LIMIT);
                m->values[m->len++] = x;
                break;
            case POP:
                CHECK(got == m->values[m->len-1]);
                --m->len;
                break;
            default: break;
        }
    }
    /* A failure preserves the old pointer, header and complete active prefix.
       Compare the untouched vectors too, on every operation. */
    compare_all();
}

static void boundaries(void)
{
    for (unsigned j=0;j<OWNERS;j++) {
        perform(j,INIT,0,draw(),false);
        perform(j,POP,0,draw(),false);
        perform(j,RESERVE,0,0,true);
        perform(j,RESIZE,0,0,true);
        perform(j,PUSH,0,UINT32_MAX,true);
        perform(j,RESIZE,3,1,true);
        perform(j,RESERVE,1,0,true);
        perform(j,RESERVE,j+1,0,false);
        perform(j,RESIZE,j+1,UINT32_MAX-j,true);
    }
    for (unsigned j=0;j<OWNERS;j++) {
        perform(j,PUSH,0,0,true);
        perform(j,PUSH,0,0,false);
        perform(j,RESERVE,MAX_ELEMS,0,true);
        perform(j,RESIZE,MAX_ELEMS,0,true);
        perform(j,RESERVE,MAX_ELEMS+1,0,false);
        perform(j,RESIZE,MAX_ELEMS+1,0,false);
        perform(j,RESERVE,SIZE_MAX,0,false);
        perform(j,RESIZE,SIZE_MAX,0,false);
        perform(j,RESIZE,0,0,true);
        perform(j,RESIZE,ref[j].cap,0x76543210u,true);
        perform(j,DESTROY,0,0,false);
        perform(j,DESTROY,0,0,false);
    }
    for (size_t i=0;i<4097;i++) {
        uint32_t value=draw();
        if (ref[0].len==ref[0].cap) perform(0,PUSH,0,value,true);
        perform(0,PUSH,0,value,false);
    }
    while (ref[0].len) perform(0,POP,0,draw(),false);
    perform(0,POP,0,draw(),false);
    perform(0,DESTROY,0,0,false);
}

int main(void)
{
    boundaries();
    for (unsigned i=0; i<STEPS; i++) {
        unsigned j=draw()%OWNERS;
        uint32_t choice=draw()%100;
        enum Op op=choice<30 ? PUSH : choice<49 ? POP : choice<71 ? RESIZE :
                   choice<94 ? RESERVE : DESTROY;
        size_t cap=ref[j].cap;
        size_t counts[]={0,1,cap,cap ? cap-1 : 0,cap+1,draw()%513u,ref[j].len};
        size_t count=counts[draw()%7u];
        if ((count>LIMIT && (op==RESIZE || op==RESERVE)) ||
            (op==PUSH && ref[j].len==cap && cap>LIMIT/2))
            op=DESTROY;
        bool inject=(draw()%3u)==0;
        uint32_t x=draw();
        perform(j,op,count,x,inject);
    }
    for (unsigned j=0;j<OWNERS;j++) perform(j,DESTROY,0,0,false);
    CHECK(!live && allocations==releases && peak==OWNERS+1);
    CHECK(injected[PUSH] && injected[RESIZE] && injected[RESERVE]);
    printf("{\"status\":\"pass\",\"seed\":%u,\"owners\":%u,\"operations\":%u,"
           "\"random_steps\":%u,\"allocations\":%u,\"releases\":%u,"
           "\"live_blocks\":%u,\"peak_blocks\":%u,\"oversize_rejections\":%u,"
           "\"empty_pops\":%u,\"injected_failures\":%u,\"failure_counts\":"
           "{\"push\":%u,\"reserve\":%u,\"resize\":%u},\"operation_counts\":{",
           (unsigned)SEED,OWNERS,operations,STEPS,allocations,releases,live,peak,
           oversized,empty_pops,injected[PUSH]+injected[RESIZE]+injected[RESERVE],
           injected[PUSH],injected[RESERVE],injected[RESIZE]);
    for (unsigned i=0;i<OPS;i++) printf("%s\"%s\":%u",i?",":"",names[i],steps[i]);
    puts("}}");
    return 0;
}
