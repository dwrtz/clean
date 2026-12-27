/* Compile separately for each table ABI. Only untimed audit builds wrap allocation. */
#define _GNU_SOURCE
#include <inttypes.h>
#include <sched.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#if VERSION == 8
typedef struct { size_t *keys, *values, cap; } Table;
#elif VERSION == 9
typedef struct { size_t *keys, *values, cap, used; } Table;
#else
#error unknown table ABI
#endif
extern bool table_put(Table *, size_t, size_t);
extern bool table_get(Table *, size_t, size_t *);
extern bool table_destroy(Table *);

_Static_assert(sizeof(size_t) == 8 && sizeof(Table) == (VERSION == 8 ? 24 : 32), "LP64");
#define CHECK(e) do { if (!(e)) { fprintf(stderr, "timing.c line %d: %s\n", __LINE__, #e); exit(1); } } while (0)
enum { HIT, MISS, UPDATE, BUILD, TRACE=1024, LIMIT=16 };
typedef struct {
    size_t n, key[TRACE], value[TRACE], missing[TRACE], slot[TRACE];
    size_t cap, *keys, *values;
} Fixture;
static Fixture data[LIMIT];
static const size_t marker = UINT64_C(0xa2448bd7316523bb);

#ifdef AUDIT
extern size_t *__real_cl_alloc(size_t);
extern void __real_cl_free(size_t *);
static size_t live, peak, allocations;
static struct { size_t *ptr, bytes; } blocks[4];

size_t *__wrap_cl_alloc(size_t words)
{
    size_t *p = __real_cl_alloc(words);
    CHECK(p);
    for (size_t j=0; j<4; ++j) {
        if (blocks[j].ptr) continue;
        blocks[j].ptr = p;
        blocks[j].bytes = words*sizeof(size_t);
        live += blocks[j].bytes;
        if (live > peak) peak = live;
        ++allocations;
        return p;
    }
    abort();
}

void __wrap_cl_free(size_t *p)
{
    if (!p) { __real_cl_free(p); return; }
    for (size_t j=0; j<4; ++j) {
        if (blocks[j].ptr == p) {
            CHECK(blocks[j].bytes <= live);
            live -= blocks[j].bytes;
            blocks[j].ptr = NULL;
            __real_cl_free(p);
            return;
        }
    }
    abort();
}
#endif

static size_t home(size_t key, size_t cap)
{
    return key % (VERSION == 8 ? 64 : cap);
}

/* Count key slots read from the actual layout. A boundary test reads no slot. */
static size_t probes(const Table *t, size_t i, size_t key, size_t *position)
{
    size_t reads = 0;
    while (i < t->cap) {
        ++reads;
        CHECK(reads <= t->cap);
        if (!t->keys[i] || t->keys[i] == key) break;
        if (VERSION == 8) i += 64;
        else i = (i+1)%t->cap;
    }
    if (position) *position = i;
    return reads;
}

static void destroy(Table *t)
{
    CHECK(table_destroy(t) && !t->cap && !t->keys && !t->values);
#if VERSION == 9
    CHECK(!t->used);
#endif
}

/* Check every mapping and every missing query independently of the timer. */
static void prepare(Fixture *f)
{
    Table t = {0};
#ifdef AUDIT
    CHECK(!live);
    peak=allocations=0;
#endif
    for (size_t j=0; j<f->n; ++j) CHECK(table_put(&t,f->key[j],f->value[j]));
    CHECK(t.keys && t.values && t.keys != t.values && t.cap >= f->n);
#if VERSION == 9
    CHECK(t.used == f->n);
#endif
    size_t occupied = 0;
    for (size_t j=0; j<t.cap; ++j) {
        if (t.keys[j]) ++occupied;
        else CHECK(t.values[j] == 0);
    }
    CHECK(occupied == f->n);
    size_t hit=0, miss=0, hit_sum=0, miss_sum=0;
    for (size_t j=0; j<f->n; ++j) {
        size_t k=f->key[j], a=f->missing[j], out=marker, pos, end;
        size_t h=probes(&t,home(k,t.cap),k,&pos);
        CHECK(pos<t.cap && t.keys[pos]==k && t.values[pos]==f->value[j]);
        CHECK(table_get(&t,k,&out) && out==f->value[j]);
        f->slot[j]=pos;
        size_t m=probes(&t,home(a,t.cap),a,&end);
        CHECK(end>=t.cap || !t.keys[end]);
        CHECK(!table_get(&t,a,&out) && out==f->value[j]);
        hit_sum+=h;
        miss_sum+=m;
        if (h>hit) hit=h;
        if (m>miss) miss=m;
    }
    f->cap=t.cap;
#ifdef AUDIT
    size_t worst=0, homes=VERSION==8 ? 64 : t.cap;
    for (size_t i=0; i<homes; ++i) {
        /* Key zero matches only the vacant sentinel. */
        size_t reads=probes(&t,i,0,NULL);
        if (reads>worst) worst=reads;
    }
    CHECK(live==t.cap*2*sizeof(size_t) && allocations%2==0 && worst>=miss);
    printf("%zu %zu %zu %zu %zu %zu %zu %zu %zu\n",
           t.cap,live,peak,allocations/2,hit,miss,worst,hit_sum,miss_sum);
#else
    size_t bytes=t.cap*sizeof(size_t);
    f->keys=malloc(bytes);
    f->values=malloc(bytes);
    CHECK(f->keys && f->values);
    memcpy(f->keys,t.keys,bytes);
    memcpy(f->values,t.values,bytes);
#endif
    destroy(&t);
#ifdef AUDIT
    CHECK(!live);
#endif
}

#ifndef AUDIT
static uint64_t now(void)
{
    struct timespec t;
    CHECK(clock_gettime(CLOCK_MONOTONIC_RAW,&t)==0);
    return (uint64_t)t.tv_sec*UINT64_C(1000000000) + t.tv_nsec;
}

static uint64_t rnd(uint64_t *state)
{
    uint64_t x=*state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return *state=x;
}

static void validate(Table *t, const Fixture *f)
{
    CHECK(t->cap==f->cap && t->keys && t->values);
#if VERSION == 9
    CHECK(t->used==f->n);
#endif
    CHECK(!memcmp(t->keys,f->keys,t->cap*sizeof(size_t)));
    CHECK(!memcmp(t->values,f->values,t->cap*sizeof(size_t)));
    destroy(t);
}

static uint64_t hot(Fixture *f, size_t op, size_t reps, uint64_t seed)
{
    Table t={0};
    for (size_t j=0; j<f->n; ++j) CHECK(table_put(&t,f->key[j],f->value[j]));
    uintptr_t keys=(uintptr_t)t.keys, values=(uintptr_t)t.values;

    size_t order[TRACE], query[TRACE], payload[TRACE], expected=0;
    size_t length=(TRACE/f->n)*f->n;
    for (size_t j=0; j<length; ++j) order[j]=j%f->n;
    for (size_t j=length; j>1; --j) {
        size_t k=rnd(&seed)%j, tmp=order[j-1];
        order[j-1]=order[k];
        order[k]=tmp;
    }
    for (size_t j=0; j<length; ++j) {
        size_t k=order[j];
        query[j]=op==MISS ? f->missing[k] : f->key[k];
        payload[j]=~f->value[k];
        expected+=op==MISS ? marker : f->value[k];
    }
    size_t ok=0, sum=0, out=marker;
    uint64_t elapsed;
    if (op==UPDATE) {
        uint64_t start=now();
        for (size_t i=0; i<reps; ++i)
            for (size_t j=0; j<length; ++j)
                ok+=table_put(&t,query[j],payload[j]^i);
        elapsed=now()-start;
        CHECK(ok==reps*length);
        for (size_t j=0; j<f->n; ++j) f->values[f->slot[j]]=~f->value[j]^(reps-1);
    } else {
        uint64_t start=now();
        for (size_t i=0; i<reps; ++i)
            for (size_t j=0; j<length; ++j) {
                ok+=table_get(&t,query[j],&out);
                sum+=out;
            }
        elapsed=now()-start;
        CHECK(ok==(op==HIT ? reps*length : 0) && sum==reps*expected);
        if (op==MISS) CHECK(out==marker);
    }
    CHECK((uintptr_t)t.keys==keys && (uintptr_t)t.values==values);
    validate(&t,f);
    if (op==UPDATE)
        for (size_t j=0; j<f->n; ++j) f->values[f->slot[j]]=f->value[j];
    return elapsed;
}

static uint64_t build(const Fixture *f, size_t reps, size_t batch)
{
    Table *tables=calloc(batch,sizeof(*tables));
    CHECK(tables);
    uint64_t elapsed=0;
    for (size_t i=0; i<reps; ++i) {
        size_t ok=0;
        uint64_t start=now();
        for (size_t k=0; k<batch; ++k)
            for (size_t j=0; j<f->n; ++j)
                ok+=table_put(tables+k,f->key[j],f->value[j]);
        elapsed+=now()-start;
        CHECK(ok==batch*f->n);
        for (size_t k=0; k<batch; ++k) validate(tables+k,f);
    }
    free(tables);
    return elapsed;
}
#endif

int main(void)
{
    FILE *in=fopen("traces","r");
    size_t count;
    CHECK(in && fscanf(in,"%zu",&count)==1 && count<=LIMIT);
    for (size_t i=0; i<count; ++i) {
        Fixture *f=data+i;
        CHECK(fscanf(in,"%zu",&f->n)==1 && f->n && f->n<=TRACE);
        for (size_t j=0; j<f->n; ++j)
            CHECK(fscanf(in,"%zu%zu%zu",f->key+j,f->value+j,f->missing+j)==3);
        prepare(f);
    }
    fclose(in);
#ifndef AUDIT
    size_t id,op,reps,batch,seed;
    while (scanf("%zu%zu%zu%zu%zu",&id,&op,&reps,&batch,&seed)==5) {
        CHECK(id<count && op<=BUILD && reps && reps<=(1u<<20) && batch && batch<=1024 && seed);
        int cpu=sched_getcpu();
        uint64_t dt=op==BUILD ? build(data+id,reps,batch) : hot(data+id,op,reps,seed);
        size_t calls=reps*(op==BUILD ? batch*data[id].n : (TRACE/data[id].n)*data[id].n);
        printf("%zu %zu %" PRIu64 " %d %d\n",seed,calls,dt,cpu,sched_getcpu());
        CHECK(fflush(stdout)==0);
    }
    CHECK(feof(stdin));
    for (size_t i=0; i<count; ++i) {
        free(data[i].keys);
        free(data[i].values);
    }
#endif
    return 0;
}
