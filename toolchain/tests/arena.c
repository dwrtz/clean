/* Exercise the exact storage and traversal operations in the native frontend. */
#include "internal.h"
#include "arena.h"
#include <assert.h>
#include <setjmp.h>
#include <stdarg.h>
#include <stdint.h>
#include <string.h>

_Static_assert(sizeof(struct cl_record) == 24, "unexpected record layout on the supported ABI");
_Static_assert(CL_CAPACITY == 512, "update the parser boundary fixtures");
_Static_assert(CL_WIDTH == 64 && CL_ARGS == 16, "update the name boundary fixtures");

static void check_names(void) {
    struct cl_name id;
    memset(&id, '#', sizeof id);
    for (uint32_t i=0; i<CL_WIDTH-1; ++i) {
        assert(cl_put(&id, i, 'x'));
        assert(id.text[i] == 'x' && id.text[i+1] == 0);
    }
    struct cl_name full = id;
    assert(!cl_put(&id, CL_WIDTH-1, 'y'));
    assert(!cl_put(&id, UINT32_MAX, 'z'));
    assert(!memcmp(id.text, full.text, CL_WIDTH));

    struct cl_names args = {0};
    for (uint32_t i=0; i<CL_ARGS; ++i) {
        assert(!cl_lookup(&args, i));
        assert(cl_put(&id, 0, (char)('a'+i)));
        assert(cl_define(&args, id) && args.used == i+1);
    }
    assert(!cl_define(&args, full) && args.used == CL_ARGS);
    for (uint32_t i=0; i<CL_ARGS; ++i) {
        const char *name = cl_lookup(&args, i);
        assert(name && name[0] == (char)('a'+i) && !name[1]);
    }
    assert(!cl_lookup(&args, CL_ARGS) && !cl_lookup(&args, UINT32_MAX));
    args.used = UINT32_MAX;
    assert(!cl_lookup(&args, 0));
    assert(!cl_define(&args, full) && args.used == UINT32_MAX);
}

struct visits {
    const struct cl_arena *arena;
    unsigned count;
    uint32_t events[2 * CL_CAPACITY];
};

static void record(void *ctx, const struct cl_record *n, uint32_t phase) {
    struct visits *v = ctx;
    assert(n->value < v->arena->used && n->value < CL_CAPACITY);
    assert(n == &v->arena->nodes[n->value]);
    assert(phase <= n->arity && phase <= 3);
    assert(v->count < 2 * CL_CAPACITY);
    v->events[v->count++] = 4 * n->value + phase;
}

static void must_reject(struct cl_arena *a, struct cl_record n) {
    unsigned char before[sizeof *a];
    memcpy(before, a, sizeof *a);
    assert(cl_store(a, n) == CL_CAPACITY);
    assert(!memcmp(before, a, sizeof *a));
}

static void check_arena(void) {
    struct cl_arena a = {0};
    struct visits v = {.arena=&a};
    assert(!cl_get(&a, 0));
    assert(!cl_walk(&a, 0, CL_CAPACITY, record, &v));
    must_reject(&a, (struct cl_record){.arity=1, .x=0});
    assert(cl_store(&a, (struct cl_record){.x=UINT32_MAX}) == 0);
    must_reject(&a, (struct cl_record){.arity=1, .x=1});
    must_reject(&a, (struct cl_record){.arity=2, .y=2});
    must_reject(&a, (struct cl_record){.arity=3, .z=UINT32_MAX});
    must_reject(&a, (struct cl_record){.arity=4});

    /* Root 6 has a unary, a binary and a leaf child. Each event is
       encoded as 4 * index + phase, starting at phase 0 on entry. */
    const struct cl_record rest[] = {
        {.value=1, .arity=1, .x=0},
        {.value=2}, {.value=3},
        {.value=4, .arity=2, .x=2, .y=3},
        {.value=5},
        {.value=6, .arity=3, .x=1, .y=4, .z=5}
    };
    for (unsigned i=0; i<6; ++i) assert(cl_store(&a, rest[i]) == i+1);
    assert(!cl_get(&a, a.used) && !cl_get(&a, UINT32_MAX));
    assert(!cl_walk(&a, 6, 6, record, &v));
    assert(!cl_walk(&a, 7, CL_CAPACITY, record, &v));
    assert(v.count == 0);
    assert(cl_walk(&a, 6, CL_CAPACITY, record, &v));
    const uint32_t expected[] = {24,4,0,5,25,16,8,17,12,18,26,20,27};
    assert(v.count == sizeof expected / sizeof *expected);
    assert(!memcmp(v.events, expected, sizeof expected));

    /* Corrupt the initialized prefix to exercise the reader's own guards.
       A failed recursive visit must not fire its parent's next phase. */
    v.count = 0;
    a.nodes[1].x = 6;
    assert(!cl_walk(&a, 6, CL_CAPACITY, record, &v));
    assert(v.count == 2 && v.events[0] == 24 && v.events[1] == 4);
    a.nodes[1].x = 0;
    a.nodes[6].z = UINT32_MAX;
    v.count = 0;
    assert(!cl_walk(&a, 6, CL_CAPACITY, record, &v));
    assert(v.count == 11 && !memcmp(v.events, expected, 11*sizeof *expected));
    v.count = 0;
    a.nodes[6].arity = 4;
    assert(!cl_walk(&a, 6, CL_CAPACITY, record, &v));
    a.used = UINT32_MAX;
    assert(!cl_get(&a, 0));
    assert(!cl_walk(&a, 0, CL_CAPACITY, record, &v));
    assert(v.count == 0);
    must_reject(&a, (struct cl_record){0});

    /* Fill every slot with a single descending chain. Each new write must
       leave all previously initialized records at the same address. */
    cl_reset(&a);
    assert(a.used == 0 && !cl_get(&a, 0));
    for (uint32_t i=0; i<CL_CAPACITY; ++i) {
        struct cl_record n = {.value=i, .arity=(i != 0), .x=i ? i-1 : 0};
        assert(cl_store(&a, n) == i && a.used == i+1);
    }
    must_reject(&a, (struct cl_record){0});
    assert(!cl_get(&a, CL_CAPACITY));
    for (uint32_t i=0; i<CL_CAPACITY; ++i) {
        const struct cl_record *n = cl_get(&a, i);
        assert(n == &a.nodes[i] && n->value == i);
    }
    assert(cl_walk(&a, CL_CAPACITY-1, CL_CAPACITY, record, &v));
    assert(v.count == 2*CL_CAPACITY-1);
    for (uint32_t i=0; i<CL_CAPACITY; ++i)
        assert(v.events[i] == 4*(CL_CAPACITY-1-i));
    for (uint32_t i=1; i<CL_CAPACITY; ++i)
        assert(v.events[CL_CAPACITY+i-1] == 4*i+1);
    cl_reset(&a);
    assert(cl_store(&a, (struct cl_record){.op=42}) == 0);
    assert(cl_get(&a, 0)->op == 42 && !cl_get(&a, 1));
}

/* Call the real translator directly. Its fatal diagnostics are intercepted
   here so a negative case must fail for the intended reason. */
static jmp_buf failed;
static char diagnostic[256];

_Noreturn void reject(const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    vsnprintf(diagnostic, sizeof diagnostic, fmt, ap);
    va_end(ap);
    longjmp(failed, 1);
}

void expect(struct audits *audit, const char *name) {
    assert(audit->count < MAX_DEFS && strlen(name) < sizeof audit->names[0]);
    ++audit->count;
}

static void parse(const char *input, unsigned nodes, const char *reason) {
    FILE *c = tmpfile(), *lean = tmpfile(), *trace = tmpfile();
    assert(c && lean && trace);
    if (setjmp(failed)) {
        if (!reason || !strstr(diagnostic, reason)) {
            fprintf(stderr, "unexpected rejection: %s\n", diagnostic);
            assert(0);
        }
    } else {
        struct audits audit = {0};
        translate(input, strlen(input), c, lean, trace, NULL, NULL, &audit);
        assert(!reason && audit.count > 0);
        assert(!ferror(c) && !ferror(lean) && !ferror(trace));
        rewind(trace);
        char line[128];
        unsigned count = 0;
        while (fgets(line, sizeof line, trace)) {
            if (!strncmp(line,"op ",3) || !strncmp(line,"arg ",4) || !strncmp(line,"lit ",4))
                ++count;
        }
        assert(!ferror(trace) && count == nodes);
    }
    assert(!fclose(c) && !fclose(lean) && !fclose(trace));
}

static void check_parser(void) {
    static const char header[] = "#include <stdint.h>\n";
    char src[4096], id[65];
    for (unsigned extra=0; extra<=1; ++extra) {
        unsigned len = 63+extra;
        memset(id, 'x', len);
        id[len] = 0;
        snprintf(src, sizeof src, "%suint64_t cl_id(uint64_t %s){return %s;}", header, id, id);
        parse(src, 1, extra ? "identifier too long" : NULL);

        snprintf(src, sizeof src, "%suint64_t cl_last(", header);
        for (unsigned i=0; i<16+extra; ++i) {
            char arg[32];
            snprintf(arg, sizeof arg, "%suint64_t x%u", i ? "," : "", i);
            strcat(src, arg);
        }
        strcat(src, "){return x15;}");
        parse(src, 1, extra ? "too many arguments" : NULL);

        snprintf(src, sizeof src, "%suint64_t cl_deep(uint64_t x){return ", header);
        for (unsigned i=0; i<64+extra; ++i) strcat(src, "(");
        strcat(src, "x");
        for (unsigned i=0; i<64+extra; ++i) strcat(src, ")");
        strcat(src, ";}");
        parse(src, 1, extra ? "expression nesting limit" : NULL);

        /* Right-nested conditionals reach the same depth through the
           branch call and the comparison's right operand. */
        snprintf(src, sizeof src, "%suint64_t cl_choose(uint64_t x){return ", header);
        for (unsigned i=0; i<64+extra; ++i) strcat(src, "x<x?x:");
        strcat(src, "x;}");
        parse(src, 5*64+1, extra ? "expression nesting limit" : NULL);
    }
    snprintf(src, sizeof src, "%suint64_t cl_bad(uint64_t x,uint64_t x){return x;}", header);
    parse(src, 0, "duplicate argument");
    snprintf(src, sizeof src, "%suint64_t cl_a(uint64_t x,uint64_t y){return y;}"
             "uint64_t cl_b(uint64_t x){return y;}", header);
    parse(src, 0, "reference to unknown parameter");

    /* A conditional contributes six nodes, each addition contributes two.
       The next definition must be able to reuse all 512 slots. */
    strcpy(src, header);
    for (unsigned i=0; i<2; ++i) {
        strcat(src, i ? "uint64_t cl_b" : "uint64_t cl_a");
        strcat(src, "(uint64_t x){return x<x?x:x");
        for (unsigned j=0; j<253; ++j) strcat(src, "+x");
        strcat(src, ";}\n");
    }
    parse(src, 2*CL_CAPACITY, NULL);
    snprintf(src, sizeof src, "%suint64_t cl_big(uint64_t x){return x", header);
    for (unsigned j=0; j<256; ++j) strcat(src, "+x");
    strcat(src, ";}");
    parse(src, 0, "too many expression nodes");
}

int main(void) {
    check_names();
    check_arena();
    check_parser();
    puts("Identifier storage, arena traversal, reset, capacity and native parser boundaries passed");
    return 0;
}
