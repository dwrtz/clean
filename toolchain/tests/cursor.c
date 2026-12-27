/* The last input byte is immediately before an inaccessible page. Even
   speculative one-byte lookahead must be bounded by the supplied length. */
#define _GNU_SOURCE
#include "internal.h"
#include "cursor.h"
#include <assert.h>
#include <setjmp.h>
#include <stdarg.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

static size_t page;
static unsigned char *buffer;
static const char *guarded(const char *src, size_t size) {
    assert(size <= page);
    unsigned char *start = buffer + page - size;
    if (size) {
        assert(!mprotect(buffer, page, PROT_READ | PROT_WRITE));
        memcpy(start, src, size);
        assert(!mprotect(buffer, page, PROT_READ));
    }
    return (const char *)start;
}

static void check_cursor(void) {
    static const char bytes[] = {'A', 0, 'Z', (char)0xff};
    const char *src = guarded(bytes, sizeof bytes);
    struct cl_cursor start = {(const unsigned char *)src, sizeof bytes, 0};
    for (size_t p=0; p<=sizeof bytes+1; ++p) {
        struct cl_cursor c = start;
        c.pos = p;
        size_t left = p < sizeof bytes ? sizeof bytes-p : 0;
        for (size_t k=0; k<=sizeof bytes+1; ++k) {
            unsigned want = k < left ? (unsigned char)bytes[p+k] : 0;
            assert(cl_read(&c,k) == want && c.pos == p);
            struct cl_cursor t = c;
            int ok = k && k <= left;
            assert(cl_advance(&t,k) == ok);
            assert(t.pos == (ok ? p+k : p) && t.data == c.data && t.size == c.size);
        }
        assert(cl_read(&c,SIZE_MAX) == 0);
        assert(!cl_advance(&c,SIZE_MAX) && c.pos == p);
        assert(!cl_match(&c,src,0) && c.pos == p);
        assert(!cl_match(&c,"A\0Y",3) && c.pos == p);
        if (left) assert(cl_match(&c,src+p,left) && c.pos == sizeof bytes);
        assert(!cl_match(&c,"Z",1));
    }
    assert(cl_match(&start,"A",1) && start.pos == 1);
    assert(cl_match(&start,"\0Z",2) && start.pos == 3);
    assert(!cl_match(&start,"\xff!",2) && start.pos == 3);
    assert(cl_read(&start,0) == 255);
    assert(cl_match(&start,"\xff",1) && start.pos == sizeof bytes);
    struct cl_cursor invalid = start;
    invalid.pos = SIZE_MAX;
    assert(!cl_read(&invalid,1) && !cl_advance(&invalid,1) && !cl_match(&invalid,"A",1));
    assert(invalid.pos == SIZE_MAX);
    struct cl_cursor empty = {buffer+page, 0, 0};
    assert(!cl_read(&empty,0) && !cl_advance(&empty,1) && !cl_match(&empty,"A",1));
    assert(!empty.pos);
}

static jmp_buf failed;
static char message[256];
static unsigned accepted, rejected;

_Noreturn void reject(const char *fmt, ...) {
    va_list ap;
    va_start(ap,fmt);
    vsnprintf(message,sizeof message,fmt,ap);
    va_end(ap);
    longjmp(failed,1);
}
void expect(struct audits *audit, const char *name) {
    assert(audit->count < MAX_DEFS && strlen(name) < sizeof audit->names[0]);
    ++audit->count;
}

static void parse(const char *src, size_t size, unsigned defs, const char *tags) {
    const char *input = guarded(src,size);
    FILE *c = tmpfile(), *lean = tmpfile(), *trace = tmpfile(), *tokens = tmpfile();
    assert(c && lean && trace && tokens);
    if (setjmp(failed)) {
        size_t at;
        if (defs) fprintf(stderr,"unexpected rejection of %zu bytes: %s\n",size,message);
        assert(!defs);
        assert((sscanf(message,"checked C byte %zu:",&at) == 1 && at <= size) ||
               strstr(message,"expected only #include <stdint.h>") ||
               strstr(message,"empty checked source"));
        ++rejected;
    } else {
        struct audits audit = {0};
        translate(input,size,c,lean,trace,tokens,NULL,&audit);
        if (!defs) fprintf(stderr,"unexpected acceptance of %zu bytes\n",size);
        assert(defs && audit.count == defs);
        assert(ftell(tokens) == (long)size);
        if (tags) {
            assert(strlen(tags) == size);
            rewind(tokens);
            for (size_t i=0; i<size; ++i) assert(fgetc(tokens) == tags[i]);
            assert(fgetc(tokens) == EOF && !ferror(tokens));
        }
        ++accepted;
    }
    assert(!fclose(c) && !fclose(lean) && !fclose(trace) && !fclose(tokens));
}

#define HEADER "#include <stdint.h>\n"
#define HEADER_TAG "H..................."
static void check_parser(void) {
    static const char unit[] = HEADER
        "uint64_t cl_f(uint64_t x){return x<=1ULL?x+2ULL:x>=3ULL?4ULL:"
        "x==5ULL?6ULL:x!=7ULL?8ULL:18446744073709551615ULL;}";
    static const char tags[] = HEADER_TAG
        "I.......WI...PI.......WIPPI.....WIO.L...PIOL...PIO.L...PL...P"
        "IO.L...PL...PIO.L...PL...PL......................PP";
    _Static_assert(sizeof unit == sizeof tags,"token fixture length");
    const size_t n = sizeof unit-1;
    parse(unit,n,1,tags);
    /* No proper prefix includes the final closing brace. Each truncated
       buffer must reject, including the zero-length unreadable slice. */
    for (size_t i=0; i<n; ++i) parse(unit,i,0,NULL);
    char corrupt[sizeof unit];
    memcpy(corrupt,unit,n);
    for (size_t i=0; i<=n; ++i) {
        const size_t len = i == n ? n+1 : n;
        corrupt[i] = 0;
        parse(corrupt,len,0,NULL);
        corrupt[i] = (char)0xff;
        parse(corrupt,len,0,NULL);
        corrupt[i] = unit[i];
    }
    static const char more[] = HEADER "\r\t \v\f\n"
        "uint64_t cl_a(uint64_t a){return a;}uint64_t cl_b(uint64_t b){return b;} ";
    parse(more,sizeof more-1,2,HEADER_TAG "WWWWWW"
          "I.......WI...PI.......WIPPI.....WIPPI.......WI...PI.......WIPPI.....WIPPW");
    static const char hidden[] = HEADER
        "uint64_t cl_a(uint64_t a){return a;}\0uint64_t cl_b(uint64_t b){return b;}";
    parse(hidden,sizeof hidden-1,0,NULL);
    static const char *const bad[] = {
        "x +", "x++x", "x--x", "x && x", "x || x", "x<=", "x < x ? x :",
        "x = x", "x ! x", "0UL", "0U", "3", "0ULLx", "12ULL3ULL", "(", "x ? x : x"
    };
    for (size_t i=0; i<sizeof bad / sizeof *bad; ++i) {
        char src[160];
        int len=snprintf(src,sizeof src,HEADER "uint64_t cl_f(uint64_t x){return %s;}",bad[i]);
        assert(len > 0 && (size_t)len < sizeof src);
        parse(src,(size_t)len,0,NULL);
    }
}

int main(void) {
    alarm(30);
    long size = sysconf(_SC_PAGESIZE);
    assert(size > 0);
    page = (size_t)size;
    buffer = mmap(NULL,2*page,PROT_NONE,MAP_PRIVATE | MAP_ANONYMOUS,-1,0);
    assert(buffer != MAP_FAILED);
    check_cursor();
    check_parser();
    assert(!munmap(buffer,2*page));
    alarm(0);
    printf("Guard-page cursor tests passed with %u accepted and %u rejected spans\n",accepted,rejected);
}
