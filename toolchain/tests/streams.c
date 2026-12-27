/* Exercise the actual stream loops with binary temporary files. Restrict
   individual transfers or override a status after the underlying I/O. */
#include <assert.h>
#include <setjmp.h>
#include <stdio.h>
#include <string.h>

enum { BLOCK=8192, LARGE=3*BLOCK+37 };
enum { READ_A=1, READ_B=2, NO_EOF_A=4, NO_EOF_B=8, ERROR_A=16, ERROR_B=32,
       CLOSE_A=64, CLOSE_B=128, SHORT_WRITE=256, DIFFER=512 };
enum mode { COMPARE, COPY };

static struct stream {
    FILE *file;
    size_t length, reads, writes, closed;
} a,b;
static unsigned char bytes[LARGE],output[LARGE];
static enum mode mode;
static unsigned faults,seen;
static size_t mismatch;
static jmp_buf rejected;

static _Noreturn void reject(const char *message,...) {
    (void)message;
    longjmp(rejected,1);
}

static FILE *open_file(const char *path,const char *flags) {
    struct stream *s=!strcmp(path,"a") ? &a : &b;
    assert(s==&a || !strcmp(path,"b"));
    int writing=s==&b && mode==COPY;
    assert(!strcmp(flags,writing ? "wbx" : "rb"));
    assert(!s->file && !s->closed);
    s->file=tmpfile();
    assert(s->file);
    if (!writing) {
        int alter=s==&b && (faults&DIFFER);
        if (alter) {
            assert(mismatch<s->length);
            bytes[mismatch]^=0x80;
            seen|=DIFFER;
        }
        assert(fwrite(bytes,1,s->length,s->file)==s->length);
        if (alter) bytes[mismatch]^=0x80;
        rewind(s->file);
    }
    return s->file;
}

static struct stream *stream(FILE *f) {
    assert(f && (f==a.file || f==b.file));
    return f==a.file ? &a : &b;
}

static int inject(unsigned flag) {
    if (!(faults&flag)) return 0;
    seen|=flag;
    return 1;
}

static size_t read_chunk(void *p,size_t size,size_t n,FILE *f) {
    struct stream *s=stream(f);
    assert(size==1 && n==BLOCK && (s==&a || mode==COMPARE));
    assert(s->reads<=s->length/BLOCK);
    ++s->reads;
    /* Both streams may return the same short prefix without reaching EOF. */
    if (s->reads==2 && inject(s==&a ? READ_A : READ_B)) n=17;
    return fread(p,1,n,f);
}

static size_t write_chunk(const void *p,size_t size,size_t n,FILE *f) {
    assert(mode==COPY && stream(f)==&b && size==1 && n && n<=BLOCK);
    ++b.writes;
    if (b.writes==2 && inject(SHORT_WRITE)) --n;
    return fwrite(p,1,n,f);
}

static int at_end(FILE *f) {
    return !inject(stream(f)==&a ? NO_EOF_A : NO_EOF_B) && feof(f);
}

static int has_error(FILE *f) {
    return inject(stream(f)==&a ? ERROR_A : ERROR_B) || ferror(f);
}

static int close_stream(FILE *f) {
    struct stream *s=stream(f);
    assert(!s->closed);
    if (s==&b && mode==COPY) {
        rewind(f);
        b.length=fread(output,1,sizeof output,f);
        assert(fgetc(f)==EOF && feof(f) && !ferror(f));
    }
    assert(!fclose(f));
    s->file=NULL;
    ++s->closed;
    return inject(s==&a ? CLOSE_A : CLOSE_B) ? EOF : 0;
}

#define fread read_chunk
#define fwrite write_chunk
#define feof at_end
#define ferror has_error
#define fclose close_stream
#include "../streams.h"
#undef fread
#undef fwrite
#undef feof
#undef ferror
#undef fclose

static int accepted(void) {
    if (setjmp(rejected)) return 0;
    if (mode==COMPARE) require_equal("a","b");
    else copy_file("a","b");
    return 1;
}

static void check(enum mode action,size_t n,size_t m,unsigned failures) {
    mode=action;
    a=(struct stream){.length=n};
    b=(struct stream){.length=m};
    faults=failures;
    seen=0;
    int ok=accepted();
    assert(ok==(!failures && (action==COPY || n==m)));
    assert(a.closed==1 && b.closed==1 && seen==failures);
    if (ok) {
        assert(a.reads==n/BLOCK+1);
        if (action==COMPARE) assert(b.reads==a.reads);
        else {
            assert(b.writes==(n+BLOCK-1)/BLOCK);
            assert(b.length==n && !memcmp(bytes,output,n));
        }
    } else if (failures==SHORT_WRITE) {
        assert(b.length==(n<2*BLOCK ? n : 2*BLOCK)-1);
        assert(!memcmp(bytes,output,b.length));
    }
}

int main(void) {
    for (size_t i=0;i<LARGE;++i) bytes[i]=(unsigned char)(i*73+i/BLOCK);
    static const size_t sizes[]={0,1,BLOCK-1,BLOCK,BLOCK+1,2*BLOCK,LARGE};
    for (size_t i=0;i<sizeof sizes/sizeof *sizes;++i) {
        size_t n=sizes[i];
        check(COPY,n,0,0);
        check(COMPARE,n,n,0);
        if (n) {
            check(COMPARE,n,n-1,0);
            check(COMPARE,n-1,n,0);
            mismatch=n-1;
            check(COMPARE,n,n,DIFFER);
        }
    }
    for (mismatch=0;mismatch<LARGE;mismatch+=BLOCK)
        check(COMPARE,LARGE,LARGE,DIFFER);
    static const unsigned common[]={READ_A,NO_EOF_A,ERROR_A,ERROR_B,
                                    CLOSE_A,CLOSE_B,CLOSE_A|CLOSE_B};
    for (size_t i=0;i<sizeof common/sizeof *common;++i) {
        check(COPY,LARGE,0,common[i]);
        check(COMPARE,LARGE,LARGE,common[i]);
    }
    check(COMPARE,LARGE,LARGE,READ_B);
    check(COMPARE,LARGE,LARGE,READ_A|READ_B);
    check(COMPARE,LARGE,LARGE,NO_EOF_B);
    check(COPY,LARGE,0,SHORT_WRITE);
    check(COPY,BLOCK+1,0,SHORT_WRITE);
    puts("Binary stream comparison, copy and I/O failure tests passed");
    return 0;
}
