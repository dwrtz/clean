/* Direct tests of clean_length(z,n). The caller supplies exactly n bytes.
   The first zero ends the text, but there need not be a terminator. */
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include KERNEL

/* Preserve an actual call even when the caller knows the input bytes. */
static int (*volatile kernel)(const unsigned char *,int) = clean_length;
static unsigned long tests;

/* SQLite consumes a high byte followed by all adjacent continuations.
   Even an initial, isolated continuation starts a character. */
static int reference(const unsigned char *z,int n) {
    int count=0,i=0;
    while (i<n && z[i]) {
        ++count;
        if (z[i++]>=0x80) {
            while (i<n && (z[i]&0xc0)==0x80) ++i;
        }
    }
    return count;
}

static void check(const unsigned char *z,int n) {
    int want=reference(z,n),got=kernel(z,n);
    if (got!=want) {
        fprintf(stderr,"case %lu n=%d offset=%zu expected %d got %d, prefix",
                tests,n,(size_t)((uintptr_t)z&63),want,got);
        for (int i=0;i<n && i<64;++i) fprintf(stderr," %02x",z[i]);
        fputc('\n',stderr);
        exit(1);
    }
    ++tests;
}

/* Exercise every one- and two-byte value, then every sequence of up to
   eight bytes over the four classes relevant to the transition rule. */
static void short_inputs(void) {
    static const unsigned char symbols[]={0,0x7f,0xbf,0xc0};
    unsigned char a[128];
    memset(a,'X',sizeof a);
    a[sizeof a-1]=0;
    for (unsigned x=0;x<65536;++x) {
        unsigned char *z=a+(x&63);
        z[0]=(unsigned char)x;
        z[1]=(unsigned char)(x>>8);
        if (x<256) check(z,1);
        check(z,2);
    }
    for (int n=0;n<=8;++n) {
        for (unsigned x=0;x<(1u<<(2*n));++x) {
            unsigned char *z=a+(x&63);
            for (int i=0;i<n;++i) z[i]=symbols[(x>>(2*i))&3];
            check(z,n);
        }
    }
}

/* Rotate every byte alignment independently of n. Exercise all locations
   of a zero inside groups of continuations and across vector/tail seams. */
static void seams(void) {
    _Alignas(64) unsigned char a[384];
    memset(a,0xff,sizeof a);
    a[sizeof a-1]=0;
    for (int offset=0;offset<64;++offset) {
        unsigned char *z=a+offset;
        for (int i=0;i<288;++i)
            z[i]=i%67==1 ? 'x' : i%67==3 ? 0xf0 : 0x80;
        for (int n=0;n<=288;++n) check(z,n);
        for (int i=0;i<288;++i) {
            unsigned char old=z[i];
            z[i]=0;
            check(z,288);
            check(z,i+1);
            z[i]=old;
        }
    }
}

static void protect(unsigned char *area,size_t bytes,int mode) {
    if (mprotect(area,bytes,mode)) { perror("mprotect"); exit(1); }
}

/* Place a read-only span between inaccessible pages. With n varying,
   the right-aligned spans exercise all starting alignments as well as
   exact, nonterminated tails. A zero-length call gets an unreadable z. */
static void guarded(void) {
    long page=sysconf(_SC_PAGESIZE);
    if (page<1024 || page>1048576) { fputs("unexpected page size\n",stderr); exit(1); }
    size_t size=(size_t)page*4;
    unsigned char *base=mmap(NULL,size,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    if (base==MAP_FAILED) { perror("mmap"); exit(1); }
    int width=(int)page*2;
    unsigned char *p=base+page;
    check(base,0);
    for (int mode=0;mode<6;++mode) {
        protect(p,width,PROT_READ|PROT_WRITE);
        uint32_t rng=0x78eaa9cb;
        for (int i=0;i<width;++i) {
            rng=1664525u*rng+1013904223u;
            switch (mode) {
            case 0: p[i]='a'; break;
            case 1: p[i]=0x80; break;
            case 2: p[i]=i%137==0 ? 'a' : i%137==1 ? 0xe2 : 0xbf; break;
            case 3: p[i]=(unsigned char)((rng>>24)|1); break;
            case 4: p[i]=(unsigned char)(rng>>24); break;
            default: p[i]=(i==width-1 ? 0 : 'x'); break;
            }
        }
        protect(p,width,PROT_READ);
        for (int n=0;n<=width;++n) {
            if (n>512 && n<width-128 && (n<page-128 || n>page+128)) continue;
            check(p,n);
            check(p+width-n,n);
        }
    }
    if (munmap(base,size)) { perror("munmap"); exit(1); }
}

int main(void) {
    guarded();
    short_inputs();
    seams();
    printf("Passed %lu bounded length cases including guard pages\n",tests);
    return 0;
}
