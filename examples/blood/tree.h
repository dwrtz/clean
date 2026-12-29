/* Plain directory trees, one literal, -n or -c. All output is staged
   until every worker succeeds so fallback cannot duplicate lines. */
#ifndef CGREP_TREE_H
#define CGREP_TREE_H
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <immintrin.h>
#include <limits.h>
#if __has_include(<linux/close_range.h>)
#include <linux/close_range.h>
#endif
#include <sys/syscall.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/uio.h>
#include <unistd.h>

enum { TREE_THREADS=6, TREE_WIDE=16, TREE_DIRS=256, TREE_BATCH=4, TREE_CHUNK=32768 };
struct tree_file {
    char *path;
    const char *name;
    int dir,directory;
    size_t hits;
};

/* A worker publishes only unclaimed regular files from a live directory
   batch. Leaf offsets are relative to buf. The immutable prefix includes
   the slash. No directory descriptor crosses worker tables. */
enum { TREE_BYTES=16384, TREE_LEAVES=TREE_BYTES/(offsetof(struct dirent64,d_name)+1) };
_Static_assert(TREE_BATCH==4 && TREE_BYTES==16384 && offsetof(struct dirent64,d_name)==19,
               "Tree.lean path slots and record layout");
struct tree_leaf { uint16_t at,len; };
struct tree_offer {
    const char *prefix,*buf;
    size_t start,lo,hi;
    const struct tree_leaf *names;
};
struct tree_claim { char paths[TREE_BATCH][PATH_MAX]; };

/* Store paths instead of directory descriptors. Each worker may have a
   separate descriptor table, and the producing worker reuses its scratch
   path immediately. The number of outstanding directories is bounded. */
struct tree_pending {
    pthread_mutex_t lock;
    pthread_cond_t ready;
    unsigned workers;
    int share;
    atomic_uint waiting;
    char *dirs[TREE_DIRS];
    size_t count;
    struct tree_offer *offers[TREE_THREADS];
    size_t active;
};

struct tree_plan {
    struct tree_file *files;
    size_t count,capacity;
    int dirs[TREE_DIRS],ndirs;
    const char *pattern;
    size_t width;
    int numbers,text,split,shallow,discover;
    atomic_size_t next;
    struct tree_pending *pending;
};

struct tree_worker {
    struct tree_plan *plan;
    unsigned char *data;
    size_t capacity;
    char *output;
    size_t length,room;
    int failed;
    char *scratch;
};

static int tree_read(struct tree_worker *w,struct tree_file *file);

/* With q locked, take a suffix from the longest available interval.
   A thief leaves the lock with complete private strings, never references
   into the owner's path or getdents buffer. */
static size_t tree_steal(struct tree_pending *q,struct tree_claim *claim) {
    struct tree_offer *best=NULL;
    size_t left=0;
    for (size_t i=0;i<q->active;++i) {
        struct tree_offer *o=q->offers[i];
        if (o->hi-o->lo>left) {
            left=o->hi-o->lo;
            best=o;
        }
    }
    if (!left) return 0;
    size_t n=left<TREE_BATCH ? left : TREE_BATCH;
    best->hi-=n;
    for (size_t i=0;i<n;++i) {
        struct tree_leaf leaf=best->names[best->hi+i];
        memcpy(claim->paths[i],best->prefix,best->start);
        memcpy(claim->paths[i]+best->start,best->buf+leaf.at,leaf.len+1);
    }
    return n;
}

/* Each worker publishes at most one offer, outside recursive descent.
   The owner claims the front and can still open relative to its dirfd.
   All I/O happens outside the lock. Withdraw even on read failure. */
static int tree_drain(struct tree_worker *w,int fd,const char *buf,size_t start,
                      const struct tree_leaf *names,size_t count) {
    struct tree_pending *q=w->plan->pending;
    struct tree_offer o={w->scratch,buf,start,0,count,names};
    int share=count>TREE_BATCH,failed=0;
    if (share) {
        pthread_mutex_lock(&q->lock);
        q->offers[q->active++]=&o;
        if (q->waiting) pthread_cond_broadcast(&q->ready);
    }
    while (!failed) {
        size_t lo=o.lo,hi=o.hi-lo>TREE_BATCH ? lo+TREE_BATCH : o.hi;
        o.lo=hi;
        if (lo==hi) break;
        if (share) pthread_mutex_unlock(&q->lock);
        for (size_t i=lo;i<hi;++i) {
            const char *name=buf+names[i].at;
            memcpy(w->scratch+start,name,names[i].len+1);
            struct tree_file file={w->scratch,name,fd,0,0};
            if (tree_read(w,&file)) { failed=1; break; }
        }
        if (share) pthread_mutex_lock(&q->lock);
    }
    if (share) {
        size_t i=0;
        while (q->offers[i]!=&o) ++i;
        q->offers[i]=q->offers[--q->active];
        q->offers[q->active]=NULL;
        pthread_mutex_unlock(&q->lock);
    }
    return failed ? -1 : 0;
}

/* A Linux directory record has a variable-length, NUL-terminated name.
   Check the extent before accessing it or advancing to the next header. */
static inline const struct dirent64 *tree_entry(const char *at,size_t remaining) {
    const struct dirent64 *d=(const void *)at;
    if (remaining<=offsetof(struct dirent64,d_name) ||
        d->d_reclen<=offsetof(struct dirent64,d_name) ||
        d->d_reclen>remaining || d->d_reclen%_Alignof(struct dirent64)) return NULL;
    return d;
}

/* The main thread collects work. Workers descend assigned subtrees and
   scan files immediately, using the containing directory for openat. */
static int tree_collect(struct tree_plan *p,struct tree_worker *w,const char *prefix,size_t len,int fd) {
    /* Each level keeps its batch until recursive children return. Inspect
       the first batch for fanout without rewinding or reading it twice. */
    int defer=w && p->pending;
    size_t start=len+(prefix[len-1]!='/');
    char *buf=malloc(TREE_BYTES+(defer ? TREE_LEAVES*sizeof(struct tree_leaf) : 0));
    if (!buf) { close(fd); return -1; }
    struct tree_leaf *names=(void *)(buf+TREE_BYTES);
    size_t files=0;
    if (w) {
        if (w->scratch!=prefix) memcpy(w->scratch,prefix,len);
        if (start>len) w->scratch[len]='/';
    }
    int base=AT_FDCWD,ok=0,probe=p->discover && !p->split;
    size_t pos=0,end=0;
    for (;;) {
        if (pos==end) {
            if (files && tree_drain(w,fd,buf,start,names,files)) break;
            files=0;
            ssize_t got=getdents64(fd,buf,TREE_BYTES);
            if (got<=0) {
                if (got<0 && errno==EINTR) continue;
                ok=got==0;
                break;
            }
            end=(size_t)got;
            /* Metadata can miss large or deeply nested directories.
               A nearly full batch can itself indicate another refill. */
            if (defer && TREE_BYTES-end<sizeof(struct dirent64)) {
                pthread_mutex_lock(&p->pending->lock);
                p->pending->share=1;
                pthread_mutex_unlock(&p->pending->lock);
            }
            pos=0;
            if (probe) {
                int dirs=0;
                for (size_t at=0;at<end && dirs<TREE_WIDE;) {
                    const struct dirent64 *d=tree_entry(buf+at,end-at);
                    if (!d) goto finish;
                    if (d->d_type==DT_DIR && d->d_name[0]!='.') ++dirs;
                    at+=d->d_reclen;
                }
                /* Once a wide directory is found, all later entries,
                   including siblings in ancestor frames, become jobs.
                   Already collected regular files remain valid jobs. */
                if (dirs>=TREE_WIDE) p->split=1;
                probe=0;
            }
        }
        const struct dirent64 *ent=tree_entry(buf+pos,end-pos);
        if (!ent) break;
        size_t space=ent->d_reclen - offsetof(struct dirent64,d_name);
        size_t n=strnlen(ent->d_name,space);
        if (!n || n==space) break;
        pos+=ent->d_reclen;
        const char *name=ent->d_name;
        if (*name=='.') {
            if (!strcmp(name,".git") || !strcmp(name,".gitignore") ||
                !strcmp(name,".rgignore") || !strcmp(name,".ignore")) break;
            continue;
        }
        unsigned type=ent->d_type;
        if (type==DT_UNKNOWN) {
            struct stat st;
            if (fstatat(fd,name,&st,AT_SYMLINK_NOFOLLOW)) break;
            type=IFTODT(st.st_mode);
        }
        if (type!=DT_DIR && type!=DT_REG) continue;
        if (start+n>=PATH_MAX) break;
        /* Until a peer requests work, open files inline. A stale hint
           here only changes which worker eventually reads a file. */
        if (defer && type==DT_REG &&
            (files || atomic_load_explicit(&p->pending->waiting,memory_order_relaxed))) {
            /* Each validated record consumes at least header + 1 bytes. */
            size_t at=pos-space;
            names[files++]=(struct tree_leaf){(uint16_t)at,(uint16_t)n};
            continue;
        }
        /* Each worker reuses a single path while descending. Children
           overwrite only bytes beyond the parent prefix and never retain it. */
        char *path=w ? w->scratch : malloc(start+n+1);
        if (!path) break;
        if (!w) {
            memcpy(path,prefix,len);
            if (start>len) path[len]='/';
        }
        memcpy(path+start,name,n+1);
        /* Let other workers help with mixed-size subtrees. If
           there is no room, walk this subtree synchronously as usual. */
        if (w && type==DT_DIR && p->pending) {
            char *dirpath=strdup(path);
            if (dirpath) {
                struct tree_pending *q=p->pending;
                pthread_mutex_lock(&q->lock);
                int queued=q->count<TREE_DIRS;
                if (queued) {
                    q->dirs[q->count++]=dirpath;
                    if (q->waiting) pthread_cond_signal(&q->ready);
                }
                pthread_mutex_unlock(&q->lock);
                if (queued) continue;
                free(dirpath);
            }
        }
        if (type==DT_DIR && !p->shallow && (!p->split || w)) {
            int sub=openat(fd,name,O_RDONLY|O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC);
            int rc=sub<0 ? -1 : tree_collect(p,w,path,start+n,sub);
            if (!w) free(path);
            if (rc) break;
            continue;
        }
        if (w) {
            struct tree_file f={path,path+start,fd,0,0};
            if (tree_read(w,&f)) break;
            continue;
        }
        if (p->count==p->capacity) {
            size_t cap=p->capacity ? 2*p->capacity : 256;
            if (cap>SIZE_MAX/sizeof *p->files) { free(path); break; }
            struct tree_file *files=realloc(p->files,cap*sizeof *files);
            if (!files) { free(path); break; }
            p->files=files;
            p->capacity=cap;
        }
        if (base==AT_FDCWD && p->ndirs<TREE_DIRS) {
            int d=fcntl(fd,F_DUPFD_CLOEXEC,0);
            if (d>=0) p->dirs[p->ndirs++]=base=d;
        }
        const char *leaf=base==AT_FDCWD ? path : path+start;
        p->files[p->count++]=(struct tree_file){path,leaf,base,type==DT_DIR,0};
    }
finish:
    free(buf);
    if (syscall(SYS_close,fd)) ok=0;
    return ok ? 0 : -1;
}

/* --sort path orders entries within each directory before descending. */
static int tree_order(const void *left,const void *right) {
    const unsigned char *a=(const unsigned char *)((const struct tree_file *)left)->path;
    const unsigned char *b=(const unsigned char *)((const struct tree_file *)right)->path;
    while (*a && *a==*b) { ++a; ++b; }
    if (*a=='/') return -1;
    if (*b=='/') return 1;
    return *a-*b;
}

/* Count gaps before matching lines or a chunk boundary. Issue four
   independent comparisons at a time for long gaps. */
static size_t tree_newlines(const unsigned char *s,size_t n) {
    size_t count=0;
    const __m256i nl=_mm256_set1_epi8('\n');
    while (n>=128) {
#pragma GCC unroll 4
        for (size_t i=0;i<128;i+=32) {
            __m256i v=_mm256_loadu_si256((const __m256i_u *)(s+i));
            count+=__builtin_popcount((unsigned)_mm256_movemask_epi8(_mm256_cmpeq_epi8(v,nl)));
        }
        n-=128;
        s+=128;
    }
    while (n>=32) {
        __m256i v=_mm256_loadu_si256((const __m256i_u *)s);
        count+=__builtin_popcount((unsigned)_mm256_movemask_epi8(_mm256_cmpeq_epi8(v,nl)));
        n-=32;
        s+=32;
    }
    while (n--) count+=*s++=='\n';
    return count;
}

/* Output remains private to the worker until every file is validated.
   Grow once per full buffer and append each complete row without stdio. */
static int tree_emit(struct tree_worker *w,const char *path,size_t line,
                     const unsigned char *begin,size_t bytes) {
    char field[3*sizeof line+2],*digits=field+sizeof field;
    if (begin) *--digits=':';
    do {
        *--digits=(char)('0'+line%10);
        line/=10;
    } while (line);
    *--digits=':';
    size_t len=strlen(path),n=(size_t)(field+sizeof field-digits);
    size_t row=len+n+bytes+1;  /* path < PATH_MAX, bytes <= PTRDIFF_MAX */
    if (row>w->room-w->length) {
        if (row>PTRDIFF_MAX-w->length) return -1;
        size_t needed=w->length+row,cap=w->room;
        if (!cap) cap=32768;
        else if (cap<=PTRDIFF_MAX/2) cap*=2;
        if (cap<needed) cap=needed;
        char *next=w->room ? mremap(w->output,w->room,cap,MREMAP_MAYMOVE)
                           : mmap(NULL,cap,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
        if (next==MAP_FAILED) return -1;
        w->output=next;
        w->room=cap;
    }
    char *dst=w->output+w->length;
    memcpy(dst,path,len);
    memcpy(dst+len,digits,n);
    if (bytes) memcpy(dst+len+n,begin,bytes);
    dst[row-1]='\n';
    w->length+=row;
    return 0;
}

/* Validate the first 32 bytes while comparing the two mandatory bytes.
   A lane's unsigned minimum is zero exactly when that lane saw a NUL. */
static inline __m256i tree_hit_mask(const unsigned char *s,size_t offset,
                                    __m256i first,__m256i last,__m256i *minima) {
    __m256i a=_mm256_loadu_si256((const __m256i_u *)s);
    __m256i b=_mm256_loadu_si256((const __m256i_u *)(s+offset));
    *minima=_mm256_min_epu8(*minima,a);
    return _mm256_and_si256(_mm256_cmpeq_epi8(a,first),_mm256_cmpeq_epi8(b,last));
}

/* Fuse validation, newline counting and literal probes for numbered
   searches. Record only blocks with candidate starts. Deferring exact
   checks and formatting keeps libc calls out of the SIMD loop. */
struct tree_probe {
    uint64_t mask,lf;
    const unsigned char *pos;
    size_t line;
};

__attribute__((target("avx512bw")))
static int tree_numbered(struct tree_worker *w,struct tree_file *file,size_t n,
                         size_t *offset,int last_chunk) {
    const struct tree_plan *p=w->plan;
    const unsigned char *data=w->data,*end=data+n,*seen=data;
    size_t width=p->width,starts=n-width+1,line=*offset;
    const __m512i first=_mm512_set1_epi8(p->pattern[0]);
    const __m512i last=_mm512_set1_epi8(p->pattern[width-1]);
    const __m512i nl=_mm512_set1_epi8('\n');
    __m512i minima=_mm512_set1_epi8(-1);
    const unsigned char *s=data;
    enum { BLOCKS=128, SPAN=BLOCKS*64 };
    struct tree_probe probes[BLOCKS];
    while (starts) {
        /* At most one record per 64 starts, partial block included. */
        size_t limit=starts<SPAN ? starts : SPAN;
        size_t count=0;
        starts-=limit;
#pragma GCC unroll 4
        while (limit>=64) {
            __m512i a=_mm512_loadu_si512(s);
            __m512i b=_mm512_loadu_si512(s+width-1);
            uint64_t mask=_mm512_mask_cmpeq_epi8_mask(_mm512_cmpeq_epi8_mask(a,first),b,last);
            uint64_t lf=_mm512_cmpeq_epi8_mask(a,nl);
            minima=_mm512_min_epu8(minima,a);
            if (mask) probes[count++]=(struct tree_probe){mask,lf,s,line};
            line+=__builtin_popcountll(lf);
            limit-=64;
            s+=64;
        }
        /* Only the last span can have a partial block. Mask both loads
           and include these bytes in the scalar suffix checks below. */
        if (limit) {
            uint64_t valid=(UINT64_C(1)<<limit)-1;
            __m512i a=_mm512_maskz_loadu_epi8(valid,s);
            __m512i b=_mm512_maskz_loadu_epi8(valid,s+width-1);
            uint64_t mask=_mm512_mask_cmpeq_epi8_mask(_mm512_mask_cmpeq_epi8_mask(valid,a,first),b,last);
            uint64_t lf=_mm512_cmpeq_epi8_mask(a,nl);
            if (mask) probes[count++]=(struct tree_probe){mask,lf,s,line};
        }
        for (size_t i=0;i<count;i++) {
            uint64_t mask=probes[i].mask;
            const unsigned char *block=probes[i].pos;
            do {
                const unsigned char *at=block+__builtin_ctzll(mask);
                /* The low set bit is the next start. Earlier newline
                   bits add to the line number at the block boundary. */
                uint64_t before=probes[i].lf & ((mask & -mask)-1);
                mask&=mask-1;
                if (at<seen || memcmp(at,p->pattern,width)) continue;
                const unsigned char *after=at+width;
                const unsigned char *stop=memchr(after,'\n',(size_t)(end-after));
                if (!stop) stop=end;
                ++file->hits;
                const unsigned char *prev=memrchr(seen,'\n',(size_t)(at-seen));
                const unsigned char *begin=prev ? prev+1 : seen;
                size_t number=probes[i].line+__builtin_popcountll(before);
                if (tree_emit(w,file->path,number,begin,(size_t)(stop-begin))) return -1;
                seen=stop+(stop<end);
            } while(mask);
        }
    }
    if (!p->text && (_mm512_cmpeq_epi8_mask(minima,_mm512_setzero_si512()) ||
                     memchr(s,0,(size_t)(end-s)))) return -1;
    if (!last_chunk) *offset=line+tree_newlines(s,(size_t)(end-s));
    return 0;
}

static int tree_scan(struct tree_worker *w,struct tree_file *file,size_t n,
                     size_t *offset,int first_chunk,int last_chunk) {
    const struct tree_plan *p=w->plan;
    const unsigned char *data=w->data,*end=data+n,*seen=data;
    const size_t width=p->width;
    if (first_chunk && ((n>=3 && !memcmp(data,"\xef\xbb\xbf",3)) ||
        (n>=2 && (!memcmp(data,"\xfe\xff",2) || !memcmp(data,"\xff\xfe",2))))) return -1;
    if (n<width) {
        if (p->numbers) *offset+=tree_newlines(data,n);
        return !p->text && memchr(data,0,n) ? -1 : 0;
    }
    if (p->numbers && __builtin_cpu_supports("avx512bw")) return tree_numbered(w,file,n,offset,last_chunk);
    const __m256i first=_mm256_set1_epi8(p->pattern[0]);
    const __m256i last=_mm256_set1_epi8(p->pattern[width-1]);
    __m256i minima=_mm256_set1_epi8(-1);
    size_t line=*offset,starts=n-width+1;
    size_t i=0;
    while (starts) {
        const unsigned char *s=data+i;
        uint64_t mask;
        if (starts>=64) {
            if (starts>2048) __builtin_prefetch(s+2048,0,3);
            __m256i a=tree_hit_mask(s,width-1,first,last,&minima);
            __m256i b=tree_hit_mask(s+32,width-1,first,last,&minima);
            mask=(unsigned)_mm256_movemask_epi8(a) | (uint64_t)(unsigned)_mm256_movemask_epi8(b)<<32;
            i+=64;
            starts-=64;
        } else {
            if (!memchr(s,p->pattern[0],starts)) break;
            mask=(1ULL<<starts)-1;
            starts=0;
        }
        while (mask) {
            const unsigned char *at=s+__builtin_ctzll(mask);
            mask&=mask-1;
            if (at<seen || *at!=(unsigned char)p->pattern[0] || memcmp(at,p->pattern,width)) continue;
            const unsigned char *after=at+width;
            const unsigned char *nl=memchr(after,'\n',(size_t)(end-after));
            ++file->hits;
            if (p->numbers) {
                size_t gap=(size_t)(at-seen);
                line+=tree_newlines(seen,gap);
                const unsigned char *prev=memrchr(seen,'\n',gap);
                const unsigned char *begin=prev ? prev+1 : seen;
                size_t bytes=(size_t)((nl ? nl : end)-begin);
                if (tree_emit(w,file->path,line++,begin,bytes)) return -1;
            }
            if (!nl) goto finish;
            seen=nl+1;
        }
    }
finish:
    /* i counts only complete SIMD blocks. Inspect the entire suffix,
       even after a match on the last unterminated line. */
    if (p->numbers && !last_chunk) *offset=line+tree_newlines(seen,(size_t)(end-seen));
    if (!p->text && (_mm256_movemask_epi8(_mm256_cmpeq_epi8(minima,_mm256_setzero_si256())) ||
                      memchr(data+i,0,n-i))) return -1;
    return 0;
}

/* Scan complete lines while the data is hot. Preserve the unfinished
   suffix for the next read. Grow only when one line fills the buffer.
   A short read is not EOF. Only the start of the file can contain a BOM. */
static int tree_read(struct tree_worker *w,struct tree_file *file) {
    /* Workers run to completion without pthread cancellation. Use the
       Linux calls directly, checking each read and close independently. */
    int fd=(int)syscall(SYS_openat,file->dir,file->name,O_RDONLY|O_NOFOLLOW|O_NONBLOCK|O_CLOEXEC);
    if (fd<0) return -1;
    size_t used=0,offset=1;
    int first_chunk=1;
    for (;;) {
        if (used==w->capacity) {
            if (used>PTRDIFF_MAX/2) { syscall(SYS_close,fd); return -1; }
            size_t cap=used ? 2*used : TREE_CHUNK;
            unsigned char *next=w->data ? realloc(w->data,cap) : aligned_alloc(64,cap);
            if (!next) { syscall(SYS_close,fd); return -1; }
            w->capacity=cap;
            w->data=next;
        }
        ssize_t got=syscall(SYS_read,fd,w->data+used,w->capacity-used);
        if (got==0) break;
        if (got<0) {
            if (errno==EINTR) continue;
            syscall(SYS_close,fd);
            return -1;
        }
        used+=(size_t)got;
        if (used==w->capacity) {
            const unsigned char *last=memrchr(w->data,'\n',used);
            if (!last) continue;
            size_t length=(size_t)(last-w->data)+1;
            if (tree_scan(w,file,length,&offset,first_chunk,0)) { syscall(SYS_close,fd); return -1; }
            first_chunk=0;
            used-=length;
            memmove(w->data,w->data+length,used);
        }
    }
    if (syscall(SYS_close,fd)) return -1;
    if (used && tree_scan(w,file,used,&offset,first_chunk,1)) return -1;
    if (w->plan->split && !w->plan->numbers && file->hits)
        return tree_emit(w,file->path,file->hits,NULL,0);
    return 0;
}

static void *tree_run(void *arg) {
    struct tree_worker *w=arg;
    /* Wide roots open many files in parallel. Detach each worker's
       descriptor table before opening any file. UINT_MAX is outside
       the valid fd range. A failed call keeps the shared table. */
#if defined(SYS_close_range) && defined(CLOSE_RANGE_UNSHARE)
    if (w->plan->split) (void)syscall(SYS_close_range,UINT_MAX,UINT_MAX,CLOSE_RANGE_UNSHARE);
#endif
    struct tree_plan *p=w->plan;
    struct tree_pending *q=p->pending;
    if (q) {
        pthread_mutex_lock(&q->lock);
        ++q->workers;
        pthread_mutex_unlock(&q->lock);
    }
    char scratch[PATH_MAX];
    w->scratch=scratch;
    size_t batch=p->split ? 1 : TREE_BATCH;
    while (!w->failed) {
        size_t i=atomic_fetch_add_explicit(&p->next,batch,memory_order_relaxed);
        if (i>=p->count) break;
        size_t limit=p->count-i<batch ? p->count : i+batch;
        for (;i<limit;++i) {
            struct tree_file *f=&p->files[i];
            if (!f->directory) {
                if (tree_read(w,f)) { w->failed=1; break; }
            } else {
                int sub=openat(f->dir,f->name,O_RDONLY|O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC);
                if (sub<0 || tree_collect(p,w,f->path,strlen(f->path),sub)) { w->failed=1; break; }
            }
        }
    }
    /* Only wait for file work if a large directory was observed.
       Between batches, wait while another worker can still publish.
       The last worker wakes its peers even after a failed read. */
    while (q) {
        struct tree_claim claim;
        size_t stolen=0;
        char *path=NULL;
        pthread_mutex_lock(&q->lock);
        while (!w->failed) {
            if (q->count) { path=q->dirs[--q->count]; break; }
            if (!q->share) break;
            stolen=tree_steal(q,&claim);
            if (stolen || q->waiting+1==q->workers) break;
            ++q->waiting;
            pthread_cond_wait(&q->ready,&q->lock);
            --q->waiting;
        }
        if (!path && !stolen) {
            --q->workers;
            if (q->waiting) pthread_cond_broadcast(&q->ready);
            pthread_mutex_unlock(&q->lock);
            break;
        }
        pthread_mutex_unlock(&q->lock);
        if (!path) {
            for (size_t j=0;j<stolen;++j) {
                char *name=claim.paths[j];
                struct tree_file f={name,name,AT_FDCWD,0,0};
                if (tree_read(w,&f)) { w->failed=1; break; }
            }
            continue;
        }
        int sub=open(path,O_RDONLY|O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC);
        if (sub<0 || tree_collect(p,w,path,strlen(path),sub)) w->failed=1;
        free(path);
    }
    w->scratch=NULL;
    free(w->data);
    return NULL;
}

/* vmsplice may keep references to submitted pages after return. Only
   transfer private final mappings, then unmap them without writing again.
   Use write for other sinks or when the kernel rejects the optimization. */
static int tree_transfer(const struct tree_worker *w) {
    char *p=w->output;
    size_t left=w->length;
    int capacity=left>=65536 ? fcntl(STDOUT_FILENO,F_GETPIPE_SZ) : -1;
    int flags=capacity>0 ? fcntl(STDOUT_FILENO,F_GETFL) : -1;
    int splice_ok=flags>=0 && (flags&(O_ACCMODE|O_NONBLOCK|O_DIRECT))==O_WRONLY;
    /* When handing off many pages, allow a pipe reader to drain larger
       batches. Do not reduce an existing capacity or require resizing. */
    if (splice_ok && left>=262144) {
        int desired=left<1048576 ? (int)left : 1048576;
        if (capacity<desired)
            (void)fcntl(STDOUT_FILENO,F_SETPIPE_SZ,desired);
    }
    while (left) {
        struct iovec io={p,left};
        ssize_t sent=splice_ok ? vmsplice(STDOUT_FILENO,&io,1,0) : write(STDOUT_FILENO,p,left);
        if (sent<0 && errno==EINTR) continue;
        if (sent<=0) {
            if (!splice_ok) return -1;
            splice_ok=0;
            continue;
        }
        left-=(size_t)sent;
        p+=sent;
    }
    return 0;
}

/* On filesystems with ordinary Unix link counts, directories with
   many child directories tend to have more work. Start those first.
   A directory at least as large as a read buffer is a hint to keep
   idle workers available between batches. Neither hint filters files.
   Bound metadata requests even for enormous roots. */
static void tree_prioritize(struct tree_plan *p) {
    nlink_t weight[TREE_DIRS];
    size_t n=p->count<TREE_DIRS ? p->count : TREE_DIRS;
    for (size_t i=0;i<n;++i) {
        struct tree_file job=p->files[i];
        struct stat st;
        nlink_t links=0;
        if (job.directory && !fstatat(job.dir,job.name,&st,AT_SYMLINK_NOFOLLOW)) {
            links=st.st_nlink;
            if (st.st_size>=TREE_BYTES) p->pending->share=1;
        }
        size_t j=i;
        while (j && weight[j-1]<links) {
            p->files[j]=p->files[j-1];
            weight[j]=weight[j-1];
            --j;
        }
        p->files[j]=job;
        weight[j]=links;
    }
}

static int tree_process(struct tree_plan *p,int single,int sort) {
    /* On x86-64 these workers fit a cache line each. Keep frequently
       updated output cursors off their neighbors' cache lines. */
    _Alignas(64) struct tree_worker worker[TREE_THREADS]={0};
    pthread_t threads[TREE_THREADS];
    int jobs=1;
    cpu_set_t cpus;
    if (!single && !sched_getaffinity(0,sizeof cpus,&cpus)) jobs=CPU_COUNT(&cpus);
    struct tree_pending pending={.lock=PTHREAD_MUTEX_INITIALIZER,.ready=PTHREAD_COND_INITIALIZER};
    if (p->split && jobs>1) {
        p->pending=&pending;
        tree_prioritize(p);
    }
    int active=1;
    size_t batch=p->split ? 1 : TREE_BATCH;
    while (active<jobs && active<TREE_THREADS && (size_t)active*batch<p->count) {
        worker[active].plan=p;
        if (pthread_create(&threads[active],NULL,tree_run,&worker[active])) break;
        ++active;
    }
    worker[0].plan=p;
    tree_run(worker);
    for (int i=1;i<active;++i) pthread_join(threads[i],NULL);
    while (pending.count) free(pending.dirs[--pending.count]);
    pthread_cond_destroy(&pending.ready);
    pthread_mutex_destroy(&pending.lock);
    p->pending=NULL;
    int status=1;
    for (int i=0;i<active;++i) if (worker[i].failed) status=-1;
    if (status==1) {
        if (p->numbers || p->split) {
            for (int i=0;i<active;++i) if (worker[i].length) {
                status=0;
                if (tree_transfer(worker+i)) { status=2; break; }
            }
        } else {
            /* Counts have no per-line ordering dependency. Keep scanning
               parallel and sort just the files that produced a row. */
            size_t count=0;
            for (size_t i=0;i<p->count;++i) if (p->files[i].hits) {
                struct tree_file match=p->files[i];
                p->files[i]=p->files[count];
                p->files[count++]=match;
            }
            if (sort && count) qsort(p->files,count,sizeof *p->files,tree_order);
            for (size_t i=0;i<count;++i) {
                status=0;
                if (printf("%s:%zu\n",p->files[i].path,p->files[i].hits)<0) { status=2; break; }
            }
        }
        if (fflush(stdout) || ferror(stdout)) status=2;
    }
    for (int i=0;i<active;++i)
        if (worker[i].room && munmap(worker[i].output,worker[i].room)) status=2;
    return status;
}

static int tree_search(int argc,char **argv) {
    int fixed=0,single=0,count=0,sort=0,i=1;
    struct tree_plan p={0};
    for (;i<argc && argv[i][0]=='-';++i) {
        const char *a=argv[i];
        if (!strcmp(a,"-n") || !strcmp(a,"--line-number")) p.numbers=1;
        else if (!strcmp(a,"-c") || !strcmp(a,"--count")) count=1;
        else if (!strcmp(a,"-F") || !strcmp(a,"--fixed-strings")) fixed=1;
        else if (!strcmp(a,"-a") || !strcmp(a,"--text")) p.text=1;
        else if (!strcmp(a,"-j1")) single=1;
        else if (!strcmp(a,"-j") && i+1<argc && !strcmp(argv[i+1],"1")) { single=1; ++i; }
        else if (!strcmp(a,"--sort") && i+1<argc && !strcmp(argv[i+1],"path")) { sort=1; ++i; }
        else if (!strcmp(a,"--no-config")) continue;
        else if (!strcmp(a,"--")) { ++i; break; }
        else return -1;
    }
    if (argc-i!=2 || p.numbers==count || isatty(STDOUT_FILENO)) return -1;
    p.pattern=argv[i];
    p.width=strlen(p.pattern);
    if (!p.width || strchr(p.pattern,'\n') || (!fixed && strpbrk(p.pattern,"\\.^$*+?{}[]()|")))
        return -1;
    const char *root=argv[i+1];
    size_t len=strlen(root);
    if (!len || len>=PATH_MAX || root[0]=='-') return -1;
    int fd=open(root,O_RDONLY|O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC);
    if (fd<0) return -1;
    /* Only unsorted parallel walks may switch from collecting files
       to distributing whole directories. */
    p.discover=!single && !sort;
    p.split=single && !sort;
    /* With one worker and no ordering requirement, consume files as
       they arrive. The worker stages all output until traversal
       succeeds, just as in the parallel subtree path. */
    if (single && p.split) {
        char scratch[PATH_MAX];
        struct tree_worker w={.plan=&p,.scratch=scratch};
        int rc=tree_collect(&p,&w,root,len,fd);
        free(w.data);
        if (!rc) {
            rc=w.length ? (tree_transfer(&w) ? 2 : 0) : 1;
            if (fflush(stdout) || ferror(stdout)) rc=2;
        }
        if (w.room && munmap(w.output,w.room)) rc=2;
        return rc;
    }
    int rc=tree_collect(&p,NULL,root,len,fd);
    if (!rc) {
        if (sort && p.numbers && p.count) qsort(p.files,p.count,sizeof *p.files,tree_order);
        rc=tree_process(&p,single || (sort && p.numbers),sort);
    }
    for (int j=0;j<p.ndirs;++j) close(p.dirs[j]);
    for (size_t j=0;j<p.count;++j) free(p.files[j].path);
    free(p.files);
    return rc;
}
#endif
