/* Plain directory trees, one literal, -n or -c. Collect files first so
   unsupported input can fall back before anything reaches stdout. */
#ifndef CGREP_TREE_H
#define CGREP_TREE_H
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <immintrin.h>
#include <limits.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

enum { TREE_THREADS=16, TREE_DIRS=256, TREE_BATCH=8 };
struct tree_file {
    char *path;
    const char *name;
    int dir;
    size_t hits;
};

struct tree_plan {
    struct tree_file *files;
    size_t count,capacity;
    int dirs[TREE_DIRS],ndirs;
    const char *pattern;
    size_t width;
    int numbers,text;
    atomic_size_t next;
};

struct tree_worker {
    struct tree_plan *plan;
    unsigned char *data;
    size_t capacity;
    char *output;
    size_t length;
    FILE *out;
    int failed;
};

/* Reuse a directory descriptor for relative opens. If the descriptor
   budget is spent, the full path remains valid for openat(AT_FDCWD). */
static int tree_collect(struct tree_plan *p,const char *prefix,size_t len,int fd) {
    DIR *dir=fdopendir(fd);
    if (!dir) { close(fd); return -1; }
    int base=AT_FDCWD,ok=0;
    for (;;) {
        errno=0;
        struct dirent *ent=readdir(dir);
        if (!ent) { ok=errno==0; break; }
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
        size_t start=len+(prefix[len-1]!='/'),n=strlen(name);
        if (start+n>=PATH_MAX) break;
        char *path=malloc(start+n+1);
        if (!path) break;
        memcpy(path,prefix,len);
        if (start>len) path[len]='/';
        memcpy(path+start,name,n+1);
        if (type==DT_DIR) {
            int sub=openat(fd,name,O_RDONLY|O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC);
            int rc=sub<0 ? -1 : tree_collect(p,path,start+n,sub);
            free(path);
            if (rc) break;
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
        p->files[p->count++]=(struct tree_file){path,base==AT_FDCWD ? path : path+start,base,0};
    }
    if (closedir(dir)) ok=0;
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

/* Count newlines only across gaps leading to a matching line. */
static size_t tree_newlines(const unsigned char *s,size_t n) {
    size_t count=0;
    const __m256i nl=_mm256_set1_epi8('\n');
    while (n>=32) {
        __m256i v=_mm256_loadu_si256((const __m256i_u *)s);
        count+=__builtin_popcount((unsigned)_mm256_movemask_epi8(_mm256_cmpeq_epi8(v,nl)));
        s+=32;
        n-=32;
    }
    while (n--) count+=*s++=='\n';
    return count;
}

static int tree_scan(struct tree_worker *w,struct tree_file *file,size_t n) {
    const struct tree_plan *p=w->plan;
    const unsigned char *data=w->data,*end=data+n,*seen=data;
    const size_t width=p->width;
    if ((n>=3 && !memcmp(data,"\xef\xbb\xbf",3)) ||
        (n>=2 && (!memcmp(data,"\xfe\xff",2) || !memcmp(data,"\xff\xfe",2)))) return -1;
    if (!p->text && memchr(data,0,n)) return -1;
    if (n<width) return 0;
    if (n-width<31 && !memchr(data,p->pattern[0],n-width+1)) return 0;
    const __m256i first=_mm256_set1_epi8(p->pattern[0]);
    const __m256i last=_mm256_set1_epi8(p->pattern[width-1]);
    size_t line=1,starts=n-width+1;
    for (size_t i=0;i<starts;i+=32) {
        const unsigned char *s=data+i;
        unsigned mask;
        if (starts-i>=32) {
            __m256i x=_mm256_loadu_si256((const __m256i_u *)s);
            __m256i y=_mm256_loadu_si256((const __m256i_u *)(s+width-1));
            mask=(unsigned)_mm256_movemask_epi8(_mm256_and_si256(
                _mm256_cmpeq_epi8(x,first),_mm256_cmpeq_epi8(y,last)));
        } else {
            mask=(1u<<(starts-i))-1;
        }
        while (mask) {
            const unsigned char *at=s+__builtin_ctz(mask);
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
                if (fprintf(w->out,"%s:%zu:",file->path,line++)<0 ||
                    fwrite_unlocked(begin,1,bytes,w->out)!=bytes ||
                    putc_unlocked('\n',w->out)==EOF) return -1;
            }
            if (!nl) return 0;
            seen=nl+1;
        }
    }
    return 0;
}

/* One reusable read buffer per worker. Short reads are not EOF. */
static int tree_read(struct tree_worker *w,struct tree_file *file) {
    int fd=openat(file->dir,file->name,O_RDONLY|O_NOFOLLOW|O_NONBLOCK|O_CLOEXEC);
    if (fd<0) return -1;
    size_t used=0;
    for (;;) {
        if (used==w->capacity) {
            if (used>PTRDIFF_MAX/2) { close(fd); return -1; }
            size_t cap=used ? 2*used : 256*1024;
            unsigned char *next=realloc(w->data,cap);
            if (!next) { close(fd); return -1; }
            w->capacity=cap;
            w->data=next;
        }
        ssize_t got=read(fd,w->data+used,w->capacity-used);
        if (got==0) break;
        if (got<0) {
            if (errno==EINTR) continue;
            close(fd);
            return -1;
        }
        used+=(size_t)got;
    }
    if (close(fd)) return -1;
    return tree_scan(w,file,used);
}

static void *tree_run(void *arg) {
    struct tree_worker *w=arg;
    struct tree_plan *p=w->plan;
    if (p->numbers) {
        w->out=open_memstream(&w->output,&w->length);
        if (!w->out) { w->failed=1; return NULL; }
    }
    while (!w->failed) {
        size_t i=atomic_fetch_add_explicit(&p->next,TREE_BATCH,memory_order_relaxed);
        if (i>=p->count) break;
        size_t limit=p->count-i<TREE_BATCH ? p->count : i+TREE_BATCH;
        for (;i<limit;++i) {
            if (tree_read(w,p->files+i)) { w->failed=1; break; }
        }
    }
    free(w->data);
    if (w->out && fclose(w->out)) w->failed=1;
    return NULL;
}

static int tree_process(struct tree_plan *p,int single,int sort) {
    struct tree_worker worker[TREE_THREADS]={0};
    pthread_t threads[TREE_THREADS];
    int jobs=1;
    cpu_set_t cpus;
    if (!single && !sched_getaffinity(0,sizeof cpus,&cpus)) jobs=CPU_COUNT(&cpus);
    int active=1;
    while (active<jobs && active<TREE_THREADS && (size_t)active*TREE_BATCH<p->count) {
        worker[active].plan=p;
        if (pthread_create(&threads[active],NULL,tree_run,&worker[active])) break;
        ++active;
    }
    worker[0].plan=p;
    tree_run(worker);
    for (int i=1;i<active;++i) pthread_join(threads[i],NULL);
    int status=1;
    for (int i=0;i<active;++i) if (worker[i].failed) status=-1;
    if (status==1) {
        if (p->numbers) {
            for (int i=0;i<active;++i) if (worker[i].length) {
                size_t n=worker[i].length;
                status=0;
                if (fwrite(worker[i].output,1,n,stdout)!=n) { status=2; break; }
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
    for (int i=0;i<active;++i) free(worker[i].output);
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
    int rc=tree_collect(&p,root,len,fd);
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
