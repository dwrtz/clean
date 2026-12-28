/* Optional live-file positional index. Build without a query. Each printable
   triple owns a sorted list of (row, byte column) pairs, never a hit count.
   Directory indexes also pack the text to avoid reopening thousands of files.
   All structures are local to this ABI. Only use private, trusted indexes. */
#ifndef CGREP_INDEX_H
#define CGREP_INDEX_H
#include <poll.h>
#include <sys/inotify.h>

enum { IX_BASE=95, IX_KEYS=IX_BASE*IX_BASE*IX_BASE, IX_LIMIT=32 };
struct ix_header {
    uint64_t magic;
    uint32_t bytes, rows, count, tree, postings, reserved, dirs, names;
};
static const uint64_t ix_magic=UINT64_C(0x36474e49504c4343);

struct ix_file {
    uint64_t dev, ino, size;
    struct timespec mtime, ctime;
    uint32_t first, name;
};
struct ix_input {
    struct tree_plan plan;
    int tree;
    struct ix_file *dirs;
    char *names;
    size_t ndirs,room,used,capacity,prefix;
};

static void ix_require(int ok) {
    if (!ok) {
        fputs("cgrep: invalid, unsupported or stale index/input\n",stderr);
        exit(2);
    }
}

/* Offsets address a tightly packed sequence of NUL-terminated paths
   relative to the indexed root. The root itself is the empty path. */
static uint32_t ix_add_name(struct ix_input *in,const char *s) {
    size_t n=strlen(s)+1,at=in->used;
    ix_require(n<=UINT32_MAX-at);
    if (at+n>in->capacity) {
        in->capacity=(at+n)*2;
        in->names=realloc(in->names,in->capacity);
        if (!in->names) fail("index names");
    }
    memcpy(in->names+at,s,n);
    in->used+=n;
    return (uint32_t)at;
}

static void ix_add_dir(struct ix_input *in,const char *name) {
    ix_require(in->ndirs<UINT32_MAX);
    if (in->ndirs==in->room) {
        in->room=in->room ? 2*in->room : 64;
        in->dirs=realloc(in->dirs,in->room*sizeof *in->dirs);
        if (!in->dirs) fail("index directories");
    }
    in->dirs[in->ndirs++]=(struct ix_file){.name=ix_add_name(in,name)};
}

/* Enumerate breadth first. Each directory, including an empty one,
   contributes a stamp and a contiguous range of regular file records.
   The same collector rejects ignore rules in every visited directory. */
static void ix_list(struct ix_input *in,const char *root) {
    struct tree_plan *p=&in->plan;
    size_t n=strlen(root);
    ix_require(n && n<PATH_MAX);
    int base=open(root,O_RDONLY|O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC);
    if (base<0) {
        p->files=calloc(1,sizeof *p->files);
        if (!p->files || !(p->files->path=strdup(root))) fail("index");
        p->files->name=p->files->path;
        p->files->dir=AT_FDCWD;
        p->count=1;
        return;
    }
    in->tree=1;
    in->prefix=n+(root[n-1]!='/');
    ix_add_dir(in,"");
    for (size_t i=0;i<in->ndirs;++i) {
        struct ix_file *dir=in->dirs+i;
        const char *rel=in->names+dir->name;
        char path[PATH_MAX];
        int len=snprintf(path,sizeof path,"%s%s%s",root,i && n<in->prefix ? "/" : "",rel);
        ix_require(len>0 && (size_t)len<sizeof path);
        int fd=i ? openat(base,rel,O_RDONLY|O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC) : dup(base);
        struct stat st;
        ix_require(fd>=0 && !fstat(fd,&st));
        *dir=(struct ix_file){st.st_dev,st.st_ino,st.st_size,st.st_mtim,st.st_ctim,
                               (uint32_t)p->count,dir->name};
        struct tree_plan entries={.shallow=1};
        ix_require(!tree_collect(&entries,NULL,path,(size_t)len,fd));
        for (size_t j=0;j<entries.count;++j) {
            char *s=entries.files[j].path;
            if (entries.files[j].directory) {
                ix_add_dir(in,s+in->prefix);
                free(s);
                continue;
            }
            ix_require(p->count<UINT32_MAX);
            if (p->count==p->capacity) {
                p->capacity=p->capacity ? p->capacity*2 : 256;
                p->files=realloc(p->files,p->capacity*sizeof *p->files);
                if (!p->files) fail("index files");
            }
            p->files[p->count++]=(struct tree_file){s,s,AT_FDCWD,0,0};
        }
        for (int j=0;j<entries.ndirs;++j) close(entries.dirs[j]);
        free(entries.files);
    }
    close(base);
}

static void ix_free(struct ix_input *in) {
    for (int i=0;i<in->plan.ndirs;++i) close(in->plan.dirs[i]);
    for (size_t i=0;i<in->plan.count;++i) free(in->plan.files[i].path);
    free(in->names); free(in->dirs);
    free(in->plan.files);
}

static int ix_same(const struct ix_file *f,const struct stat *s) {
    return f->dev==s->st_dev && f->ino==s->st_ino &&
        f->size==(uint64_t)s->st_size && f->mtime.tv_sec==s->st_mtim.tv_sec &&
        f->mtime.tv_nsec==s->st_mtim.tv_nsec && f->ctime.tv_sec==s->st_ctim.tv_sec &&
        f->ctime.tv_nsec==s->st_ctim.tv_nsec;
}

static inline unsigned ix_key(const unsigned char *p) {
    unsigned a=p[0]-32u,b=p[1]-32u,c=p[2]-32u;
    if (a>=IX_BASE || b>=IX_BASE || c>=IX_BASE) return IX_KEYS;
    return (a*IX_BASE+b)*IX_BASE+c;
}

static void ix_write(FILE *out,const void *data,size_t bytes) {
    if (bytes && fwrite(data,1,bytes,out)!=bytes) fail("write index");
}

/* Compact common positions into one word. The all-ones escape carries
   two full words for long lines and large row numbers. */
static uint32_t ix_pack(uint32_t r,uint32_t col) {
    if (r>=(1u<<22) || col>=1024) return UINT32_MAX;
    return (r<<10)|col;
}

/* For each printable triple ending in a digit, retain the common
   preceding bytes and minimum run of further digits within the row.
   A query may use a list as an exact match only when every occurrence
   supplies the required context. Mixed contexts use the regular scan. */
enum { IX_DIGIT_KEYS=IX_BASE*IX_BASE*10 };
struct ix_context {
    unsigned char before[4],common,digits,seen;
};

static unsigned ix_slot(unsigned k,unsigned d) {
    return (k/IX_BASE)*10+d;
}

static void ix_note(struct ix_context *c,const unsigned char *p,size_t left,size_t right) {
    unsigned extra=0;
    while (extra<right && extra<MAX_DIGITS && digit(p[3+extra])) ++extra;
    if (!c->seen) {
        c->seen=1;
        c->digits=extra;
        c->common=left<sizeof c->before ? left : sizeof c->before;
        for (unsigned i=0;i<c->common;++i) c->before[i]=p[-1-(int)i];
    } else {
        if (extra<c->digits) c->digits=extra;
        unsigned n=0;
        while (n<c->common && n<left && c->before[n]==p[-1-(int)n]) ++n;
        c->common=n;
    }
}

/* Pack rows with similar prefixes together. Reading the text of many
   hits with the same leading token then touches fewer cold pages. */
static unsigned ix_prefix(const unsigned char *p,const unsigned char *end) {
    while (p<end && (*p==' ' || *p=='\t')) ++p;
    unsigned key=0;
    for (int i=0;i<6 && p<end;++i) key=(key*257)^*p++;
    return (key*2654435761u)>>16;
}

static void ix_cluster(FILE *out,const unsigned char *data,const uint32_t *row,
                       const struct ix_header *h) {
    uint32_t *loc=malloc((h->rows+1ULL)*sizeof *loc);
    uint32_t *group=calloc(65536,sizeof *group);
    unsigned char *packed=malloc((size_t)h->bytes+h->rows+1);
    if (!loc || !group || !packed) fail("index text");
    for (uint32_t i=0;i<h->rows;++i) {
        loc[i]=ix_prefix(data+row[i],data+row[i+1]);
        group[loc[i]]+=row[i+1]-row[i]+1;
    }
    uint32_t at=0;
    for (unsigned i=0;i<65536;++i) {
        uint32_t n=group[i];
        group[i]=at;
        at+=n;
    }
    for (uint32_t i=0;i<h->rows;++i) {
        uint32_t k=loc[i],n=row[i+1]-row[i];
        loc[i]=group[k];
        /* Inline common lengths so a hit needs one random directory read. */
        packed[loc[i]]=n<255 ? (unsigned char)n : 255;
        memcpy(packed+loc[i]+1,data+row[i],n);
        group[k]+=n+1;
    }
    ix_write(out,loc,h->rows*sizeof *loc);
    ix_write(out,packed,(size_t)h->bytes+h->rows);
    free(packed); free(group); free(loc);
}

/* Read each regular file once and recheck its identity after the read.
   Line offsets omit the phantom empty row following a final newline. */
static int ix_build(const char *root,const char *dest) {
    struct ix_input in={0};
    ix_list(&in,root);
    struct ix_header h={.magic=ix_magic,.tree=in.tree,.count=(uint32_t)in.plan.count};
    struct ix_file *files=calloc(h.count+1ULL,sizeof *files);
    unsigned char *data=malloc(1);
    if (!files || !data) fail("index");
    size_t capacity=1;
    for (uint32_t i=0;i<h.count;++i) {
        struct tree_file *f=&in.plan.files[i];
        int fd=openat(f->dir,f->name,O_RDONLY|O_NOFOLLOW|O_NONBLOCK|O_CLOEXEC);
        struct stat st;
        if (fd<0 || fstat(fd,&st)) fail(f->path);
        ix_require(S_ISREG(st.st_mode) && (uint64_t)st.st_size<=INT32_MAX-h.bytes);
        files[i]=(struct ix_file){st.st_dev,st.st_ino,st.st_size,st.st_mtim,st.st_ctim,h.rows,0};
        if (in.tree) files[i].name=ix_add_name(&in,f->path+in.prefix);
        size_t n=(size_t)st.st_size;
        if (capacity<h.bytes+n) {
            capacity=2*(h.bytes+n);
            data=realloc(data,capacity);
            if (!data) fail("index");
        }
        unsigned char *start=data+h.bytes;
        for (size_t j=0;j<n;) {
            ssize_t got=read(fd,start+j,n-j);
            if (got<0 && errno==EINTR) continue;
            if (got<0) fail(f->path);
            ix_require(got>0);
            j+=(size_t)got;
        }
        if (fstat(fd,&st) || close(fd)) fail(f->path);
        ix_require(S_ISREG(st.st_mode) && ix_same(files+i,&st));
        if (in.tree && n) {
            ix_require(!memchr(start,0,n) && !(n>=3 && !memcmp(start,"\xef\xbb\xbf",3)) &&
                       !(n>=2 && (!memcmp(start,"\xfe\xff",2) || !memcmp(start,"\xff\xfe",2))));
        }
        h.rows+=(uint32_t)tree_newlines(start,n)+(n && start[n-1]!='\n');
        h.bytes+=(uint32_t)n;
    }
    uint32_t *row=malloc((h.rows+1ULL)*sizeof *row);
    uint32_t *off=calloc(IX_KEYS+1,sizeof *off);
    if (!row || !off) fail("index");
    uint32_t r=0,pos=0;
    for (uint32_t i=0;i<h.count;++i) {
        uint32_t end=pos+(uint32_t)files[i].size;
        while (pos<end) {
            row[r++]=pos;
            unsigned char *nl=memchr(data+pos,'\n',end-pos);
            pos=nl ? (uint32_t)(nl-data)+1 : end;
        }
    }
    ix_require(r==h.rows);
    row[r]=h.bytes;
    struct ix_context *ctx=calloc(IX_DIGIT_KEYS,sizeof *ctx);
    if (!ctx) fail("index");
    /* Two passes size and then fill the packed lists. A triple cannot span two files. */
    for (r=0;r<h.rows;++r)
        for (uint32_t j=row[r];j+3<=row[r+1];++j) {
            unsigned k=ix_key(data+j);
            if (k==IX_KEYS) continue;
            if (!in.tree && digit(data[j+2]))
                ix_note(ctx+ix_slot(k,data[j+2]-'0'),data+j,j-row[r],row[r+1]-j-3);
            unsigned words=ix_pack(r,j-row[r])==UINT32_MAX ? 3 : 1;
            ix_require(words<=UINT32_MAX-h.postings);
            h.postings+=words;
            off[k]+=words;
        }
    uint32_t at=0;
    for (unsigned k=0;k<IX_KEYS;++k) {
        uint32_t n=off[k];
        off[k]=at;
        at+=n;
    }
    uint32_t *post=malloc((h.postings+1ULL)*sizeof *post);
    if (!post) fail("index");
    for (r=0;r<h.rows;++r)
        for (uint32_t j=row[r];j+3<=row[r+1];++j) {
            unsigned k=ix_key(data+j);
            if (k==IX_KEYS) continue;
            uint32_t key=ix_pack(r,j-row[r]);
            post[off[k]++]=key;
            if (key==UINT32_MAX) {
                post[off[k]++]=r;
                post[off[k]++]=j-row[r];
            }
        }
    memmove(off+1,off,IX_KEYS*sizeof *off);
    off[0]=0;
    int fd=open(dest,O_WRONLY|O_CREAT|O_EXCL|O_CLOEXEC,0600);
    if (fd<0) fail(dest);
    FILE *out=fdopen(fd,"wb");
    if (!out) fail(dest);
    h.dirs=(uint32_t)in.ndirs;
    h.names=(uint32_t)in.used;
    ix_write(out,&h,sizeof h);
    ix_write(out,in.dirs,h.dirs*sizeof *in.dirs);
    ix_write(out,files,h.count*sizeof *files);
    ix_write(out,row,(h.rows+1ULL)*sizeof *row);
    ix_write(out,off,(IX_KEYS+1)*sizeof *off);
    ix_write(out,post,h.postings*sizeof *post);
    if (in.tree) ix_cluster(out,data,row,&h);
    else ix_write(out,ctx,IX_DIGIT_KEYS*sizeof *ctx);
    free(ctx);
    ix_write(out,in.names,h.names);
    if (fclose(out)) fail(dest);
    free(post); free(off); free(row); free(data); free(files);
    ix_free(&in);
    return 0;
}

struct ix_view {
    const struct ix_header *h;
    const struct ix_file *files;
    const uint32_t *row,*off;
    const uint32_t *post,*loc;
    const unsigned char *data;
    const struct ix_file *dirs;
    const char *names,*root;
    const struct ix_context *ctx;
};

/* Compute the complete extent before forming pointers. Bound the nested
   offsets of every consulted list and row separately on the read path. */
static struct ix_view ix_open(const char *path,size_t *size) {
    int fd=open(path,O_RDONLY|O_NOFOLLOW|O_NONBLOCK|O_CLOEXEC);
    struct stat st;
    if (fd<0 || fstat(fd,&st)) fail(path);
    ix_require(S_ISREG(st.st_mode) && st.st_uid==geteuid() && !(st.st_mode&077) &&
               st.st_size>=(off_t)sizeof(struct ix_header));
    *size=(size_t)st.st_size;
    const struct ix_header *h=mmap(NULL,*size,PROT_READ,MAP_PRIVATE,fd,0);
    if (h==MAP_FAILED || close(fd)) fail(path);
    ix_require(h->magic==ix_magic && h->tree<=1 && h->bytes<=INT32_MAX &&
               h->rows<=h->bytes && h->postings<=3ULL*h->bytes && !h->reserved);
    size_t words=(size_t)h->rows+1+IX_KEYS+1;
    ix_require(h->tree ? h->dirs && (size_t)h->dirs+h->count<=h->names :
               !h->dirs && !h->names && h->count==1);
    ix_require(*size==sizeof *h+h->names+sizeof(struct ix_file)*((size_t)h->dirs+h->count)+sizeof(uint32_t)*words+
               sizeof(uint32_t)*h->postings+(h->tree ? (sizeof(uint32_t)+1)*h->rows+h->bytes :
               IX_DIGIT_KEYS*sizeof(struct ix_context)));
    const struct ix_file *dirs=(const void *)(h+1),*files=dirs+h->dirs;
    const uint32_t *row=(const void *)(files+h->count),*off=row+h->rows+1;
    const uint32_t *post=off+IX_KEYS+1;
    ix_require(!*row && row[h->rows]==h->bytes && !*off && off[IX_KEYS]==h->postings);
    const uint32_t *loc=post+h->postings;
    return (struct ix_view){h,files,row,off,post,loc,(const void *)(loc+(h->tree ? h->rows : 0)),
                            dirs,(const char *)h+*size-h->names,NULL,(const void *)loc};
}

struct ix_check {
    const struct ix_view *v;
    int root;
    atomic_size_t next;
};

static size_t ix_name_len(const struct ix_view *v,uint32_t off) {
    ix_require(off<v->h->names);
    size_t left=v->h->names-off;
    size_t n=strnlen(v->names+off,left<PATH_MAX ? left : PATH_MAX);
    ix_require(n<left && n<PATH_MAX);
    return n;
}

/* Validate entire directories as units. Read only the relative names.
   A prefixed output path is constructed only for a file with a hit. */
static void *ix_validate(void *arg) {
    struct ix_check *check=arg;
    const struct ix_view *v=check->v;
    for (;;) {
        size_t i=atomic_fetch_add_explicit(&check->next,1,memory_order_relaxed);
        if (i>=v->h->dirs) return NULL;
        const struct ix_file *d=v->dirs+i;
        size_t n=ix_name_len(v,d->name);
        const char *dir=v->names+d->name;
        ix_require(i ? n && *dir!='/' && *dir!='.' && !strstr(dir,"/.") &&
                   !strstr(dir,"//") && dir[n-1]!='/' : !n);
        int fd=i ? openat(check->root,dir,O_RDONLY|O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC)
                 : check->root;
        struct stat st;
        ix_require(fd>=0 && !fstat(fd,&st) && S_ISDIR(st.st_mode) && ix_same(d,&st));
        size_t stop=i+1<v->h->dirs ? d[1].first : v->h->count;
        ix_require(d->first<=stop && stop<=v->h->count);
        for (size_t j=d->first;j<stop;++j) {
            const struct ix_file *f=v->files+j;
            size_t bytes=ix_name_len(v,f->name);
            const char *name=v->names+f->name;
            ix_require(bytes>n && (!n || (!memcmp(name,dir,n) && name[n]=='/')));
            const char *leaf=name+n+(n!=0);
            ix_require(*leaf && *leaf!='.' && !strchr(leaf,'/'));
            ix_require(!fstatat(fd,leaf,&st,AT_SYMLINK_NOFOLLOW|AT_NO_AUTOMOUNT) &&
                       S_ISREG(st.st_mode) && ix_same(f,&st));
        }
        if (i) ix_require(!close(fd));
    }
}

/* The optional watch setup execs a command with an inherited notification
   queue per index. No resident process and no reader: the first event,
   including queue overflow, latches the whole session stale. This assumes
   trusted descendants, local Linux files and no writable shared mappings. */
static void ix_env(const struct stat *st,char name[96]) {
    snprintf(name,96,"CGREP_WATCH_%jx_%jx",(uintmax_t)st->st_dev,(uintmax_t)st->st_ino);
}

static void ix_quiet(int fd) {
    struct pollfd p={.fd=fd,.events=POLLIN};
    ix_require(fd>=0 && poll(&p,1,0)==0);
}

static int ix_guard(const char *path) {
    struct stat st;
    char name[96],tail;
    int fd=-1;
    ix_require(!lstat(path,&st));
    ix_env(&st,name);
    const char *s=getenv(name);
    ix_require(s && sscanf(s,"%d%c",&fd,&tail)==1 && fd>=0);
    char link[80],kind[64];
    snprintf(link,sizeof link,"/proc/self/fd/%d",fd);
    ssize_t n=readlink(link,kind,sizeof kind);
    static const char type[]="anon_inode:inotify";
    ix_require(n==(ssize_t)sizeof type-1 && !memcmp(kind,type,sizeof type-1));
    ix_quiet(fd);
    return fd;
}

static void ix_watch(const char *path,const char *root,char **cmd) {
    size_t size;
    struct ix_view v=ix_open(path,&size);
    ix_require(v.h->tree && !v.dirs[0].first && root[0]);
    int events=inotify_init1(IN_NONBLOCK);
    int fd=open(root,O_RDONLY|O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC);
    if (events<0 || fd<0) fail("watch");
    uint32_t mask=IN_ATTRIB|IN_MODIFY|IN_CLOSE_WRITE|IN_CREATE|IN_DELETE|
                  IN_MOVED_FROM|IN_MOVED_TO|IN_MOVE_SELF|IN_DELETE_SELF|IN_DONT_FOLLOW;
    if (inotify_add_watch(events,path,mask)<0) fail(path);
    for (size_t i=0;i<(size_t)v.h->dirs+v.h->count;++i) {
        const struct ix_file *f=i<v.h->dirs ? v.dirs+i : v.files+(i-v.h->dirs);
        size_t n=ix_name_len(&v,f->name);
        const char *rel=v.names+f->name;
        char buf[PATH_MAX];
        int len=snprintf(buf,sizeof buf,"%s%s%s",root,n ? "/" : "",rel);
        ix_require(len>0 && (size_t)len<sizeof buf);
        if (inotify_add_watch(events,buf,mask|(i<v.h->dirs ? IN_ONLYDIR : 0))<0) fail(buf);
    }
    struct ix_check check={&v,fd,0};
    ix_validate(&check);
    struct stat st;
    char var[96],value[32];
    if (lstat(path,&st) || close(fd) || munmap((void *)v.h,size)) fail(path);
    ix_env(&st,var);
    snprintf(value,sizeof value,"%d",events);
    if (setenv(var,value,1)) fail("watch");
    ix_quiet(events);
    execvp(cmd[0],cmd);
    fail(cmd[0]);
}

static void ix_path(const struct ix_view *v,struct tree_file *f,size_t i) {
    uint32_t off=v->files[i].name;
    size_t n=ix_name_len(v,off),len=strlen(v->root),prefix=len+(v->root[len-1]!='/');
    ix_require(n && prefix+n<PATH_MAX);
    f->path=malloc(prefix+n+1);
    if (!f->path) fail("index path");
    memcpy(f->path,v->root,len);
    if (prefix>len) f->path[len]='/';
    memcpy(f->path+prefix,v->names+off,n+1);
}

static int ix_search(const struct ix_view *v,struct search *s,struct tree_worker *w);
static void ix_emit(const struct ix_view *v,struct tree_worker *w,size_t *file,uint32_t r);

static const unsigned char *ix_line(const struct ix_view *v,uint32_t r,size_t *bytes) {
    uint32_t pos=v->loc[r];
    size_t size=(size_t)v->h->bytes+v->h->rows;
    ix_require(pos<size);
    *bytes=v->data[pos];
    if (*bytes==255) *bytes=v->row[r+1]-v->row[r];
    ix_require(*bytes && *bytes<=size-pos-1);
    return v->data+pos+1;
}

/* Run the posting intersection concurrently with validation. The main
   thread stages all output privately until every worker has succeeded.
   Single-threaded requests do both steps on the calling thread. */
static void ix_tree(const struct ix_view *v,struct tree_worker *w,struct search *s,int single,int guard) {
    struct tree_plan *p=w->plan;
    size_t len=strlen(v->root);
    ix_require(len && len<PATH_MAX && v->h->dirs && !v->dirs[0].first);
    p->count=v->h->count;
    p->files=calloc(p->count+1,sizeof *p->files);
    if (!p->files) fail("index files");
    int fd=open(v->root,O_RDONLY|O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC);
    ix_require(fd>=0);
    struct ix_check check={v,fd,0};
    pthread_t workers[TREE_THREADS-1];
    int n=0;
    cpu_set_t cpus;
    if (guard>=0) {
        struct stat st;
        ix_require(!fstat(fd,&st) && ix_same(v->dirs,&st));
    } else if (!single && !sched_getaffinity(0,sizeof cpus,&cpus)) {
        int jobs=CPU_COUNT(&cpus);
        while (n+1<TREE_THREADS && n+1<jobs && (unsigned)n<v->h->dirs &&
               (size_t)(n+1)*128<p->count) {
            if (pthread_create(workers+n,NULL,ix_validate,&check)) break;
            ++n;
        }
    }
    if (!ix_search(v,s,w)) {
        size_t file=0;
        for (uint32_t r=0;r<v->h->rows;++r) {
            size_t len;
            const unsigned char *line=ix_line(v,r,&len);
            if (memmem(line,len,p->pattern,p->width)) {
                ++s->found;
                ix_emit(v,w,&file,r);
            }
        }
    }
    if (guard>=0) ix_quiet(guard);
    else ix_validate(&check);
    while (n) ix_require(!pthread_join(workers[--n],NULL));
    ix_require(!close(fd));
}

struct ix_list {
    const uint32_t *p,*end;
    uint32_t shift;
    uint64_t key;
};
struct ix_cursor {
    struct ix_list list[IX_LIMIT];
    unsigned count;
};

/* Cover the whole literal, including the last 1 or 2 bytes via overlap.
   Lead with the shortest list. Every other cursor only moves forward. */
static int ix_plan(const struct ix_view *v,const struct piece *pat,struct ix_cursor *c) {
    if (pat->form!=LITERAL || pat->width<3 || pat->width>3*IX_LIMIT) return 0;
    unsigned last=(unsigned)pat->width-3;
    for (unsigned shift=0;;) {
        unsigned k=ix_key((const unsigned char *)pat->text+shift);
        if (k==IX_KEYS) return 0;
        uint32_t a=v->off[k],b=v->off[k+1];
        ix_require(a<=b && b<=v->h->postings);
        unsigned j=c->count++;
        struct ix_list next={v->post+a,v->post+b,shift,UINT64_MAX};
        while (j && c->list[j-1].end-c->list[j-1].p>b-a) {
            c->list[j]=c->list[j-1];
            --j;
        }
        c->list[j]=next;
        if (shift==last) return 1;
        shift=last-shift<3 ? last : shift+3;
    }
}

static inline uint64_t ix_pop(struct ix_list *l) {
    if (l->p==l->end) return UINT64_MAX;
    uint32_t key=*l->p++;
    if (__builtin_expect(key!=UINT32_MAX,1))
        return ((uint64_t)(key>>10)<<32)|(key&1023);
    ix_require(l->end-l->p>=2 && l->p[0]<=INT32_MAX && l->p[1]<=INT32_MAX);
    uint64_t value=((uint64_t)l->p[0]<<32)|l->p[1];
    l->p+=2;
    return value;
}

/* Union exact lists when only the first digit is constrained. Each
   cursor is shifted back from the digit-ending triple to the full start. */
struct ix_decimal {
    struct ix_list list[10];
    unsigned count;
};

static int ix_decimal_plan(const struct ix_view *v,const struct piece *p,struct ix_decimal *out,int exact) {
    if (p->form==LITERAL || (exact && p->form!=MS && p->form!=CLASSES) ||
        p->literal<2 || p->literal>6 ||
        __builtin_popcount(p->digits[0])>4) return 0;
    unsigned before=(unsigned)p->literal-2;
    if (exact) for (size_t i=1;i<p->width-p->literal;++i) if (p->digits[i]!=1023) return 0;
    for (unsigned d=0;d<10;++d) if (p->digits[0]&(1u<<d)) {
        unsigned char key[]={p->text[before],p->text[before+1],(unsigned char)('0'+d)};
        unsigned k=ix_key(key);
        if (k==IX_KEYS) return 0;
        uint32_t a=v->off[k],b=v->off[k+1];
        ix_require(a<=b && b<=v->h->postings);
        if (a==b) continue;
        if (exact) {
            const struct ix_context *c=v->ctx+ix_slot(k,d);
            if (!c->seen || c->common<before || c->digits<p->width-p->literal-1) return 0;
            for (unsigned j=0;j<before;++j)
                if (c->before[j]!=(unsigned char)p->text[before-1-j]) return 0;
        }
        out->list[out->count++]=(struct ix_list){v->post+a,v->post+b,before,0};
    }
    return 1;
}

/* Merge digit-leading probes by row and byte instead of scanning the
   input. The left side is only a necessary condition. Validate it at
   the original position after the suffix has passed its exact test. */
static uint64_t ix_probe_next(struct ix_decimal *d) {
    uint64_t best=UINT64_MAX;
    unsigned take=0;
    for (unsigned i=0;i<d->count;++i) {
        struct ix_list *l=d->list+i;
        if (!l->key) {
            do l->key=ix_pop(l); while ((uint32_t)l->key<l->shift);
        }
        if (l->key<best) {
            best=l->key;
            take=i;
        }
    }
    if (best==UINT64_MAX) return best;
    d->list[take].key=0;
    return best-d->list[take].shift;
}

static int ix_decimal_hit(struct ix_decimal *d,uint64_t after) {
    for (unsigned i=0;i<d->count;++i) {
        struct ix_list *l=d->list+i;
        while (l->key<after+l->shift) l->key=ix_pop(l);
        if (l->key>>32==after>>32) return 1;
    }
    return 0;
}

static inline uint64_t ix_next(struct ix_cursor *c) {
    struct ix_list *first=c->list;
    while (first->p!=first->end) {
        uint64_t at=ix_pop(first);
        if ((uint32_t)at<first->shift) continue;
        at-=first->shift;
        unsigned j=1;
        for (;j<c->count;++j) {
            struct ix_list *l=c->list+j;
            uint64_t target=at+l->shift;
            if (l->key==UINT64_MAX) l->key=ix_pop(l);
            while (l->key<target) l->key=ix_pop(l);
            if (l->key==UINT64_MAX) return UINT64_MAX;
            if (l->key!=target) break;
        }
        if (j==c->count) return at;
    }
    return UINT64_MAX;
}

/* vmsplice may keep references to submitted pages after return. Only
   transfer private final mappings, then unmap them without writing again.
   Use write for other sinks or when the kernel rejects the optimization. */
static void ix_flush(struct tree_worker *w) {
    char *p=w->output;
    size_t left=w->length;
    int splice_ok=left>=65536;
    /* When handing off many pages, allow a pipe reader to drain larger
       batches. Do not reduce an existing capacity or require resizing. */
    if (left>=262144) {
        int capacity=fcntl(STDOUT_FILENO,F_GETPIPE_SZ);
        int desired=left<1048576 ? (int)left : 1048576;
        if (capacity>0 && capacity<desired)
            (void)fcntl(STDOUT_FILENO,F_SETPIPE_SZ,desired);
    }
    while (left) {
        struct iovec io={p,left};
        ssize_t sent=splice_ok ? vmsplice(STDOUT_FILENO,&io,1,0) : write(STDOUT_FILENO,p,left);
        if (sent<0 && errno==EINTR) continue;
        if (sent<=0) {
            if (!splice_ok) fail("stdout");
            splice_ok=0;
            continue;
        }
        left-=(size_t)sent;
        p+=sent;
    }
    if (w->room && munmap(w->output,w->room)) fail("munmap");
}

static void ix_emit(const struct ix_view *v,struct tree_worker *w,size_t *file,uint32_t r) {
    size_t n=w->plan->count;
    while (*file+1<n && v->files[*file+1].first<=r) ++*file;
    ix_require(*file<n && v->files[*file].first<=r);
    struct tree_file *f=w->plan->files+*file;
    if (!f->path) ix_path(v,f,*file);
    ++f->hits;
    if (w->plan->numbers) {
        size_t bytes;
        const unsigned char *line=ix_line(v,r,&bytes);
        if (line[bytes-1]=='\n') --bytes;
        ix_require(!tree_emit(w,f->path,r-v->files[*file].first+1,line,bytes));
    }
}

/* One-list counts only need row transitions. Skip eight consecutive
   positions with one vector comparison when none uses the long form. */
static size_t ix_distinct(struct ix_list l,uint32_t rows) {
    size_t total=0;
    uint32_t prev=UINT32_MAX;
    while (l.p<l.end) {
        if (l.end-l.p>=8) {
            __m256i keys=_mm256_loadu_si256((const __m256i_u *)l.p);
            __m256i escaped=_mm256_cmpeq_epi32(keys,_mm256_set1_epi32(-1));
            if (_mm256_testz_si256(escaped,escaped)) {
                __m256i r=_mm256_srli_epi32(keys,10);
                __m256i prior=_mm256_permutevar8x32_epi32(r,_mm256_setr_epi32(0,0,1,2,3,4,5,6));
                prior=_mm256_insert_epi32(prior,(int)prev,0);
                __m256i same=_mm256_cmpeq_epi32(r,prior);
                total+=8-__builtin_popcount((unsigned)_mm256_movemask_ps(_mm256_castsi256_ps(same)));
                prev=(uint32_t)_mm256_extract_epi32(r,7);
                ix_require(prev<rows);
                l.p+=8;
                continue;
            }
        }
        uint32_t r=(uint32_t)(ix_pop(&l)>>32);
        ix_require(r<rows);
        total+=r!=prev;
        prev=r;
    }
    return total;
}

static int ix_search(const struct ix_view *v,struct search *s,struct tree_worker *w) {
    struct ix_cursor a={0},b={0};
    int pair=s->left.width!=0;
    const struct piece *first=pair ? &s->left : &s->right;
    struct ix_decimal left={0};
    int probe=!ix_plan(v,first,&a);
    /* Counts with two numeric predicates can use the fused scan without
       gathering source rows. Reserve the two-list probes for line output. */
    if (probe && (!pair || s->count_only || !ix_decimal_plan(v,first,&left,0))) return 0;
    if (s->count_only && !pair && !v->h->tree && a.count==1) {
        s->found=ix_distinct(a.list[0],v->h->rows);
        return 1;
    }
    int merge=pair && ix_plan(v,&s->right,&b);
    struct ix_decimal dec={0};
    int numeric=pair && !merge && ix_decimal_plan(v,&s->right,&dec,1);
    if (probe) {
        if (!numeric) return 0;
        /* A broad left probe loses to the contiguous byte scan. Estimate
           its work directly from the stored list sizes before consuming
           anything. Long positions cost three words instead of one. */
        size_t words=0;
        for (unsigned i=0;i<left.count;++i)
            words+=(size_t)(left.list[i].end-left.list[i].p);
        if (words>v->h->rows/2) return 0;
    }
    /* For a common prefix with a nonliteral suffix, prefer the fused
       scanner to visiting a substantial fraction of the original pages. */
    if (pair && !merge && !numeric && a.list->end-a.list->p>v->h->bytes/256) return 0;
    struct tree_worker out={0};
    if (probe) {
        out.room=(size_t)v->h->bytes+1;
        out.output=mmap(NULL,out.room,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
        if (out.output==MAP_FAILED) return 0;
    }
    /* If the smallest list has several positions per locator page on
       average, fault in this compact directory in a single kernel call.
       Text pages themselves stay demand-paged. */
#ifdef MADV_POPULATE_READ
    if (v->h->tree && w->plan->numbers && a.list->end-a.list->p>4096 &&
        a.list->end-a.list->p>v->h->rows/256) {
        long page=sysconf(_SC_PAGESIZE);
        if (page>0) {
            size_t back=(uintptr_t)v->loc%(size_t)page;
            (void)madvise((unsigned char *)v->loc-back,
                          back+(size_t)v->h->rows*sizeof *v->loc,MADV_POPULATE_READ);
        }
    }
#endif
    uint32_t skip=0;
    uint64_t right=0;
    size_t file=0;
    for (;;) {
        uint64_t pos=probe ? ix_probe_next(&left) : ix_next(&a);
        if (pos==UINT64_MAX) break;
        uint32_t r=(uint32_t)(pos>>32),col=(uint32_t)pos;
        if (r<skip) continue;
        ix_require(r<v->h->rows);
        if (!probe) skip=r+1;
        /* Each triple belongs to one row and together they cover the
           literal. Pure counts need no accesses to the row directory. */
        if (merge) {
            while (right<pos+first->width) right=ix_next(&b);
            if (right>>32!=r) continue;
        }
        if (numeric && !ix_decimal_hit(&dec,pos+first->width)) continue;
        if (!probe && s->count_only && !v->h->tree && (!pair || merge || numeric)) {
            ++s->found;
            continue;
        }
        if (v->h->tree) {
            ix_emit(v,w,&file,r);
            ++s->found;
            continue;
        }
        uint32_t start=v->row[r],end=v->row[r+1];
        ix_require(start<end && end<=v->h->bytes && col<end-start);
        if (probe) {
            if (first->width>end-start-col || !matches(first,v->data+start+col)) continue;
            skip=r+1;
        } else ix_require(first->width<=end-start-col);
        if (pair && !merge && !numeric &&
            !contains(&s->right,v->data+start+col+first->width,v->data+end)) continue;
        ++s->found;
        if (out.output) {
            size_t n=end-start;
            ix_require(n<out.room-out.length);
            memcpy(out.output+out.length,v->data+start,n);
            out.length+=n;
            if (v->data[end-1]!='\n') out.output[out.length++]='\n';
        } else if (!s->count_only) {
            if (fwrite_unlocked(v->data+start,1,end-start,stdout)!=end-start ||
                (v->data[end-1]!='\n' && putchar_unlocked('\n')==EOF)) fail("stdout");
        }
    }
    if (out.output) ix_flush(&out);
    return 1;
}

static int ix_main(int argc,char **argv) {
    if (!strcmp(argv[1],"--watch-index")) {
        ix_require(argc>=6 && !strcmp(argv[4],"--"));
        ix_watch(argv[2],argv[3],argv+5);
        return 2;
    }
    if (!strcmp(argv[1],"--build-index")) {
        ix_require(argc==4);
        return ix_build(argv[2],argv[3]);
    }
    ix_require(argc>=5);
    struct ix_input in={0};
    struct search s={0};
    int fixed=0,single=0,i=3,watched=0;
    for (;i<argc && argv[i][0]=='-';++i) {
        const char *a=argv[i];
        if (!strcmp(a,"--strict-fast") || !strcmp(a,"--no-config")) continue;
        if (!strcmp(a,"--watched")) watched=1;
        else if (!strcmp(a,"-n") || !strcmp(a,"--line-number")) in.plan.numbers=1;
        else if (!strcmp(a,"-c") || !strcmp(a,"--count")) s.count_only=1;
        else if (!strcmp(a,"-F") || !strcmp(a,"--fixed-strings")) fixed=1;
        else if (!strcmp(a,"-j1")) single=1;
        else if (!strcmp(a,"-j") && i+1<argc && !strcmp(argv[i+1],"1")) { single=1; ++i; }
        else if (!strcmp(a,"--")) { ++i; break; }
        else ix_require(0);
    }
    ix_require(argc-i==2);
    const char *pat=argv[i],*root=argv[i+1],*end=pat+strlen(pat);
    const char *gap=fixed ? NULL : strstr(pat,".*");
    ix_require((!gap || parse(&s.left,pat,gap,0)) &&
               parse(&s.right,gap ? gap+2 : pat,end,fixed));
    size_t size;
    struct ix_view v=ix_open(argv[2],&size);
    in.tree=(int)v.h->tree;
    v.root=root;
    static char buffer[128*1024];
    setvbuf(stdout,buffer,_IOFBF,sizeof buffer);
    if (in.tree) {
        ix_require(!gap && s.right.form==LITERAL && in.plan.numbers!=s.count_only);
        in.plan.mapped=1;
        in.plan.pattern=pat;
        in.plan.width=s.right.width;
        struct tree_worker w={.plan=&in.plan};
        ix_tree(&v,&w,&s,single,watched ? ix_guard(argv[2]) : -1);
        if (s.count_only) for (size_t j=0;j<in.plan.count;++j) {
            struct tree_file *f=in.plan.files+j;
            if (f->hits) ix_require(!tree_emit(&w,f->path,f->hits,NULL,0));
        }
        ix_flush(&w);
    } else {
        ix_require(!in.plan.numbers && !watched);
        int fd=open(root,O_RDONLY|O_NOFOLLOW|O_NONBLOCK|O_CLOEXEC);
        struct stat st;
        if (fd<0 || fstat(fd,&st)) fail(root);
        ix_require(S_ISREG(st.st_mode) && ix_same(v.files,&st) && v.files->size==v.h->bytes);
        if (v.h->bytes) {
            void *base=mmap(NULL,v.h->bytes,PROT_READ,MAP_PRIVATE,fd,0);
            if (base==MAP_FAILED) fail(root);
            v.data=base;
            if (!ix_search(&v,&s,NULL)) {
                (void)madvise(base,v.h->bytes,MADV_WILLNEED);
                scan(&s,base,v.h->bytes);
            }
            if (munmap(base,v.h->bytes)) fail(root);
        }
        if (close(fd)) fail(root);
        if (s.count_only && s.found && printf("%zu\n",s.found)<0) fail("stdout");
    }
    ix_free(&in);
    if (munmap((void *)v.h,size) || fflush(stdout) || ferror(stdout)) fail("index");
    return s.found ? 0 : 1;
}
#endif
