/* GNU ld --wrap observes references from the driver objects only.
   A slot names one live resource, including the heap buffer transferred
   to the caller when a memory stream closes successfully. */
#define _XOPEN_SOURCE 700
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>

int __real_main(int,char **);
void *__real_malloc(size_t);
void __real_free(void *);
char *__real_realpath(const char *,char *);
FILE *__real_fopen(const char *,const char *);
FILE *__real_tmpfile(void);
FILE *__real_open_memstream(char **,size_t *);
int __real_fclose(FILE *);

enum kind { HEAP, STREAM };
enum { LIMIT=26 };
static struct slot {
    void *ptr;
    enum kind kind;
    char **buffer;
} live[LIMIT];
static pid_t owner;
static int events;

static _Noreturn void fail(const char *why) {
    fprintf(stderr,"resource trace: %s\n",why);
    _Exit(125);
}

static void emit(char c) {
    if (write(events,&c,1)!=1) fail("cannot record event");
}

static void acquire(void *p,enum kind kind,char **buffer) {
    if (!p || owner!=getpid()) return;
    int free_slot=LIMIT;
    for (int i=0;i<LIMIT;++i) {
        if (live[i].ptr==p) fail("duplicate acquisition");
        if (!live[i].ptr && free_slot==LIMIT) free_slot=i;
    }
    if (free_slot==LIMIT) fail("too many live resources");
    live[free_slot]=(struct slot){p,kind,buffer};
    emit('A'+free_slot);
}

static int find(void *p,enum kind kind) {
    for (int i=0;i<LIMIT;++i) if (p && live[i].ptr==p) {
        if (live[i].kind!=kind) fail("wrong release operation");
        return i;
    }
    fail("unknown or already released resource");
}

static void release(int i) {
    live[i]=(struct slot){0};
    emit('a'+i);
}

void *__wrap_malloc(size_t n) {
    void *p=__real_malloc(n);
    acquire(p,HEAP,NULL);
    return p;
}

char *__wrap_realpath(const char *name,char *out) {
    char *p=__real_realpath(name,out);
    if (!out) acquire(p,HEAP,NULL);
    return p;
}

void __wrap_free(void *p) {
    if (p && owner==getpid()) release(find(p,HEAP));
    __real_free(p);
}

FILE *__wrap_fopen(const char *name,const char *mode) {
    FILE *f=__real_fopen(name,mode);
    acquire(f,STREAM,NULL);
    return f;
}

FILE *__wrap_tmpfile(void) {
    FILE *f=__real_tmpfile();
    acquire(f,STREAM,NULL);
    return f;
}

FILE *__wrap_open_memstream(char **buffer,size_t *n) {
    FILE *f=__real_open_memstream(buffer,n);
    acquire(f,STREAM,buffer);
    return f;
}

int __wrap_fclose(FILE *f) {
    if (owner!=getpid()) return __real_fclose(f);
    int i=find(f,STREAM);
    char **out=live[i].buffer;
    int status=__real_fclose(f);
    release(i);
    if (out && !status) {
        if (!*out) fail("missing memory stream buffer");
        acquire(*out,HEAP,NULL);
    }
    return status;
}

/* Include raw descriptors outside the stream wrappers in a separate,
   process-local check. Count our own opendir consistently on both sides. */
static size_t descriptors(void) {
    DIR *dir=opendir("/proc/self/fd");
    if (!dir) fail("cannot inspect open descriptors");
    size_t count=0;
    for (;;) {
        errno=0;
        struct dirent *entry=readdir(dir);
        if (!entry) {
            if (errno) fail("cannot enumerate open descriptors");
            break;
        }
        if (entry->d_name[0]!='.') ++count;
    }
    if (closedir(dir)) fail("cannot close descriptor directory");
    return count;
}

int __wrap_main(int argc,char **argv) {
    const char *path=getenv("CLEAN_EVENTS");
    if (!path) return __real_main(argc,argv);
    /* Capture the destination before project.c changes directories.
       Neither forked children nor a re-executed driver own this trace. */
    events=open(path,O_WRONLY|O_CREAT|O_EXCL|O_CLOEXEC,0600);
    if (events<0 || unsetenv("CLEAN_EVENTS")) fail("cannot initialize trace");
    size_t before=descriptors();
    owner=getpid();
    int status=__real_main(argc,argv);
    if (!status)
        for (int i=0;i<LIMIT;++i)
            if (live[i].ptr) fail("unreleased resource");
    if (!status && descriptors()!=before) fail("open descriptor count changed");
    if (close(events)) fail("cannot close trace");
    owner=0;
    return status;
}
