/* Experimental only. Included into a private copy of tree.h by profile.py.
   Each process performs exactly one numbered search. */
#include <time.h>

enum stage { ENUMERATE, FILE_IO, SCAN_LINES, FORMAT, WAIT, OTHER, STAGES };
typedef unsigned long long ns;
static int instrument, pooled, keep_workers, prioritize;
static ns wall[TREE_THREADS+1][STAGES], finished[TREE_THREADS+1];
static atomic_int serial;
static _Thread_local int slot;
static _Thread_local enum stage current = OTHER;
static _Thread_local ns since;

static ns clock_ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC,&t)) abort();
    return t.tv_sec*1000000000ULL+t.tv_nsec;
}

static enum stage enter_stage(enum stage s) {
    enum stage old=current;
    if (instrument) {
        ns now=clock_ns();
        if (since) wall[slot][old]+=now-since;
        current=s;
        since=now;
    }
    return old;
}

static void leave_stage(enum stage *old) { enter_stage(*old); }
#define PHASE(s) enum stage saved __attribute__((cleanup(leave_stage))) = enter_stage(s)

static struct {
    pthread_mutex_t lock;
    pthread_cond_t ready;
    char *paths[TREE_DIRS];
    size_t next, busy, queued, early, late;
} jobs = {.lock=PTHREAD_MUTEX_INITIALIZER, .ready=PTHREAD_COND_INITIALIZER};

#ifdef TEST_RETIRE
/* The test has one initial directory. Hold its producer until a peer
   reaches the empty queue. Neither hook is in the timed executable. */
static pthread_cond_t observed=PTHREAD_COND_INITIALIZER;
static int idle_peer;
#endif

static int publish_dir(const char *path) {
    char *copy=strdup(path);
    if (!copy) return 0;
    pthread_mutex_lock(&jobs.lock);
    int room=jobs.queued<TREE_DIRS;
    if (room) {
        jobs.paths[jobs.queued++]=copy;
        if (jobs.early) ++jobs.late;
        pthread_cond_signal(&jobs.ready);
    }
    pthread_mutex_unlock(&jobs.lock);
    if (!room) free(copy);
    return room;
}

static int tree_collect(struct tree_plan *,struct tree_worker *,const char *,size_t,int);

static void run_pool(struct tree_worker *w) {
    struct tree_plan *p=w->plan;
    for (;;) {
        struct tree_file *f=NULL;
        char *path=NULL;
        pthread_mutex_lock(&jobs.lock);
#ifdef TEST_RETIRE
        if (jobs.busy && jobs.next==p->count && !jobs.queued) {
            idle_peer=1;
            pthread_cond_signal(&observed);
        }
#endif
        while (jobs.next==p->count && !jobs.queued && jobs.busy && keep_workers) {
            PHASE(WAIT);
            pthread_cond_wait(&jobs.ready,&jobs.lock);
        }
        if (jobs.next<p->count) f=&p->files[jobs.next++];
        else if (jobs.queued) path=jobs.paths[--jobs.queued];
        else {
            if (jobs.busy) ++jobs.early;
            pthread_mutex_unlock(&jobs.lock);
            return;
        }
        ++jobs.busy;
#ifdef TEST_RETIRE
        while (!idle_peer) pthread_cond_wait(&observed,&jobs.lock);
#endif
        pthread_mutex_unlock(&jobs.lock);
        if (f && !f->directory) w->failed |= tree_read(w,f)!=0;
        else {
            PHASE(ENUMERATE);
            const char *dir=path ? path : f->path;
            int fd=open(dir,O_RDONLY|O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC);
            if (fd<0 || tree_collect(p,w,dir,strlen(dir),fd)) w->failed=1;
            free(path);
        }
        pthread_mutex_lock(&jobs.lock);
        if (!--jobs.busy) pthread_cond_broadcast(&jobs.ready);
        pthread_mutex_unlock(&jobs.lock);
    }
}

static void configure(struct tree_plan *p,int single,int sort) {
    instrument=getenv("PROFILE")!=NULL;
    pooled=!single && !sort && p->numbers && getenv("POOL");
    keep_workers=getenv("WAIT")!=NULL;
    prioritize=getenv("LINKS")!=NULL;
    if (pooled) p->split=1;
}

/* The only difference between LINKS=1 and the unprioritized pool. */
static void order_roots(struct tree_plan *p) {
    PHASE(ENUMERATE);
    if (!pooled || !prioritize || p->count>TREE_DIRS) return;
    nlink_t weight[TREE_DIRS];
    for (size_t i=0;i<p->count;++i) {
        struct tree_file item=p->files[i];
        struct stat st;
        nlink_t links=item.directory && !stat(item.path,&st) ? st.st_nlink : 0;
        size_t j=i;
        while (j && weight[j-1]<links) {
            weight[j]=weight[j-1];
            p->files[j]=p->files[j-1];
            --j;
        }
        weight[j]=links;
        p->files[j]=item;
    }
}

static void report_pool(int count) {
    ns end=clock_ns(), sums[STAGES]={0}, retired=0;
    for (int i=0;i<=count;++i) {
        for (int s=0;s<STAGES;++s) sums[s]+=wall[i][s];
        if (i) retired+=end-finished[i];
    }
    fprintf(stderr,"%d,%zu,%zu,%llu,%llu,%llu,%llu,%llu,%llu\n",count,
            jobs.early,jobs.late,sums[ENUMERATE],sums[FILE_IO],sums[SCAN_LINES],
            sums[FORMAT],sums[WAIT],retired);
}
