/* Test-only probes. Descriptor numbers can be reused as soon as close
   returns. Hold the probe lock across close and registration. */
static pthread_mutex_t probe_lock=PTHREAD_MUTEX_INITIALIZER;
enum { FREE, OWNED, PUBLISHED, READING };
static struct { int state,fail; char path[PATH_MAX]; } handles[4096];
static int attempted,opened,shared,claimed,local,peak,closed,injected;

static int probe_open(const char *path,int dir,const char *name,int flags) {
    pthread_mutex_lock(&probe_lock);
    ++attempted;
    if (attempted==68 && !strcmp(getenv("FAULT"),"open")) {
        ++injected;
        pthread_mutex_unlock(&probe_lock);
        errno=EMFILE;
        return -1;
    }
    int fd=openat(dir,name,flags);
    if (fd<0 || fd>=4096 || handles[fd].state || strlen(path)>=PATH_MAX) abort();
    handles[fd].state=OWNED;
    strcpy(handles[fd].path,path);
    ++opened;
    if (opened-closed>peak) peak=opened-closed;
    pthread_mutex_unlock(&probe_lock);
    return fd;
}

static void probe_move(int fd,const char *path,int from,int to) {
    pthread_mutex_lock(&probe_lock);
    if (fd<0 || fd>=4096 || handles[fd].state!=from || strcmp(handles[fd].path,path)) abort();
    handles[fd].state=to;
    if (to==PUBLISHED) ++shared;
    else if (from==PUBLISHED) ++claimed;
    else ++local;
    if (from==PUBLISHED && claimed==3 && strcmp(getenv("FAULT"),"open") &&
        strcmp(getenv("FAULT"),"none")) handles[fd].fail=1;
    pthread_mutex_unlock(&probe_lock);
}

static ssize_t probe_read(int fd,void *data,size_t bytes) {
    pthread_mutex_lock(&probe_lock);
    if (handles[fd].state!=READING) abort();
    int fail=handles[fd].fail && !strcmp(getenv("FAULT"),"read");
    if (fail) ++injected;
    pthread_mutex_unlock(&probe_lock);
    if (fail) { errno=EIO; return -1; }
    return read(fd,data,bytes);
}

static int probe_close(int fd) {
    pthread_mutex_lock(&probe_lock);
    if (handles[fd].state!=READING || close(fd)) abort();
    int fail=handles[fd].fail && !strcmp(getenv("FAULT"),"close");
    if (fail) ++injected;
    handles[fd].state=handles[fd].fail=0;
    ++closed;
    pthread_mutex_unlock(&probe_lock);
    if (fail) { errno=EIO; return -1; }
    return 0;
}

static void probe_end(void) {
    if (opened!=closed || shared!=claimed || opened!=local+claimed || peak>81) abort();
    for (int i=0;i<4096;++i) if (handles[i].state) abort();
    fprintf(stderr,"handles %d %d %d %d %d %d %d %d\n",
            attempted,opened,shared,claimed,local,closed,peak,injected);
}
