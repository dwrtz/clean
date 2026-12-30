/* Diagnostic only. Collect the public compiler tree before starting any
   clocks. Never pass the in-memory lists to cgrep or a timed harness. */
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

enum { DIRS=190, FILES=2388, REPEAT=3, MAX_PEERS=5 };
enum mode { IDLE, SPIN, READ_AT, STAT, DUP, OPEN, REMOTE };
static const char *names[]={"idle","cpu","read","stat","dup","open","remote"};
static const int dflags=O_RDONLY|O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC;
static const int flags=O_RDONLY|O_NOFOLLOW|O_NONBLOCK|O_CLOEXEC;
typedef unsigned long long ns;
struct path { int fd; char *leaf; };
static struct path dirs[DIRS],files[FILES];
static size_t nd,nf;
static enum mode mode;
static atomic_int started,stop;
static int sample_fd;

static void require(int ok,const char *where) {
    if (!ok) {
        fprintf(stderr,"probe failed at %s (errno %d)\n",where,errno);
        exit(1);
    }
}

static ns now(clockid_t id) {
    struct timespec t;
    require(!clock_gettime(id,&t),"clock");
    return (ns)t.tv_sec*1000000000+t.tv_nsec;
}

static void collect(int fd) {
    DIR *d=fdopendir(dup(fd));
    require(d!=NULL,"fdopendir");
    for (;;) {
        errno=0;
        struct dirent *e=readdir(d);
        if (!e) { require(!errno,"readdir"); break; }
        if (e->d_name[0]=='.') continue;
        int directory=e->d_type==DT_DIR;
        require(directory || e->d_type==DT_REG,"compiler tree types");
        require(directory ? nd<DIRS : nf<FILES,"tree bounds");
        struct path *p=directory ? &dirs[nd++] : &files[nf++];
        *p=(struct path){fd,strdup(e->d_name)};
        require(p->leaf!=NULL,"name");
        if (directory) {
            int sub=openat(fd,p->leaf,dflags);
            require(sub>=0,"collect directory");
            collect(sub);
        }
    }
    require(!closedir(d),"closedir");
}

struct result { ns opens,total,cpu; };
static struct result probe(void) {
    ns cpu=now(CLOCK_THREAD_CPUTIME_ID),start=now(CLOCK_MONOTONIC_RAW),opens=0;
    for (int n=0;n<REPEAT;n++) {
        for (size_t i=0;i<nd;i++) {
            ns a=now(CLOCK_MONOTONIC_RAW);
            int fd=openat(dirs[i].fd,dirs[i].leaf,dflags);
            opens+=now(CLOCK_MONOTONIC_RAW)-a;
            require(fd>=0 && !close(fd),"probe openat");
        }
    }
    ns total=now(CLOCK_MONOTONIC_RAW)-start;
    return (struct result){opens,total,now(CLOCK_THREAD_CPUTIME_ID)-cpu};
}

struct peer { size_t i,count; };
static void *load(void *arg) {
    struct peer *p=arg;
    unsigned char buffer[4096];
    volatile unsigned value=1;
    struct stat st;
    size_t count=0;
    do {
        struct path f=files[(p->i+count)%nf];
        int fd=-1;
        switch (mode) {
        case SPIN:
            for (int j=0;j<128;j++) value=value*3+7;
            break;
        case READ_AT:
            require(pread(sample_fd,buffer,sizeof buffer,0)>0,"pread");
            break;
        case STAT:
            require(!fstatat(f.fd,f.leaf,&st,AT_SYMLINK_NOFOLLOW),"fstatat");
            break;
        case DUP:
            fd=fcntl(f.fd,F_DUPFD_CLOEXEC,0);
            require(fd>=0 && !close(fd),"duplicate");
            break;
        case OPEN: case REMOTE:
            fd=openat(f.fd,f.leaf,flags);
            require(fd>=0 && !close(fd),"file openat");
            break;
        default: abort();
        }
        if (!count++) atomic_fetch_add(&started,1);
    } while (!atomic_load(&stop));
    p->count=count;
    return NULL;
}

int main(int argc,char **argv) {
    require(argc==4,"usage: probe <tree> <mode> <peers>");
    for (mode=IDLE;mode<=REMOTE && strcmp(argv[2],names[mode]);mode++) {}
    int n=atoi(argv[3]);
    require(mode<=REMOTE && n>=0 && n<=MAX_PEERS && (mode==IDLE)==(n==0),"mode");
    int root=open(argv[1],dflags);
    require(root>=0,"root");
    collect(root);
    require(nd==DIRS && nf==FILES,"corpus");
    sample_fd=openat(root,"README.md",flags);
    require(sample_fd>=0,"sample");
    /* Fork before creating threads. In the remote control the same probe
       uses the inherited paths with a separate descriptor table. */
    int go[2],reply[2];
    require(!pipe(go) && !pipe(reply),"pipe");
    pid_t child=fork();
    require(child>=0,"fork");
    if (!child) {
        close(go[1]);
        close(reply[0]);
        char byte;
        if (read(go[0],&byte,1)!=1) _exit(1);
        if (mode==REMOTE) {
            struct result r=probe();
            if (write(reply[1],&r,sizeof r)!=sizeof r) _exit(1);
        }
        _exit(0);
    }
    close(go[0]);
    close(reply[1]);
    struct peer peers[MAX_PEERS]={0};
    pthread_t threads[MAX_PEERS];
    for (int k=0;k<n;k++) {
        peers[k].i=k*nf/MAX_PEERS;
        require(!pthread_create(&threads[k],NULL,load,&peers[k]),"thread");
    }
    while (atomic_load(&started)<n) sched_yield();
    struct result r;
    if (mode==REMOTE) {
        require(write(go[1],"x",1)==1,"start");
        require(read(reply[0],&r,sizeof r)==sizeof r,"remote probe");
    } else {
        r=probe();
        require(write(go[1],"x",1)==1,"finish");
    }
    atomic_store(&stop,1);
    size_t ops=0;
    for (int i=0;i<n;i++) {
        require(!pthread_join(threads[i],NULL),"join");
        ops+=peers[i].count;
    }
    int status;
    require(waitpid(child,&status,0)==child && status==0,"probe exit");
    printf("%zu,%llu,%llu,%llu,%zu\n",nd*REPEAT,r.opens,r.total,r.cpu,ops);
    return 0;
}
