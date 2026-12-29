/* Simulate Linux directory records and I/O failures that are hard
   to reproduce with an ordinary on-disk directory. */
#define _GNU_SOURCE
#include <dirent.h>
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

enum fault { VALID, SHORT_HEADER, ZERO_SIZE, PAST_END, UNALIGNED, NO_NUL, LATE_IO, FEW, MANY };
static enum fault fault;
static unsigned calls;

static ssize_t directory_read(int fd,void *buf,size_t size) {
    (void)fd;
    if (size<sizeof(struct dirent64) || ++calls>3) abort();
    if (calls==1) { errno=EINTR; return -1; }
    if (calls==3) {
        if (fault==LATE_IO) { errno=EIO; return -1; }
        return 0;
    }
    struct dirent64 *d=buf;
    memset(buf,'x',sizeof *d);
    d->d_type=DT_REG;
    d->d_reclen=sizeof *d;
    if (fault==NO_NUL) { d->d_reclen-=8; return d->d_reclen; }
    memcpy(d->d_name,"row",4);
    if (fault==FEW || fault==MANY) {
        size_t n=fault==FEW ? 1 : size/sizeof *d;
        d->d_type=DT_LNK; /* skip, without opening the simulated path */
        for (size_t i=1;i<n;++i) d[i]=*d;
        return n*sizeof *d;
    }
    if (fault==SHORT_HEADER) return 1;
    if (fault==ZERO_SIZE) d->d_reclen=0;
    if (fault==PAST_END) return sizeof *d-1;
    if (fault==UNALIGNED) --d->d_reclen;
    return sizeof *d;
}

#define getdents64 directory_read
#include "tree.h"

/* A front claim leaves five entries. The two back claims must neither
   overlap it nor borrow any bytes past the end of the critical section. */
static int claims(void) {
    char prefix[PATH_MAX]="a/",buf[]="0\0" "1\0" "2\0" "3\0" "4\0" "5\0" "6\0" "7\0" "8";
    struct tree_leaf names[9];
    for (int i=0;i<9;++i) names[i]=(struct tree_leaf){2*i,1};
    struct tree_offer o={prefix,buf,2,4,9,names};
    struct tree_pending q={.lock=PTHREAD_MUTEX_INITIALIZER,.offers={&o},.active=1};
    struct tree_claim a,b;
    pthread_mutex_lock(&q.lock);
    if (tree_steal(&q,&a)!=4 || o.hi!=5 || tree_steal(&q,&b)!=1 ||
        o.hi!=o.lo || tree_steal(&q,&b)) return 1;
    pthread_mutex_unlock(&q.lock);
    prefix[0]='b';
    memset(buf,'x',sizeof buf);
    for (int i=0;i<4;++i) {
        char want[]="a/5";
        want[2]+=i;
        if (strcmp(a.paths[i],want)) return 1;
    }
    if (strcmp(b.paths[0],"a/4")) return 1;

    /* An invalid dirfd fails on the first owner read. Withdraw only
       that offer, leaving the unrelated exhausted offer intact. */
    struct tree_plan p={.pending=&q};
    struct tree_worker w={.plan=&p,.scratch=prefix};
    for (int i=0;i<9;++i) buf[2*i+1]=0;
    if (tree_drain(&w,-1,buf,2,names,9)!=-1 || q.active!=1 ||
        q.offers[0]!=&o || q.offers[1]) return 1;
    return pthread_mutex_destroy(&q.lock)!=0;
}

/* A deep directory may never have had its size probed at startup. */
static int refill_hint(void) {
    struct tree_pending q={.lock=PTHREAD_MUTEX_INITIALIZER};
    struct tree_plan p={.pending=&q,.split=1};
    char scratch[PATH_MAX];
    struct tree_worker w={.plan=&p,.scratch=scratch};
    for (fault=FEW;fault<=MANY;++fault) {
        calls=0;
        int fd=open(".",O_RDONLY|O_DIRECTORY|O_CLOEXEC);
        if (fd<0 || tree_collect(&p,&w,".",1,fd) || calls!=3 ||
            q.share!=(fault==MANY)) return 1;
    }
    return pthread_mutex_destroy(&q.lock)!=0;
}

int main(void) {
    if (refill_hint()) { fputs("invalid directory sharing hint\n",stderr); return 1; }
    if (claims()) { fputs("invalid file claim or withdrawal\n",stderr); return 1; }
    (void)tree_search;
    for (fault=VALID;fault<=LATE_IO;++fault) {
        calls=0;
        struct tree_plan p={.discover=1};
        int fd=open(".",O_RDONLY|O_DIRECTORY|O_CLOEXEC);
        if (fd<0) return 1;
        int rc=tree_collect(&p,NULL,".",1,fd);
        int complete=fault==VALID || fault==LATE_IO;
        if ((rc==0)!=(fault==VALID) || calls!=(complete ? 3u : 2u) ||
            p.count!=(size_t)complete || (complete && strcmp(p.files[0].path,"./row"))) {
            fprintf(stderr,"unexpected directory result for case %d\n",fault);
            return 1;
        }
        for (int j=0;j<p.ndirs;++j) if (close(p.dirs[j])) return 1;
        for (size_t i=0;i<p.count;++i) free(p.files[i].path);
        free(p.files);
    }
    puts("Directory retry, record bounds, file claims and failure cleanup passed");
    return 0;
}
