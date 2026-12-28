/* Simulate Linux directory records and I/O failures that are hard
   to reproduce with an ordinary on-disk directory. */
#define _GNU_SOURCE
#include <dirent.h>
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

enum fault { VALID, SHORT_HEADER, ZERO_SIZE, PAST_END, UNALIGNED, NO_NUL, LATE_IO };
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
    if (fault==SHORT_HEADER) return 1;
    if (fault==ZERO_SIZE) d->d_reclen=0;
    if (fault==PAST_END) return sizeof *d-1;
    if (fault==UNALIGNED) --d->d_reclen;
    return sizeof *d;
}

#define getdents64 directory_read
#include "tree.h"

int main(void) {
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
    puts("Directory retry, record bounds and late read failures passed");
    return 0;
}
