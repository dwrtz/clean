/* Untimed diagnostic for the initial unsorted parallel walk. Compile
   twice with the two tree.h snapshots. The earlier walker used split
   itself as the request to probe the root. */
#define _GNU_SOURCE
#include <sys/mman.h>
#include "tree.h"

static int inspect(const char *path) {
    struct tree_plan p={.numbers=1};
#ifdef ROOT_PROBE
    p.split=1;
#else
    p.discover=1;
#endif
    int fd=open(path,O_RDONLY|O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC);
    if (fd<0) return 1;
    int failed=tree_collect(&p,NULL,path,strlen(path),fd)!=0;
    size_t dirs=0,bytes=0;
    for (size_t i=0;i<p.count;++i) {
        dirs+=p.files[i].directory!=0;
        bytes+=strlen(p.files[i].path)+1;
        free(p.files[i].path);
    }
    free(p.files);
    for (int i=0;i<p.ndirs;++i) if (close(p.dirs[i])) failed=1;
    if (failed) return 1;
    return printf("%s,%zu,%zu,%zu,%d\n",path,p.count-dirs,dirs,bytes,p.ndirs)<0;
}

int main(void) {
    (void)tree_search;
    puts("root,files,directories,path_bytes,retained_fds");
    return inspect("corpus/compiler") || inspect("corpus/tree") || inspect("corpus") ||
        fflush(stdout) || ferror(stdout);
}
