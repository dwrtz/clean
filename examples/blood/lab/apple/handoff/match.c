/* Use the existing strict process launcher and the same stdout pipe and
   normalizer as confirmation. Only the public queue cases are reachable. */
#define main paired_driver
#include "loop.c"
#undef main

enum { ARMS=6, ROUNDS=24 };

int main(int argc,char **argv) {
    require(argc==ARMS+1,"six binary paths required");
    set_cpu();
    puts("workload,round,position,arm,wall_ns,cpu_us,stdout_bytes");
    for (int i=0;i<NCASE;++i) {
        const struct workload *w=&queues[0][i];
        char path[4096];
        oracle_path(path,sizeof path,"oracle",w->id);
        FILE *f=fopen(path,"rb");
        require(f!=NULL,"oracle missing");
        size_t bytes=fread(reference,1,CAP,f);
        require(bytes && bytes<CAP && !ferror(f) && !fclose(f),"oracle read");
        for (int r=-2;r<ROUNDS;++r) {
            /* Williams square, balanced for position and predecessor. */
            for (int p=0;p<ARMS;++p) {
                int offset=p%2 ? (p+1)/2 : -p/2;
                int arm=(ARMS+i+r+offset)%ARMS;
                struct observation o=execute(w,argv[1+arm],1,observed);
                require(o.bytes==bytes && !memcmp(reference,observed,bytes),"output changed");
                if (r>=0) printf("%s,%d,%d,%d,%"PRIu64",%"PRIu64",%zu\n",
                                w->id,r,p,arm,o.wall_ns,o.cpu_us,bytes);
            }
        }
    }
    return 0;
}
