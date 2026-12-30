/* Interleave the input control with real commands. Ask for one worker
   and pin every child, including the compiler traversal. The pipe
   reader remains unpinned. Sort numbered tree output after timing. */
#include "command.h"

static const struct workload cases[] = {
    {"arch_count", GREP, {"-j1","-c","Architecture: ",PKG}},
    {"error_count", GREP, {"-j1","-c","ERROR",EDGE}},
    {"literal", GREP, {"-j1","-c","ERROR","corpus/log50m.txt"}},
    {"compiler", GREP, {"-j1","-n","pub fn","corpus/compiler"}}
};

int main(void) {
    set_cpu();
    require(getenv("BGREP_NO_CACHE") && !strcmp(getenv("BGREP_NO_CACHE"),"1"),
            "disable the Blood cache");
    const char *programs[] = {"./read","./cgrep","upstream/bgrep","bin/rg"};
    const char *labels[] = {"read","after","blood","reference"};
    const int order[] = {0,1,3,2};
    puts("workload,round,position,tool,wall_ns,cpu_us,bytes");
    for (size_t i=0;i<sizeof cases/sizeof *cases;i++) {
        const struct workload *w=cases+i;
        struct workload access={w->id,GREP,{w->args[3]}};
        int numbered=!strcmp(w->args[1],"-n");
        char check[96];
        size_t bytes=execute(&access,programs[0],0,observed).bytes;
        require(bytes && bytes<=sizeof check,"invalid input control");
        memcpy(check,observed,bytes);
        size_t n=execute(w,programs[3],0,reference).bytes;
        require(n,"missing reference output");
        if (numbered) sort_output_lines(reference,n);
        for (int r=-2;r<16;r++) for (int pos=0;pos<4;pos++) {
            int t=(order[pos]+r+4+r/4)%4;
            struct observation x=execute(t?w:&access,programs[t],t==1,observed);
            if (!t) require(bytes==x.bytes && !memcmp(observed,check,bytes),"control changed");
            else {
                if (numbered) sort_output_lines(observed,x.bytes);
                require(n==x.bytes && !memcmp(reference,observed,n),w->id);
            }
            if (r>=0) printf("%s,%d,%d,%s,%" PRIu64 ",%" PRIu64 ",%zu\n",
                            w->id,r,pos,labels[t],x.wall_ns,x.cpu_us,x.bytes);
        }
        require(!fflush(stdout),"flush controls");
    }
    return 0;
}
