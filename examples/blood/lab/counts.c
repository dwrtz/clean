/* Extra experiment only. Drop -j1 and the CPU pin for all four tools on
   file counts. The original single-worker challenge remains unchanged. */
#include "command.h"

static const struct workload cases[] = {
    {"dev_names", GREP, {"-c", "Package: lib.*dev", PKG}},
    {"arch_count", GREP, {"-c", "Architecture: ", PKG}},
    {"lib_count", GREP, {"-c", "lib", PKG}},
    {"dense_count", GREP, {"-c", "INFO.*ms=[0-9]{3}", EDGE}},
    {"error_count", GREP, {"-c", "ERROR", EDGE}},
    {"log_count", GREP, {"-c", SERVICE, "corpus/log50m.txt"}},
    {"error_latency", GREP, {"-c", "ERROR.*ms=[89][0-9]{2}", "corpus/log50m.txt"}},
    {"literal", GREP, {"-c", "ERROR", "corpus/log50m.txt"}}
};

int main(int argc, char **argv) {
    require(argc == 2, "usage: counts PATH_TO_PREVIOUS_CGREP");
    require(getenv("BGREP_NO_CACHE") && !strcmp(getenv("BGREP_NO_CACHE"),"1"),
            "disable the Blood cache");
    set_cpu();
    require(!sched_getaffinity(0, sizeof cpu, &cpu), "get full CPU mask");
    const char *programs[] = {argv[1], "./cgrep", "upstream/bgrep", "bin/rg"};
    const char *labels[] = {"before", "after", "blood", "reference"};
    const int order[] = {0,1,3,2};
    puts("workload,round,position,tool,wall_ns,cpu_us,bytes");
    for (size_t i = 0; i < sizeof cases/sizeof *cases; ++i) {
        const struct workload *w = cases+i;
        size_t n = execute(w, programs[3], 0, reference).bytes;
        require(n, "empty count");
        for (int r = -2; r < 16; ++r) {
            for (int pos = 0; pos < 4; ++pos) {
                int t = (order[pos] + r + 4 + r/4) % 4;
                struct observation x = execute(w, programs[t], t < 2, observed);
                require(x.bytes == n && !memcmp(observed,reference,n), w->id);
                if (r >= 0)
                    printf("%s,%d,%d,%s,%" PRIu64 ",%" PRIu64 ",%zu\n",
                           w->id,r,pos,labels[t],x.wall_ns,x.cpu_us,n);
            }
        }
        require(!fflush(stdout),"flush counts");
    }
    return 0;
}
