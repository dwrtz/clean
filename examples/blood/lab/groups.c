/* Supplemental single-worker experiment. Run from build/. Compare one
   grouped search with the sum of separate process timings for the same
   ordered patterns. The individual-query challenge is scored separately. */
#include "command.h"

static const struct group {
    const char *id, *path, *pattern[3];
} groups[] = {
    {"packages", PKG, {"Package: lib.*dev", "Architecture: ", "lib"}},
    {"edge", EDGE, {"INFO.*ms=[0-9]{3}", "ERROR"}},
    {"log", "corpus/log50m.txt", {SERVICE, "ERROR", "ERROR.*ms=[89][0-9]{2}"}}
};

enum { SEPARATE, GROUPED, BLOOD, TOOLS };
static const char *labels[] = {"separate", "grouped", "blood"};

static void measure(const struct group *g) {
    struct workload batch = {g->id, GREP, {"--counts", "-j1"}};
    struct workload single[3];
    size_t count = g->pattern[2] ? 3 : 2, offset[4] = {0};
    for (size_t i = 0; i < count; ++i) {
        batch.args[i+2] = g->pattern[i];
        single[i] = (struct workload){g->id, GREP, {"-j1", "-c", g->pattern[i], g->path}};
        size_t n = execute(single+i, "bin/rg", 0, observed).bytes;
        require(n && n <= CAP-offset[i] && observed[n-1] == '\n', "invalid count");
        memcpy(reference+offset[i], observed, n);
        offset[i+1] = offset[i]+n;
    }
    batch.args[count+2] = "--";
    batch.args[count+3] = g->path;

    /* Reverse the rotation on odd rounds. Each permutation occurs twice. */
    for (int r = -2; r < 12; ++r) {
        for (int pos = 0; pos < TOOLS; ++pos) {
            int t = (r + TOOLS + (r%2 ? 2*pos : pos)) % TOOLS;
            struct observation total = {0};
            if (t == GROUPED) {
                total = execute(&batch, "./cgrep", 1, observed);
                require(total.bytes == offset[count] &&
                        !memcmp(observed, reference, total.bytes), g->id);
            } else {
                const char *bin = t == BLOOD ? "upstream/bgrep" : "./cgrep";
                for (size_t i = 0; i < count; ++i) {
                    struct observation x = execute(single+i, bin, t == SEPARATE, observed);
                    require(x.bytes == offset[i+1]-offset[i] &&
                            !memcmp(observed, reference+offset[i], x.bytes), g->id);
                    total.wall_ns += x.wall_ns;
                    total.cpu_us += x.cpu_us;
                    total.bytes += x.bytes;
                }
            }
            if (r >= 0)
                printf("%s,%d,%d,%s,%" PRIu64 ",%" PRIu64 ",%zu\n",
                       g->id,r,pos,labels[t],total.wall_ns,total.cpu_us,total.bytes);
        }
    }
    require(!fflush(stdout), "flush groups");
}

int main(void) {
    require(getenv("BGREP_NO_CACHE") && !strcmp(getenv("BGREP_NO_CACHE"),"1"),
            "disable the Blood cache");
    set_cpu();
    puts("workload,round,position,tool,wall_ns,cpu_us,bytes");
    for (size_t i = 0; i < sizeof groups / sizeof *groups; ++i) measure(groups+i);
    return 0;
}
