/* Linux process benchmark. Run in build/. No shell, bbench or taskset on the
   measured path. All four commands write to the same kind of drained pipe. */
#include "command.h"

static const struct workload tasks[] = {
    {"dependencies", GREP, {"-j1", "Depends: .*libssl", PKG}},
    {"dev_names", GREP, {"-j1", "-c", "Package: lib.*dev", PKG}},
    {"arch_count", GREP, {"-j1", "-c", "Architecture: ", PKG}},
    {"lib_count", GREP, {"-j1", "-c", "lib", PKG}},
    {"edge_lines", GREP, {"-j1", SERVICE, EDGE}},
    {"dense_count", GREP, {"-j1", "-c", "INFO.*ms=[0-9]{3}", EDGE}},
    {"error_count", GREP, {"-j1", "-c", "ERROR", EDGE}},
    {"big_packages", JQ, {"-r", ".[] | select(.bytes >= 1048576) | .name", "independent/packages.json"}},
    {"package_fields", JQ, {"-c", "select(.bytes >= 65536) | {name, section, bytes}", STREAM}},
    {"sections", JQ, {"-r", ".section", STREAM}},
    {"slow_nodes", JQ, {"-r", "select(.latency >= 975) | .node", SENSORS}},
    {"sensor_fields", JQ, {"-c", "select(.latency >= 400) | {seq, node}", SENSORS}},
    {"log_regex", GREP, {"-j1", SERVICE, "corpus/log50m.txt"}},
    {"array_filter", JQ, {"-r", ".[] | select(.status >= 500) | .id", "corpus/array15m.json"}},
    {"log_count", GREP, {"-j1", "-c", SERVICE, "corpus/log50m.txt"}},
    {"json_levels", JQ, {"-r", ".level", "corpus/events.ndjson"}},
    {"json_select", JQ, {"-c", "select(.status >= 400) | {id, level, ms}", "corpus/events.ndjson"}},
    {"tiny_files", TREE, {"-c", "NEEDLE_A", "corpus/tree"}},
    {"compiler", TREE, {"-n", "pub fn", "corpus/compiler"}},
    {"rare", TREE, {"-n", "VM_MAX_BYTES", "corpus/compiler"}}
};

/* These extra searches start above the two trees and three large files.
   Keep them out of the original suite and its per-workload gate. */
static const struct workload mixed[] = {
    {"mixed_count", TREE, {"-c", "NEEDLE_A", "corpus"}},
    {"mixed_lines", TREE, {"-n", "Lineage", "corpus"}}
};

/* Deliberately skewed synthetic tree. No nested directory jobs can
   explain a speedup once a worker enters the one populated directory. */
static const struct workload skew[] = {
    {"skew_count", TREE, {"-c", "NEEDLE_A", "skew"}},
    {"skew_lines", TREE, {"-n", "Lineage", "skew"}}
};

enum { BEFORE, AFTER, BLOOD, REF, NTOOLS };
enum { ROUNDS = 16, NTASKS = sizeof tasks/sizeof *tasks, NMIXED = sizeof mixed/sizeof *mixed,
       NSKEW = sizeof skew/sizeof *skew };
static const char header[] = "workload,round,position,tool,wall_ns,cpu_us,bytes";

static int slot(int r, int pos) {
    static const int order[] = {0,1,3,2};
    return (order[pos] + r + 4 + r/4) % NTOOLS;
}
static const char *labels[] = {"before", "after", "blood", "reference"};
static const char *binaries[][NTOOLS] = {
    {"before/cgrep", "./cgrep", "upstream/bgrep", "bin/rg"},
    {"before/cjq", "./cjq", "upstream/bjq", "bin/jq"}
};
/* Indexed runs use the same tasks, timer, reference and command order.
   Only the after and Blood grep invocations opt into persistent state. */
static const char *index_dir;
static struct observation run(const struct workload *w, int tool, char *dst) {
    const char *binary = binaries[w->kind == JQ][tool];
    if (index_dir && w->kind != JQ && (tool == AFTER || tool == BLOOD)) {
        struct workload indexed = {.id=w->id, .kind=w->kind};
        char path[4096];
        size_t count = 0, k = 0;
        while (count <= 4 && w->args[count]) ++count;
        require(count > 0 && count <= 4, "indexed workload arguments");
        if (tool == AFTER) {
            const char *base = strrchr(w->args[count-1], '/');
            require(base != NULL, "indexed input name");
            int n = snprintf(path,sizeof path,"%s/%s.idx",index_dir,base+1);
            require(n > 0 && (size_t)n < sizeof path, "index path");
            indexed.args[k++] = "--index";
            indexed.args[k++] = path;
            if (w->kind == TREE) indexed.args[k++] = "--watched";
            indexed.args[k++] = "--strict-fast";
        } else {
            indexed.args[k++] = "--cache";
        }
        for (size_t i = 0; i < count; ++i) indexed.args[k++] = w->args[i];
        return execute(&indexed, binary, 0, dst);
    }
    return execute(w, binary, tool == BEFORE || tool == AFTER, dst);
}

static void measure(const struct workload *w, int rounds) {
    fprintf(stderr, "%s\n", w->id);
    size_t expected = run(w, REF, reference).bytes;
    require(expected > 0, "empty output");
    /* An untimed reference, two warmups each, then balanced blocks of four.
       Each tool occupies each position once and follows every other tool
       once per block. Change the starting row of each block. */
    for (int r = -2; r < rounds; r++) {
        for (int pos = 0; pos < NTOOLS; pos++) {
            int t = slot(r, pos);
            struct observation o = run(w, t, observed);
            if (o.bytes != expected || memcmp(reference, observed, expected)) {
                fprintf(stderr, "%s: %s changed stdout in round %d\n", w->id, labels[t], r);
                exit(1);
            }
            if (r >= 0) printf("%s,%d,%d,%s,%" PRIu64 ",%" PRIu64 ",%zu\n",
                               w->id, r, pos, labels[t], o.wall_ns, o.cpu_us, o.bytes);
        }
    }
    require(fflush(stdout) == 0, "write samples");
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}
static double median(uint64_t *samples) {
    qsort(samples, ROUNDS, sizeof *samples, cmp_u64);
    return (0.5*samples[ROUNDS/2-1] + 0.5*samples[ROUNDS/2]);
}
static void report(const struct workload *suite, int count) {
    char line[256];
    require(fgets(line, sizeof line, stdin) && !strncmp(line,header,strlen(header)) &&
            !strcmp(line+strlen(header), "\n"), "CSV header");
    puts("Wall medians in ms. Ratios above 1 favor the new version. Wins compare paired wall times.");
    printf("%-15s %8s %8s %8s %9s %8s %8s %8s %8s %5s\n",
           "workload","before","after","Blood","rg/jq","vs old","vs Blood","vs ref","CPU gain","wins");
    for (int i = 0; i < count; i++) {
        uint64_t wall[NTOOLS][ROUNDS], cpu_us[NTOOLS][ROUNDS];
        size_t bytes = 0;
        int wins = 0;
        for (int r = 0; r < ROUNDS; r++) {
            for (int pos = 0; pos < NTOOLS; pos++) {
                int t = slot(r, pos), round, position;
                char id[40], tool[24], end;
                size_t n;
                require(fgets(line, sizeof line, stdin) &&
                        sscanf(line, "%39[^,],%d,%d,%23[^,],%" SCNu64 ",%" SCNu64 ",%zu%c",
                               id,&round,&position,tool,&wall[t][r],&cpu_us[t][r],&n,&end) == 8 &&
                        end == '\n' && round == r && position == pos && !strcmp(id,suite[i].id) &&
                        !strcmp(tool,labels[t]) && wall[t][r] && n && (!bytes || n == bytes),
                        "missing, reordered or inconsistent samples");
                bytes = n;
            }
            wins += wall[AFTER][r] < wall[BEFORE][r];
        }
        double ms[NTOOLS];
        for (int t = 0; t < NTOOLS; t++) ms[t] = median(wall[t])/1e6;
        double old_cpu = median(cpu_us[BEFORE]), new_cpu = median(cpu_us[AFTER]);
        require(new_cpu > 0, "CPU accounting unavailable");
        printf("%-15s %8.2f %8.2f %8.2f %9.2f %7.2fx %7.2fx %7.2fx %7.2fx %2d/%d\n",
               suite[i].id, ms[BEFORE], ms[AFTER], ms[BLOOD], ms[REF],
               ms[BEFORE]/ms[AFTER], ms[BLOOD]/ms[AFTER], ms[REF]/ms[AFTER],
               old_cpu/new_cpu, wins, ROUNDS);
    }
    require(getchar() == EOF && !ferror(stdin), "unexpected CSV trailer");
}

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1],"--report")) { report(tasks, NTASKS); return 0; }
    if (argc == 2 && !strcmp(argv[1],"--report-mixed")) { report(mixed, NMIXED); return 0; }
    if (argc == 2 && !strcmp(argv[1],"--report-skew")) { report(skew, NSKEW); return 0; }
    if (argc == 3 && (!strcmp(argv[1],"--mixed") || !strcmp(argv[1],"--skew"))) {
        int synthetic = !strcmp(argv[1],"--skew");
        require(getenv("BGREP_NO_CACHE") && !strcmp(getenv("BGREP_NO_CACHE"),"1"),
                "disable the Blood cache");
        binaries[GREP][BEFORE] = argv[2];
        puts(header);
        const struct workload *suite = synthetic ? skew : mixed;
        int count = synthetic ? NSKEW : NMIXED;
        for (int i = 0; i < count; ++i) measure(suite+i, ROUNDS);
        return 0;
    }
    set_cpu();
    /* Untimed differential check. Keep workload definitions and output
       normalization identical to the process benchmark. */
    if (argc == 4 && !strcmp(argv[1], "--check")) {
        for (int i = 0; i < NTASKS; ++i) {
            const struct workload *w = tasks+i;
            size_t n = run(w, AFTER, reference).bytes;
            require(n > 0, "missing release output");
            fprintf(stderr, "process,%s,", w->id);
            struct observation test = execute(w, argv[2 + (w->kind == JQ)], 1, observed);
            require(test.bytes == n && !memcmp(reference, observed, n), w->id);
        }
        return 0;
    }
    if (argc >= 3 && !strcmp(argv[1],"--index-dir")) {
        index_dir = argv[2];
        const char *cache = getenv("BGREP_CACHE_DIR");
        require(*index_dir == '/' && cache && *cache == '/' && !getenv("BGREP_NO_CACHE"),
                "indexed mode needs absolute index and Blood cache directories, cache enabled");
        argv += 2;
        argc -= 2;
    }
    require(argc == 1 || (argc == 2 && !strcmp(argv[1],"--smoke")),
            "usage: measure [--index-dir DIR] [--smoke]");
    puts(header);
    for (size_t i = 0; i < sizeof tasks/sizeof *tasks; i++)
        measure(tasks+i, argc == 2 ? 0 : ROUNDS);
    return 0;
}
