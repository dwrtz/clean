/* Linux process benchmark. Run in build/. No shell, bbench or taskset on the
   measured path. All four commands write to the same kind of drained pipe. */
#define _GNU_SOURCE
#include <errno.h>
#include <inttypes.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

enum kind { GREP, JQ, TREE };
struct workload {
    const char *id;
    enum kind kind;
    const char *args[5];
};

#define SERVICE "svc-(0[0-9]|1[0-5]).*ms=[89][0-9]{2}"
#define PKG "independent/Packages"
#define EDGE "independent/edge.log"
#define STREAM "independent/packages.ndjson"
#define SENSORS "independent/readings.ndjson"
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

enum { BEFORE, AFTER, BLOOD, REF, NTOOLS };
enum { ROUNDS = 16, NTASKS = sizeof tasks/sizeof *tasks };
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
enum { CAP = 16 * 1024 * 1024 };
static char reference[CAP], observed[CAP];
static cpu_set_t cpu;

static void require(int ok, const char *message) {
    if (!ok) { fprintf(stderr, "measure: %s\n", message); exit(1); }
}

static uint64_t now(void) {
    struct timespec ts;
    require(clock_gettime(CLOCK_MONOTONIC_RAW, &ts) == 0, "clock");
    return (uint64_t)ts.tv_sec * 1000000000 + ts.tv_nsec;
}
static uint64_t micros(struct timeval t) {
    return (uint64_t)t.tv_sec * 1000000 + t.tv_usec;
}

static int compare(const void *a, const void *b) {
    return strcmp(*(char *const *)a, *(char *const *)b);
}

/* Directory order can vary. Sort only after the child has exited and the
   clock has stopped. Keep duplicate rows and require a final newline. */
static void canonicalize(char *p, size_t n) {
    require(n && p[n-1] == '\n' && !memchr(p, 0, n), "invalid tree output");
    size_t count = 0, used = 0;
    for (size_t i = 0; i < n; i++) count += p[i] == '\n';
    char **lines = malloc(count * sizeof *lines), *tmp = malloc(n);
    require(lines && tmp, "sorting output");
    char *start = p;
    for (size_t i = 0; i < n; i++) {
        if (p[i] != '\n') continue;
        lines[used++] = start;
        p[i] = 0;
        start = p+i+1;
    }
    qsort(lines, count, sizeof *lines, compare);
    size_t bytes = 0;
    for (size_t i = 0; i < count; i++) {
        size_t len = strlen(lines[i]);
        memcpy(tmp+bytes, lines[i], len);
        bytes += len;
        tmp[bytes++] = '\n';
    }
    require(bytes == n, "line sort");
    memcpy(p, tmp, n);
    free(tmp);
    free(lines);
}

struct observation { uint64_t wall_ns, cpu_us; size_t bytes; };
static struct observation run(const struct workload *w, int tool, char *dst) {
    const char *args[8] = {binaries[w->kind == JQ][tool]};
    int k = 1, fd[2], status;
    if (tool == BEFORE || tool == AFTER) args[k++] = "--strict-fast";
    for (int j = 0; w->args[j]; j++) args[k++] = w->args[j];
    require(pipe(fd) == 0, "pipe");
    struct rusage usage;
    uint64_t start = now();
    pid_t child = fork();
    require(child >= 0, "fork");
    if (!child) {
        close(fd[0]);
        if (w->kind != TREE && sched_setaffinity(0, sizeof cpu, &cpu)) _exit(125);
        if (dup2(fd[1], STDOUT_FILENO) < 0) _exit(126);
        close(fd[1]);
        execv(args[0], (char *const *)args);
        _exit(127);
    }
    close(fd[1]);
    size_t n = 0;
    while (n < CAP) {
        size_t room = CAP-n;
        ssize_t len = read(fd[0], dst+n, room < 65536 ? room : 65536);
        if (len < 0 && errno == EINTR) continue;
        require(len >= 0, "read");
        if (!len) break;
        n += (size_t)len;
    }
    close(fd[0]);
    while (wait4(child, &status, 0, &usage) < 0) require(errno == EINTR, "wait4");
    uint64_t ns = now()-start;
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0 || n == CAP) {
        fprintf(stderr, "%s: %s failed (status %d, bytes %zu)\n", w->id, args[0], status, n);
        exit(1);
    }
    if (w->kind == TREE) canonicalize(dst, n);
    return (struct observation){ns, micros(usage.ru_utime)+micros(usage.ru_stime), n};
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
static void report(void) {
    char line[256];
    require(fgets(line, sizeof line, stdin) && !strncmp(line,header,strlen(header)) &&
            !strcmp(line+strlen(header), "\n"), "CSV header");
    puts("Wall medians in ms. Ratios above 1 favor the new version. Wins compare paired wall times.");
    printf("%-15s %8s %8s %8s %9s %8s %8s %8s %8s %5s\n",
           "workload","before","after","Blood","rg/jq","vs old","vs Blood","vs ref","CPU gain","wins");
    for (int i = 0; i < NTASKS; i++) {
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
                        end == '\n' && round == r && position == pos && !strcmp(id,tasks[i].id) &&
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
               tasks[i].id, ms[BEFORE], ms[AFTER], ms[BLOOD], ms[REF],
               ms[BEFORE]/ms[AFTER], ms[BLOOD]/ms[AFTER], ms[REF]/ms[AFTER],
               old_cpu/new_cpu, wins, ROUNDS);
    }
    require(getchar() == EOF && !ferror(stdin), "unexpected CSV trailer");
}

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1],"--report")) { report(); return 0; }
    const char *arg = getenv("PIN_CPU");
    if (!arg) arg = "2";
    char *end;
    long pin = strtol(arg, &end, 10);
    require(arg != end && !*end && pin >= 0 && pin < CPU_SETSIZE, "PIN_CPU");
    CPU_ZERO(&cpu);
    CPU_SET(pin, &cpu);
    require(argc == 1 || (argc == 2 && !strcmp(argv[1], "--smoke")), "usage: measure [--smoke]");
    puts(header);
    for (size_t i = 0; i < sizeof tasks/sizeof *tasks; i++)
        measure(tasks+i, argc == 2 ? 0 : ROUNDS);
    return 0;
}
