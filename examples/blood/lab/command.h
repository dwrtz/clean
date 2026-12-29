/* Fresh process timer shared by the benchmark and the tuner. */
#ifndef CLEAN_COMMAND_H
#define CLEAN_COMMAND_H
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
    const char *args[9]; /* indexed cgrep prepends up to four flags */
};

#define SERVICE "svc-(0[0-9]|1[0-5]).*ms=[89][0-9]{2}"
#define PKG "independent/Packages"
#define EDGE "independent/edge.log"
#define STREAM "independent/packages.ndjson"
#define SENSORS "independent/readings.ndjson"
enum { CAP = 16 * 1024 * 1024 };
static char reference[CAP], observed[CAP];
#ifdef __linux__
static cpu_set_t cpu;
#endif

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
static void sort_output_lines(char *p, size_t n) {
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
static void set_cpu(void) {
#ifdef __linux__
    const char *arg = getenv("PIN_CPU");
    if (!arg) arg = "2";
    char *end;
    long pin = strtol(arg, &end, 10);
    require(arg != end && !*end && pin >= 0 && pin < CPU_SETSIZE, "PIN_CPU");
    CPU_ZERO(&cpu);
    CPU_SET(pin, &cpu);
#endif
}

static struct observation execute(const struct workload *w, const char *binary,
                                  int strict, char *dst) {
    const char *args[10] = {binary};
    int k = 1, fd[2], status;
    if (strict) args[k++] = "--strict-fast";
    for (int j = 0; w->args[j]; j++) args[k++] = w->args[j];
    require(pipe(fd) == 0, "pipe");
    struct rusage usage;
    uint64_t start = now();
    pid_t child = fork();
    require(child >= 0, "fork");
    if (!child) {
        close(fd[0]);
#ifdef __linux__
        if (w->kind != TREE && sched_setaffinity(0, sizeof cpu, &cpu)) _exit(125);
#endif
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
    if (w->kind == TREE) sort_output_lines(dst, n);
    return (struct observation){ns, micros(usage.ru_utime)+micros(usage.ru_stime), n};
}

#endif
