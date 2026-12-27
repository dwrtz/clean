/* Replay of the fixed concurrent map example. The source manifest binds
   the C and Lean inputs and the original proof, trace and object digests. */
#define _POSIX_C_SOURCE 200809L
#include "internal.h"
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

#define MAP_MANIFEST "3815bdff518b15b9cd19dee84b5639cde89e5ed9df22cb8bb16f5ecd7eec2d43"
#define MAP_BASE "proof/Core.lean", "proof/Table.lean", "proof/Concurrent.lean", \
    "proof/Batch.lean", "proof/Dispatch.lean", "proof/Reader.lean", "proof/Epoch.lean"
#define MAP_MODELS "proof/IncrementalBridge.lean", "proof/IncrementalPrefix.lean", \
    "proof/DelayedPlan.lean", "proof/DelayedState.lean", "proof/DelayedCommit.lean", \
    "proof/DelayedCertificate.lean", "proof/DelayedCosts.lean"

/* All functions except clean_map and wait_for run inside the replay child.
   Keep exit paths local to that process. The parent owns scratch cleanup. */
static void need(int ok, const char *what)
{
    if (!ok) {
        fprintf(stderr, "Map replay failed: %s\n", what);
        _exit(1);
    }
}

static int wait_for(pid_t pid)
{
    if (pid < 0) return 0;
    int status;
    pid_t rc;
    do rc = waitpid(pid, &status, 0); while (rc < 0 && errno == EINTR);
    return rc == pid && WIFEXITED(status) && WEXITSTATUS(status) == 0;
}

static void run_to(const char *out, int append, const char *const argv[])
{
    pid_t pid = fork();
    if (!pid) {
        if (out) {
            int fd = open(out, O_WRONLY | O_CREAT | (append ? O_APPEND : O_TRUNC), 0600);
            need(fd >= 0 && dup2(fd, STDOUT_FILENO) >= 0, out);
            if (fd != STDOUT_FILENO) close(fd);
        }
        execvp(argv[0], (char *const *)argv);
        perror(argv[0]);
        _exit(127);
    }
    need(wait_for(pid), argv[0]);
}

#define RUN(...) run_to(NULL, 0, (const char *[]){ __VA_ARGS__, NULL })
#define SAVE(file, ...) run_to(file, 0, (const char *[]){ __VA_ARGS__, NULL })

static FILE *start(const char *name)
{
    FILE *f = fopen(name, "wb");
    need(f != NULL, name);
    return f;
}

static void finish(FILE *f)
{
    need(!ferror(f) && fclose(f) == 0, "writing scratch file");
}

/* Only called on manifest-bound text and short tool outputs. */
static char *read_text(const char *name)
{
    FILE *f = fopen(name, "rb");
    need(f && fseek(f, 0, SEEK_END) == 0, name);
    long n = ftell(f);
    need(n > 0 && n < 4000000 && fseek(f, 0, SEEK_SET) == 0, name);
    char *buf = malloc((size_t)n + 1);
    need(buf && fread(buf, 1, (size_t)n, f) == (size_t)n &&
         fclose(f) == 0 && !memchr(buf, 0, (size_t)n), name);
    buf[n] = 0;
    return buf;
}

static char *locate(char *src, const char *marker)
{
    char *at = strstr(src, marker);
    need(at != NULL, marker);
    return at;
}

static void snapshot(char *dir)
{
    need(chdir("examples/map") == 0, "run from repository root");
    RUN("cp", "--parents", "SHA256SUMS", "include/batch.h", "include/cmap.h",
        "include/dispatch.h", "include/delayed_map.h", "include/epoch_map.h",
        "examples/delayed.c", "examples/dispatch.c", "runtime/delayed_map.c",
        "runtime/dispatch.c", "tests/unit.c", "tests/delayed_cases.c",
        "tests/DelayedCases.lean", "tests/replay.sha256", "tests/objects.sha256",
        "tests/delayed-demo.txt", "tests/dispatch-demo.txt",
        MAP_BASE, "proof/Schedule.lean", MAP_MODELS, "proof/Audit.lean", dir);
    need(chdir(dir) == 0, "entering private snapshot");
    FILE *root = start("root.sha");
    fputs(MAP_MANIFEST "  SHA256SUMS\n", root);
    finish(root);
    RUN("sha256sum", "--quiet", "--strict", "-c", "root.sha");
    RUN("sha256sum", "--quiet", "--strict", "-c", "SHA256SUMS");
}

static void audit(char *proof)
{
    char *output = read_text("audit");
    char *save, *line = strtok_r(output, "\n", &save);
    unsigned count = 0;
    while ((proof = strstr(proof, "\n#print axioms "))) {
        proof += strlen("\n#print axioms ");
        size_t n = strcspn(proof, "\n");
        const char *prefix = memchr(proof, '.', n) ? "" : "Project.";
        char target[256];
        int len = snprintf(target, sizeof target, "'%s%.*s' ", prefix, (int)n, proof);
        need(len > 0 && (size_t)len < sizeof target && line &&
             !strncmp(line, target, (size_t)len), "Lean audit order or declaration");
        const char *suffix = line + len;
        need(!strcmp(suffix, "does not depend on any axioms") ||
             !strcmp(suffix, "depends on axioms: [propext]") ||
             !strcmp(suffix, "depends on axioms: [propext, Quot.sound]") ||
             !strcmp(suffix, "depends on axioms: [propext, Classical.choice, Quot.sound]"),
             target);
        count++;
        line = strtok_r(NULL, "\n", &save);
    }
    need(count == 265 && !line, "Lean declaration count");
    free(output);
}

static void worker(const char *cc, int exact)
{
    /* FTLC archives comments in .o files. Compare its machine listings
       at the same input path, and require all three function bodies. */
    int listing = !exact && is_ftlc();
    const char *before = listing ? "unit.s" : "unit.o";
    const char *after = listing ? "erased.s" : "erased.o";
    char *src = read_text("tests/unit.c");
    for (int pass = 0; pass < 2; ++pass) {
        FILE *f = start("unit.c");
        if (pass) {
            char *p = src, *begin;
            unsigned erased = 0;
            while ((begin = strstr(p, "/" "*@ contract "))) {
                *begin = 0;
                fputs(p, f);
                p = locate(begin+1, "*/")+2;
                erased++;
            }
            need(erased == 3, "worker contracts");
            fputs(p, f);
        } else fputs(src, f);
        finish(f);
        RUN(cc, exact ? "--target=x86_64-unknown-linux-gnu" : "-m64",
            "-std=c17", "-O3", "-fno-lto", listing ? "-Wextra" : "-ffreestanding",
            exact ? "-nostdlibinc" : "-Wall",
            "-pedantic-errors", "-Werror", "-Werror=return-type",
            listing ? "-S" : "-c", "unit.c", "-o", pass ? after : before);
    }
    RUN("cmp", before, after);
    if (listing) {
        char *text = read_text(before);
        locate(text, "\ntable_put:\n");
        locate(text, "\ntable_get:\n");
        locate(text, "\ntable_destroy:\n");
        free(text);
    }
    free(src);
}

#define MAP_CC cc, exact ? "--target=x86_64-unknown-linux-gnu" : "-m64", \
    "-std=c17", "-O3", "-fno-lto", "-pthread", "-Wall", "-Wextra", "-Werror", "-Iinclude"

static void profiles(const char *cc, int exact, unsigned init[3], unsigned copy[3])
{
    char *modes[] = {"-DCM_PROFILE=0","-DCM_PROFILE=1","-DCM_PROFILE=2"};
    const char *objects[] = { "delayed_map.o", "fast.o", "smooth.o" };
    FILE *probe = start("probe.c");
    fputs("#include \"runtime/delayed_map.c\"\n#include <stdio.h>\n"
          "int main(void) { printf(\"%d %d %d %d\\n\","
          " INIT_DIV, COPY_DIV, INIT_STEP, COPY_STEP); }\n", probe);
    finish(probe);
    RUN(MAP_CC, "-c", "runtime/dispatch.c", "-o", "dispatch.o");
    for (int i = 0; i < 3; ++i) {
        RUN(MAP_CC, modes[i], "probe.c", "-o", "probe");
        SAVE("divisors", "./probe");
        char *values = read_text("divisors");
        unsigned clear, scan;
        need(sscanf(values, "%u%u%u%u", &init[i], &copy[i], &clear, &scan) == 4 &&
             clear == 16*init[i] && scan == 8*copy[i], "profile widths");
        free(values);
        RUN(MAP_CC, modes[i], "-c", "runtime/delayed_map.c", "-o", "map.o");
        RUN(MAP_CC, "examples/delayed.c", "map.o", "-o", "demo");
        SAVE("out", "./demo");
        RUN("cmp", "out", "tests/delayed-demo.txt");
        /* FTLC 0.4.28 omits this Linux clock_nanosleep flag in time.h. */
        RUN(MAP_CC, "examples/dispatch.c", "map.o", "dispatch.o", "-o", "dispatcher",
            !exact && is_ftlc() ? "-DTIMER_ABSTIME=1" : NULL);
        SAVE("out", "./dispatcher");
        RUN("cmp", "out", "tests/dispatch-demo.txt");
        RUN(MAP_CC, modes[i], "-DCM_TEST_HOOKS", "tests/delayed_cases.c",
            "runtime/delayed_map.c", "-o", "cases");
        run_to("c.trace", i != 0, (const char *[]){ "./cases", NULL });
        if (exact) need(rename("map.o", objects[i]) == 0, objects[i]);
    }
    if (exact) RUN("sha256sum", "--quiet", "--strict", "-c", "tests/objects.sha256");
}

static void append_proofs(FILE *f, const char *const files[])
{
    for (size_t i = 0; files[i]; i++) {
        char *part = read_text(files[i]);
        fprintf(f, "%s\n", part);
        free(part);
    }
}

/* Keep the M18 proof byte-identical, including its blank section separators.
   Rebuild the schedule using the widths measured in the compiled C code. */
static void replay(const char *lean, const unsigned init[3], const unsigned copy[3])
{
    char *sched = read_text("proof/Schedule.lean");
    char *tail = locate(sched, "\ndef initStep ");
    *locate(sched, "def initDiv ") = 0;
    FILE *f = start("Schedule.lean");
    fputs(sched, f);
    const unsigned *widths[] = {init, copy};
    for (int i = 0; i < 2; ++i)
        fprintf(f, "def %sDiv : Mode → Nat\n  | .standard => %u\n"
                   "  | .fast => %u\n  | .smooth => %u\n", i ? "copy" : "init",
                   widths[i][0], widths[i][1], widths[i][2]);
    fputs(tail, f);
    finish(f);
    RUN("cmp", "Schedule.lean", "proof/Schedule.lean");
    free(sched);
    sched = read_text("Schedule.lean");
    char *goals = read_text("proof/Audit.lean");
    f = start("Checked.lean");
    append_proofs(f, (const char *[]){MAP_BASE, NULL});
    fprintf(f, "\n\n%s\n", sched);
    append_proofs(f, (const char *[]){MAP_MODELS, NULL});
    fputs(goals, f);
    free(goals);
    finish(f);
    RUN("sha256sum", "--quiet", "--strict", "-c", "tests/replay.sha256");
    char *proof = read_text("Checked.lean");
    SAVE("audit", lean, "-t0", "-DmaxHeartbeats=4800000", "-DmaxRecDepth=4096",
         "-DwarningAsError=true", "-Dlinter.unusedSimpArgs=false", "Checked.lean");
    audit(proof);

    char *cases = read_text("tests/DelayedCases.lean");
    char *work = locate(proof, "def initWork ");
    *locate(work, "theorem budget ") = 0;
    f = start("Cases.lean");
    fprintf(f, "import Std\n%s\nnamespace Inc\n%s\nend Inc\n%s", sched, work, cases);
    finish(f);
    SAVE("lean.trace", lean, "--run", "Cases.lean");
    RUN("cmp", "c.trace", "lean.trace");
    free(cases);
    free(proof);
    free(sched);
}

int clean_map(int exact)
{
    char scratch[] = "/tmp/clean-map-XXXXXX";
    if (!mkdtemp(scratch)) { perror("mkdtemp"); return 1; }
    pid_t pid = fork();
    if (pid == 0) {
        const char *vars[] = {"CPATH", "C_INCLUDE_PATH", "CPLUS_INCLUDE_PATH",
            "CCC_OVERRIDE_OPTIONS", "GCC_EXEC_PREFIX", "COMPILER_PATH",
            "LEAN_PATH", "LEAN_SRC_PATH", NULL};
        for (int i = 0; vars[i]; i++) need(!unsetenv(vars[i]), vars[i]);
        const char *lean = tool("LEAN", "lean");
        const char *cc = exact ? tool("CLANG", "clang-19") : backend();
        snapshot(scratch);
        SAVE("version", lean, "--version");
        char *version = read_text("version");
        locate(version, "version 4.24.0,");
        free(version);
        if (exact) {
            SAVE("version", cc, "--version");
            version = read_text("version");
            const char pinned[] = "Debian clang version 19.1.7 (3+b1)\n";
            need(!strncmp(version, pinned, sizeof pinned - 1),
                 "exact object replay requires Debian Clang 19.1.7 (3+b1)");
            free(version);
        }
        worker(cc, exact);
        unsigned init[3], copy[3];
        profiles(cc, exact, init, copy);
        replay(lean, init, copy);
        _exit(0);
    }
    int ok = wait_for(pid);
    pid = fork();
    if (!pid) {
        execlp("rm", "rm", "-rf", "--", scratch, (char *)NULL);
        _exit(127);
    }
    if (!wait_for(pid) || !ok) return 1;
    printf("Map replay passed, 32 inputs, 265 declarations, 82944 C/Lean writes, "
           "3 profiles, %s.\n", exact ? "5 archived object digests matched" : "fresh native builds");
    return 0;
}
