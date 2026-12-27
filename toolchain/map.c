/* Fixed-project M18 replay. The reviewed manifest, M17 proof prefix and
   M18 schedule template are inputs. This does not translate arbitrary map
   implementations or repeat the historical performance experiments. */
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

#define M18_MANIFEST "bee8a5d177e63bb3b242907d49af53a02d0282e64f8dbe45d749e6dfd4ba7234"
#define MAP_EVIDENCE "evidence/delayed/"
#define MAP_MODELS "core/IncrementalBridge.lean", "core/IncrementalPrefix.lean", \
    "core/DelayedPlan.lean", "core/DelayedState.lean", "core/DelayedCommit.lean", \
    "core/DelayedCertificate.lean", "core/DelayedCosts.lean"

/* All functions except clean_map and wait_for run inside the replay child.
   Keep exit paths local to that process. The parent owns scratch cleanup. */
static void need(int ok, const char *what)
{
    if (!ok) {
        fprintf(stderr, "M18 replay failed: %s\n", what);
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

static void run_to(const char *out, int append, char *const argv[])
{
    pid_t pid = fork();
    if (!pid) {
        if (out) {
            int fd = open(out, O_WRONLY | O_CREAT | (append ? O_APPEND : O_TRUNC), 0600);
            need(fd >= 0 && dup2(fd, STDOUT_FILENO) >= 0, out);
            if (fd != STDOUT_FILENO) close(fd);
        }
        execvp(argv[0], argv);
        perror(argv[0]);
        _exit(127);
    }
    need(wait_for(pid), argv[0]);
}

#define RUN(...) run_to(NULL, 0, (char *[]){ __VA_ARGS__, NULL })
#define SAVE(file, ...) run_to(file, 0, (char *[]){ __VA_ARGS__, NULL })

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
    need(chdir("milestones/m18") == 0, "run from repository root");
    RUN("cp", "--parents", "SHA256SUMS", "lean-toolchain",
        "batch.h", "cmap.h", "dispatch.h", "delayed_map.h", "epoch_map.h",
        "delayed_example.c", "dispatch_example.c", "runtime/delayed_map.c",
        "runtime/dispatch.c", "projects/table/unit.c", "tests/delayed_cases.c",
        "tests/DelayedCases.lean", "evidence/delayed-cases.txt",
        "evidence/delayed-demo.txt", "evidence/dispatch-demo.txt",
        "evidence/segmented/Checked.lean", "evidence/segmented/Schedule.lean",
        "evidence/table/unit.o", MAP_EVIDENCE "Checked.lean",
        MAP_EVIDENCE "Schedule.lean", MAP_EVIDENCE "delayed_map.o",
        MAP_EVIDENCE "fast.o", MAP_EVIDENCE "smooth.o", MAP_EVIDENCE "dispatch.o",
        MAP_MODELS, dir);
    int origin = open(".", O_RDONLY | O_CLOEXEC);
    need(origin >= 0 && chdir(dir) == 0, "entering private snapshot");
    FILE *root = start("root.sha");
    fputs(M18_MANIFEST "  SHA256SUMS\n", root);
    finish(root);
    RUN("sha256sum", "--quiet", "--strict", "-c", "root.sha");
    /* The snapshot includes just the files the replay consumes. Check those
       private copies, then the full source archive against the same manifest. */
    RUN("sha256sum", "--quiet", "--strict", "--ignore-missing", "-c", "SHA256SUMS");
    char manifest[128];
    int len = snprintf(manifest, sizeof manifest, "%s/SHA256SUMS", dir);
    need(len > 0 && (size_t)len < sizeof manifest && !fchdir(origin), "archive path");
    close(origin);
    RUN("sha256sum", "--quiet", "--strict", "-c", manifest);
    need(chdir(dir) == 0, "private snapshot");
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

static void worker(char *cc, int exact)
{
    char *src = read_text("projects/table/unit.c");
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
            "-std=c17", "-O3", "-fno-lto", "-ffreestanding", exact ? "-nostdlibinc" : "-Wall",
            "-pedantic-errors", "-Werror", "-Werror=return-type",
            "-c", "unit.c", "-o", pass ? "erased.o" : "unit.o");
    }
    RUN("cmp", "unit.o", "erased.o");
    if (exact) RUN("cmp", "unit.o", "evidence/table/unit.o");
    free(src);
}

#define MAP_CC cc, exact ? "--target=x86_64-unknown-linux-gnu" : "-m64", \
    "-std=c17", "-O3", "-fno-lto", "-pthread", "-Wall", "-Wextra", "-Werror", "-I."

static void profiles(char *cc, int exact, unsigned init[3], unsigned copy[3])
{
    char *modes[] = {"-DCM_PROFILE=0","-DCM_PROFILE=1","-DCM_PROFILE=2"};
    char *objects[] = { MAP_EVIDENCE "delayed_map.o", MAP_EVIDENCE "fast.o",
                        MAP_EVIDENCE "smooth.o" };
    FILE *probe = start("probe.c");
    fputs("#include \"runtime/delayed_map.c\"\n#include <stdio.h>\n"
          "int main(void) { printf(\"%d %d %d %d\\n\","
          " INIT_DIV, COPY_DIV, INIT_STEP, COPY_STEP); }\n", probe);
    finish(probe);
    RUN(MAP_CC, "-c", "runtime/dispatch.c", "-o", "dispatch.o");
    if (exact) RUN("cmp", "dispatch.o", MAP_EVIDENCE "dispatch.o");
    for (int i = 0; i < 3; ++i) {
        RUN(MAP_CC, modes[i], "probe.c", "-o", "probe");
        SAVE("divisors", "./probe");
        char *values = read_text("divisors");
        unsigned clear, scan;
        need(sscanf(values, "%u%u%u%u", &init[i], &copy[i], &clear, &scan) == 4 &&
             clear == 16*init[i] && scan == 8*copy[i], "profile widths");
        free(values);
        RUN(MAP_CC, modes[i], "-c", "runtime/delayed_map.c", "-o", "map.o");
        if (exact) RUN("cmp", "map.o", objects[i]);
        RUN(MAP_CC, "delayed_example.c", "map.o", "-o", "demo");
        SAVE("out", "./demo");
        RUN("cmp", "out", "evidence/delayed-demo.txt");
        RUN(MAP_CC, "dispatch_example.c", "map.o", "dispatch.o", "-o", "dispatcher");
        SAVE("out", "./dispatcher");
        RUN("cmp", "out", "evidence/dispatch-demo.txt");
        RUN(MAP_CC, modes[i], "-DCM_TEST_HOOKS", "tests/delayed_cases.c",
            "runtime/delayed_map.c", "-o", "cases");
        run_to("c.trace", i != 0, (char *[]){ "./cases", NULL });
    }
    RUN("cmp", "c.trace", "evidence/delayed-cases.txt");
}

/* Rebuild the M18 portion from the measured profile widths and seven
   model files. Keep the reviewed M17 prefix and the list of audit goals. */
static void replay(char *lean, const unsigned init[3], const unsigned copy[3])
{
    char *prior = read_text("evidence/segmented/Checked.lean");
    char *old = read_text("evidence/segmented/Schedule.lean");
    *locate(prior, old) = 0;
    char *sched = read_text(MAP_EVIDENCE "Schedule.lean");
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
    RUN("cmp", "Schedule.lean", MAP_EVIDENCE "Schedule.lean");
    free(sched);
    sched = read_text("Schedule.lean");
    char *proof = read_text(MAP_EVIDENCE "Checked.lean");
    char *models[] = {MAP_MODELS, NULL};
    f = start("Checked.lean");
    fprintf(f, "%s\n%s\n", prior, sched);
    for (size_t i = 0; models[i]; i++) {
        char *part = read_text(models[i]);
        fprintf(f, "%s\n", part);
        free(part);
    }
    fputs(locate(proof, "#print axioms Inc.skip\n"), f);
    finish(f);
    RUN("cmp", "Checked.lean", MAP_EVIDENCE "Checked.lean");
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
    free(old);
    free(prior);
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
        char *lean = getenv("LEAN");
        char *cc = getenv(exact ? "CLANG" : "CC");
        if (!lean || !*lean) lean = "lean";
        if (!cc || !*cc) cc = exact ? "clang-19" : "cc";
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
    printf("M18 replay passed, 405 files, 265 declarations, 82944 C/Lean writes, "
           "3 profiles, %s.\n", exact ? "5 archived objects matched" : "fresh native builds");
    return 0;
}
