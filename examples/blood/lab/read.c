/* Single-core I/O diagnostic. Run from build/ on the checked corpora.
   Each measurement launches a fresh child using the search harness timer. */
#include "command.h"
#include <dirent.h>
#include <fcntl.h>
#include <immintrin.h>
#include <sys/mman.h>
#include <sys/stat.h>

static const struct input {
    const char *path;
    size_t bytes, files;
} inputs[] = {
    {PKG, 56634892, 1},
    {EDGE, 43264950, 1},
    {"corpus/log50m.txt", 50347177, 1},
    {"corpus/compiler", 103357273, 2388}
};
enum { NINPUTS = sizeof inputs / sizeof *inputs, RESULT = 96 };

static uint64_t sweep(int fd, size_t n) {
    struct stat st;
    require(!fstat(fd, &st) && S_ISREG(st.st_mode) && (uintmax_t)st.st_size == n,
            "wrong file size or type");
    const unsigned char *p = mmap(NULL, n, PROT_READ, MAP_PRIVATE | MAP_POPULATE, fd, 0);
    require(p != MAP_FAILED, "mmap");
    __m256i a = _mm256_setzero_si256(), b = a;
    size_t i = 0;
    for (; n-i >= 64; i += 64) {
        if (n-i > 4096) __builtin_prefetch(p+i+4096);
        a = _mm256_xor_si256(a, _mm256_loadu_si256((const __m256i_u *)(p+i)));
        b = _mm256_xor_si256(b, _mm256_loadu_si256((const __m256i_u *)(p+i+32)));
    }
    uint64_t lanes[4];
    _mm256_storeu_si256((__m256i_u *)lanes, _mm256_xor_si256(a, b));
    uint64_t sum = lanes[0] ^ lanes[1] ^ lanes[2] ^ lanes[3];
    for (; i < n; ++i) sum ^= (uint64_t)p[i] << (8*(i%8));
    require(!munmap((void *)p, n) && !close(fd), "release mapping");
    return sum;
}

/* Take ownership of a directory descriptor. Reuse one read buffer across
   the whole walk, including files in nested directories. */
static void walk(int fd, size_t *files, size_t *bytes) {
    static unsigned char buffer[128 * 1024];
    DIR *dir = fdopendir(fd);
    require(dir != NULL, "fdopendir");
    for (;;) {
        errno = 0;
        struct dirent *entry = readdir(dir);
        if (!entry) { require(!errno, "readdir"); break; }
        const char *name = entry->d_name;
        if (name[0] == '.') continue;
        unsigned type = entry->d_type;
        if (type == DT_UNKNOWN) {
            struct stat st;
            require(!fstatat(fd, name, &st, AT_SYMLINK_NOFOLLOW), name);
            type = IFTODT(st.st_mode);
        }
        if (type != DT_DIR && type != DT_REG) continue;
        int child = openat(fd, name, O_RDONLY | O_NOFOLLOW | O_NONBLOCK |
                                     (type == DT_DIR ? O_DIRECTORY : 0));
        require(child >= 0, name);
        if (type == DT_DIR) { walk(child, files, bytes); continue; }
        for (;;) {
            ssize_t n = read(child, buffer, sizeof buffer);
            if (n < 0 && errno == EINTR) continue;
            require(n >= 0, name);
            if (!n) break;
            *bytes += (size_t)n;
        }
        require(!close(child), name);
        ++*files;
    }
    require(!closedir(dir), "closedir");
}

static int read_input(const struct input *in) {
    int fd = open(in->path, O_RDONLY | O_NOFOLLOW | O_NONBLOCK |
                            (in->files > 1 ? O_DIRECTORY : 0));
    require(fd >= 0, in->path);
    size_t files = 0, bytes = 0;
    uint64_t sum = 0;
    if (in->files > 1) {
        walk(fd, &files, &bytes);
        require(files == in->files && bytes == in->bytes, "wrong tree size");
    } else {
        files = 1;
        bytes = in->bytes;
        sum = sweep(fd, bytes);
    }
    return printf("%zu %zu %016" PRIx64 "\n", files, bytes, sum) < 0 || fflush(stdout);
}

int main(int argc, char **argv) {
    if (argc == 2) for (int i = 0; i < NINPUTS; i++)
        if (!strcmp(argv[1], inputs[i].path)) return read_input(&inputs[i]);
    require(argc == 1, "expected no arguments or a diagnostic input path");
    set_cpu();
    puts("input,round,wall_ns,cpu_us,bytes");
    size_t sizes[NINPUTS] = {0};
    for (int r = -2; r < 16; r++) for (int j = 0; j < NINPUTS; j++) {
        int i = (r + NINPUTS + j) % NINPUTS;
        const struct input *in = &inputs[i];
        /* GREP requests CPU pinning for every child, including the tree. */
        struct workload w = {in->path, GREP, {in->path}};
        struct observation o = execute(&w, argv[0], 0, observed);
        char *expected = reference + i*RESULT;
        require(o.bytes && o.bytes <= RESULT, "invalid diagnostic output");
        if (r == -2) {
            sizes[i] = o.bytes;
            memcpy(expected, observed, o.bytes);
        } else require(sizes[i] == o.bytes && !memcmp(expected, observed, o.bytes),
                       "unstable diagnostic output");
        if (r >= 0) printf("%s,%d,%" PRIu64 ",%" PRIu64 ",%zu\n",
                           in->path, r, o.wall_ns, o.cpu_us, in->bytes);
    }
    return fflush(stdout) || ferror(stdout);
}
