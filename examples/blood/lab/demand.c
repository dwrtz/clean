/* Untimed input diagnostic. For each nonmatching row, count distinct
   64-byte file blocks containing a span where the literal would fit.
   Replacing just that span changes the result without changing file
   size, delimiters or any other block. No input is actually modified. */
#define _GNU_SOURCE
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

enum { BLOCK = 64 };
static void analyze(const char *id, const char *path, const char *pattern) {
    int fd = open(path, O_RDONLY);
    struct stat st;
    if (fd < 0 || fstat(fd, &st) || st.st_size <= 0) { perror(path); exit(1); }
    size_t n = (size_t)st.st_size, width = strlen(pattern);
    const char *p = mmap(NULL, n, PROT_READ, MAP_PRIVATE, fd, 0);
    if (p == MAP_FAILED) { perror(path); exit(1); }
    if (!width || width > BLOCK || strchr(pattern, '\n')) exit(1);
    size_t required = 0, matches = 0, next = 0;
    for (size_t start = 0; start < n;) {
        const char *lf = memchr(p + start, '\n', n - start);
        size_t end = lf ? (size_t)(lf - p) : n;
        if (memmem(p + start, end - start, pattern, width)) {
            ++matches;
        } else {
            for (size_t pos = start; pos < end;) {
                size_t block = pos / BLOCK;
                size_t stop = (block + 1) * BLOCK;
                if (stop > end) stop = end;
                if (stop - pos >= width && block >= next) {
                    ++required;
                    next = block + 1;
                }
                pos = stop;
            }
        }
        start = end + 1;
    }
    if (munmap((void *)p, n) || close(fd)) { perror(path); exit(1); }
    printf("%s,%zu,%zu,%zu,%zu\n", id, n, matches, (n+BLOCK-1)/BLOCK, required);
}

int main(void) {
    puts("workload,bytes,matching_rows,blocks,necessary");
    analyze("arch_count", "independent/Packages", "Architecture: ");
    analyze("lib_count", "independent/Packages", "lib");
    analyze("error_count", "independent/edge.log", "ERROR");
    analyze("literal", "corpus/log50m.txt", "ERROR");
    return fflush(stdout) || ferror(stdout);
}
