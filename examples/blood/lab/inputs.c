/* Two independent corpora. No values are derived from the Blood generator. */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void require(int ok, const char *why) {
    if (!ok) { fprintf(stderr, "inputs: %s\n", why); exit(1); }
}
static FILE *output(const char *path) {
    FILE *f = fopen(path, "w");
    require(f != NULL, path);
    return f;
}
static void finish(FILE *f) {
    require(!ferror(f) && !fclose(f), "file I/O failed");
}

/* Extract a fixed projection from the pinned Debian control file. Reject
   anything that would require JSON escaping. Never skip a package. */
static void packages(void) {
    FILE *in = fopen("Packages", "r");
    require(in != NULL, "no Packages file");
    FILE *stream = output("packages.ndjson"), *array = output("packages.json");
    static const char *const keys[] = {"Package", "Section", "Architecture", "Filename", "Size"};
    enum { N = sizeof keys / sizeof *keys };
    char *field[N] = {0}, *line = NULL;
    size_t cap = 0;
    int rows = 0;
    fputs("[", array);
    while (getline(&line, &cap, in) >= 0) {
        line[strcspn(line, "\n")] = 0;
        if (*line) {
            for (int i = 0; i < N; i++) {
                size_t n = strlen(keys[i]);
                if (strncmp(line, keys[i], n) || strncmp(line+n, ": ", 2)) continue;
                const char *s = line+n+2;
                require(!field[i] && *s, "missing or duplicate field");
                for (const char *p = s; *p; p++)
                    require(*p >= 32 && *p < 127 && *p != '"' && *p != '\\', "escaping required");
                field[i] = strdup(s);
                require(field[i] != NULL, "allocation failed");
            }
            continue;
        }
        for (int i = 0; i < N; i++) require(field[i] != NULL, keys[i]);
        require(strspn(field[4], "0123456789") == strlen(field[4]), "non-numeric Size");
        if (rows++) fputc(',', array);
        const char *fmt = "{\"name\":\"%s\",\"section\":\"%s\",\"arch\":\"%s\","
                          "\"path\":\"%s\",\"bytes\":%s}";
        fprintf(array, fmt, field[0], field[1], field[2], field[3], field[4]);
        fprintf(stream, fmt, field[0], field[1], field[2], field[3], field[4]);
        fputc('\n', stream);
        for (int i = 0; i < N; i++) { free(field[i]); field[i] = NULL; }
    }
    require(rows == 68829 && !field[0], "incomplete package index");
    free(line);
    fputs("]\n", array);
    finish(in); finish(stream); finish(array);
}

static uint32_t state = 0x1a5e3d71;
static uint32_t draw(void) {
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return state;
}
static void telemetry(void) {
    FILE *logs = output("edge.log"), *events = output("readings.ndjson");
    char payload[4096];
    for (size_t i = 0; i < sizeof payload; i++) payload[i] = (char)('a' + draw() % 26);
    for (unsigned i = 0; i < 320000; i++) {
        unsigned host = draw()%10000, svc = draw()%64, ms = draw()%1000;
        unsigned len = draw()%98;
        if (i%53 == 0) len += 2048;
        /* Reversed and repeated candidates, long gaps, CRLF, no final LF. */
        if (i%11 == 0) fprintf(logs, "prior_ms=%03u ", ms);
        fprintf(logs, "%08u %s edge=%u svc-%02u route=/%.*s ms=%03u",
                i, ms >= 950 ? "ERROR" : "INFO", host, svc, (int)len, payload, ms);
        if (i%23 == 0) fputs(" retry svc-07 ms=922", logs);
        if (i != 319999) fputs(i%19 == 0 ? "\r\n" : "\n", logs);
        if (i < 90000) {
            fprintf(events, "{\"node\":%u,%s\"latency\":%u,\"route\":\"/%.*s\","
                    "\"cached\":%s,\"seq\":%u}\n", host, i%13 ? "" : " ", ms, (int)len,
                    payload, i%3 ? "true" : "false", i);
        }
    }
    finish(logs); finish(events);
}
int main(void) {
    packages();
    telemetry();
    return 0;
}
