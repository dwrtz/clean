#ifndef CLEAN_INTERNAL_H
#define CLEAN_INTERNAL_H
#include <stddef.h>
#include <stdio.h>
enum { MAX_DEFS=128, MAX_AUDITS=MAX_DEFS+8, NAME_LEN=64 };
struct audits {
    size_t count;
    char names[MAX_AUDITS][NAME_LEN+32];
};
_Noreturn void reject(const char *fmt, ...);
void expect(struct audits *audit, const char *name);
void translate(const char *src, size_t size, FILE *c, FILE *lean, FILE *trace, FILE *tokens, struct audits *audit);
void translate_loops(const char *src, size_t size, FILE *out, struct audits *audit);
int clean_map(int exact);
int clean_audio(const char *out);
#endif
