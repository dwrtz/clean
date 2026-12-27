#ifndef CLEAN_INTERNAL_H
#define CLEAN_INTERNAL_H
#include <stddef.h>
#include <stdio.h>
enum { MAX_DEFS=128, NAME_LEN=64 };
struct audits {
    size_t count;
    char names[MAX_DEFS][NAME_LEN+32];
};
_Noreturn void reject(const char *fmt, ...);
void expect(struct audits *audit, const char *name);
void translate(const char *src, FILE *c, FILE *lean, struct audits *audit);
int clean_map(int exact);
int clean_audio(const char *out);
#endif
