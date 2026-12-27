#ifndef CLEAN_INTERNAL_H
#define CLEAN_INTERNAL_H
#include <stddef.h>
#include <stdio.h>
enum { MAX_DEFS=128, MAX_AUDITS=MAX_DEFS+10, NAME_LEN=64 };
struct audits {
    size_t count;
    char names[MAX_AUDITS][NAME_LEN+32];
    unsigned arity[MAX_AUDITS];
};
_Noreturn void reject(const char *fmt, ...);
const char *tool(const char *name,const char *fallback);
void run(const char *input,const char *output,const char *const argv[]);
void clean_bootstrap(void);
void require_equal(const char *left,const char *right);
void copy_file(const char *input,const char *output);
void expect(struct audits *audit, const char *name);
void translate(const char *src, size_t size, FILE *c, FILE *lean, FILE *trace, FILE *tokens, struct audits *audit);
void translate_full(const char *src, size_t size, FILE *c, FILE *lean, FILE *trace, FILE *tokens, FILE *term, struct audits *audit);
void translate_loops(const char *src, size_t size, FILE *out, FILE *c, struct audits *audit);
int clean_map(int exact);
int clean_audio(const char *out);
#endif
