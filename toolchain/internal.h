#ifndef CLEAN_INTERNAL_H
#define CLEAN_INTERNAL_H
#include <stddef.h>
#include <stdio.h>
enum { MAX_DEFS=128, MAX_AUDITS=512, NAME_LEN=64 };
struct audits {
    size_t count;
    char names[MAX_AUDITS][NAME_LEN+32];
    unsigned arity[MAX_AUDITS];
};
_Noreturn void reject(const char *fmt, ...);
const char *tool(const char *name,const char *fallback);
const char *backend(void);
int is_ftlc(void);
void run(const char *input,const char *output,const char *const argv[]);
void clean_bootstrap(int machine);
void compile_leaf(const char *src,const char *obj);
void require_equal(const char *left,const char *right);
void copy_file(const char *input,const char *output);
void expect(struct audits *audit, const char *name);
void translate(const char *src, size_t size, FILE *c, FILE *lean, FILE *trace, FILE *tokens, FILE *term, struct audits *audit);
void translate_proc(const char *src,size_t size,FILE *lean,FILE *c,struct audits *audit);
void translate_loops(const char *src, size_t size, FILE *out, FILE *c, struct audits *audit);
int numeric_unit(const char *src);
char *read_text(const char *path);
void checker_path(void);
void host_flow(FILE *out,const char *name,const char *file);
void quote_literal(FILE *f,const char *name,const char *s);
void quote_header(FILE *f,const char *name,const char *text);
void audit_log(const char *file,const char *log,const struct audits *a);
void machine_check(const char *dir);
void machine_unit(const char *dir,int linked);
void machine_simd(const char *dir,const char *spec);
void prepare_proc(const char *dir,const char *symbol);
void procedure_bytes(FILE *sink,const char *dir,const char *symbol,const char *linked);
void prepare_copy(const char *dir,const char *spec);
void machine_copy(const char *dir,int linked);
void build_unit(const char *dir,const char *module,const char *src,const char *proof);
void bind_expressions(const char *config,FILE *out);
void project_input(const char *s);
void verify_project(const char *project,const char *out);
void bind_file(const char *root,const char *config,const char *out);
#endif
