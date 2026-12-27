/* The checked language has no implicit signed arithmetic, preprocessor
   configuration, calls, memory access or control effects. The generated C
   and Lean consume the same typed expression tree. */
#include "internal.h"
#include "checked.h"
#include "arena.h"
#include "cursor.h"
#include <inttypes.h>
#include <limits.h>
#include <string.h>
_Static_assert(ULLONG_MAX == UINT64_MAX, "checked C requires 64-bit unsigned long long");

enum { NUM=512, ARG };
_Static_assert(CL_WIDTH == NAME_LEN, "inconsistent identifier limits");
typedef struct {
    struct cl_cursor in;
    FILE *tokens;
    struct cl_names args;
    struct cl_arena tree;
} Parser;

static _Noreturn void bad(Parser *s, const char *why) {
    reject("checked C byte %zu: %s", s->in.pos, why);
}
static const char *parameter(Parser *s,uint32_t i) {
    const char *name=cl_lookup(&s->args,i);
    if (!name) bad(s,"invalid parameter index");
    return name;
}
/* Append parents only after all children have been stored. No parser call
   retains a pointer to a partially constructed record. */
static uint32_t node(Parser *s,struct cl_record n) {
    uint32_t i=cl_store(&s->tree,n);
    if (i==CL_CAPACITY) bad(s,"too many expression nodes");
    return i;
}
static uint32_t condition(Parser *s,uint32_t i) {
    const struct cl_record *n=cl_get(&s->tree,i);
    if (!n) bad(s,"invalid expression reference");
    return n->condition;
}
static void operator_text(FILE *out,uint64_t op,int lean) {
    if (!cl_prec(op)) reject("unknown operator");
    uint64_t bytes=cl_spelling(op,lean);
    fputc(' ',out);
    do {
        fputc((unsigned char)bytes,out);
        bytes>>=8;
    } while (bytes);
    fputc(' ',out);
}
static void emit(FILE *out,const struct cl_record *n,uint32_t phase,int lean) {
    if (n->op==NUM) {
        if (lean) fprintf(out,"(%" PRIu64 " : UInt64)",n->value);
        else fprintf(out,"%" PRIu64 "ULL",n->value);
    } else if (n->op==ARG) {
        fprintf(out,"v%" PRIu64,n->value);
    } else if (!phase) {
        fputs(lean && n->op=='?' ? "(if " : "(",out);
    } else if (phase==n->arity) {
        fputc(')',out);
    } else if (n->op!='?') {
        operator_text(out,n->op,lean);
    } else if (phase==1) {
        fputs(lean?" then ":" ? ",out);
    } else {
        fputs(lean?" else ":" : ",out);
    }
}

/* An independent serialization of the actual parsed tree. The checker reads
   the original source again. It treats these bytes as data, never as Lean. */
static void trace_node(FILE *out,const struct cl_record *n) {
    if (n->op==NUM) {
        fprintf(out,"lit %" PRIu64 "\n",n->value);
    } else if (n->op==ARG) {
        fprintf(out,"arg %" PRIu64 "\n",n->value);
    } else {
        fprintf(out,"op %u %u\n",(unsigned)n->op,(unsigned)n->condition);
    }
}

/* Constructors are fixed vocabulary. Lean checks this proposed program
   against its own parse of the source and both serialized targets. */
static const char *term_op(uint16_t op) {
    switch (op) {
        case '|': return ".bor";
        case '^': return ".bxor";
        case '&': return ".band";
        case 317: return ".eq";
        case 289: return ".ne";
        case '<': return ".lt";
        case '>': return ".gt";
        case 316: return ".le";
        case 318: return ".ge";
        case '+': return ".add";
        case '-': return ".sub";
        case '*': return ".mul";
        default: reject("unknown certificate operator");
    }
}
static void term_node(FILE *out,const struct cl_record *n,uint32_t phase) {
    if (n->op==NUM || n->op==ARG) {
        fprintf(out,"(.%s %" PRIu64 ")",n->op==NUM?"lit":"arg",n->value);
    } else if (!phase) {
        if (n->op=='?') fputs("(.ite ",out);
        else fprintf(out,"(.bin %s ",term_op(n->op));
    } else {
        fputc(phase==n->arity?')':' ',out);
    }
}

/* One traversal drives all four streams. Phase zero opens a node, then
   each completed child triggers its separator or closing parenthesis. */
struct outputs {
    FILE *c, *lean, *trace, *term;
    struct audits *audit;
};
static void visit_node(void *ctx,const struct cl_record *n,uint32_t phase) {
    struct outputs *out=ctx;
    if (!phase) trace_node(out->trace,n);
    if (out->term) term_node(out->term,n,phase);
    emit(out->c,n,phase,0);
    emit(out->lean,n,phase,1);
}

/* One byte per input byte. A dot continues the previous token. */
static void mark(FILE *tokens,size_t count,int tag) {
    if (!tokens) return;
    for (size_t i=0;i<count;++i) fputc(i ? '.' : tag,tokens);
}

static uint32_t argument(Parser *s,struct cl_name name) {
    for (unsigned i=0;i<s->args.used;++i)
        if (!strcmp(name.text,parameter(s,i)))
            return node(s,(struct cl_record){.op=ARG,.value=i});
    bad(s,"reference to unknown parameter");
}

static void preamble(struct outputs *out,const char *header) {
    fputs(header,out->c);
    fputs("import Lean\nset_option maxHeartbeats 4000000\n\n",out->lean);
}

static void begin_function(Parser *s,struct outputs *out,struct audits *audit,const char *name) {
    char spec[NAME_LEN+16];
    if (strncmp(name,"cl_",3)) bad(s,"function names must start with cl_");
    snprintf(spec,sizeof spec,"%s_spec",name);
    if (audit->count==MAX_DEFS) bad(s,"function limit");
    expect(audit,spec);
    s->args.used=0;
    cl_reset(&s->tree);
    fprintf(out->c,"uint64_t %s(",name);
    fprintf(out->lean,"def %s ",name);
}

static void declare(Parser *s,struct outputs *out,struct cl_name id) {
    if (id.text[0]=='_' && id.text[1]=='_') bad(s,"reserved parameter");
    unsigned index=s->args.used;
    for (unsigned i=0;i<index;++i)
        if (!strcmp(id.text,parameter(s,i))) bad(s,"duplicate argument");
    if (!cl_define(&s->args,id)) bad(s,"too many arguments");
    fprintf(out->c,"%suint64_t v%u",index?", ":"",index);
    fprintf(out->lean,"(v%u : UInt64) ",index);
}

static void end_function(Parser *s,struct outputs *out,const char *name,uint32_t body) {
    size_t index=out->audit->count-1;
    out->audit->arity[index]=s->args.used;
    if (out->term) {
        /* All quoted strings are restricted to ASCII identifier bytes. */
        fprintf(out->term,"%s⟨\"%s\", [",index?",\n ":"",name);
        for (unsigned j=0;j<s->args.used;++j)
            fprintf(out->term,"%s\"%s\"",j?", ":"",parameter(s,j));
        fputs("], ",out->term);
    }
    fprintf(out->trace,"fn %s %" PRIu32 "\n",name,s->args.used);
    for (unsigned j=0;j<s->args.used;++j) fprintf(out->trace,"param %s\n",parameter(s,j));
    fputs(") { return ",out->c);
    fputs(": UInt64 := ",out->lean);
    if (!cl_walk(&s->tree,body,CL_CAPACITY,visit_node,out)) bad(s,"invalid expression tree");
    if (out->term) fputs("⟩",out->term);
    fputs("; }\n",out->c);
    fputs("\n\n",out->lean);
}

#include "parser.h"

void translate_full(const char *src,size_t size,FILE *c,FILE *lean,FILE *trace,
                    FILE *tokens,FILE *term,struct audits *audit) {
    Parser s={.in={(const unsigned char *)src,size,0},.tokens=tokens};
    struct outputs out={c,lean,trace,term,audit};
    if (term) fputc('[',term);
    program(&s,&out,audit);
    if (term) fputc(']',term);
}

void translate(const char *src,size_t size,FILE *c,FILE *lean,FILE *trace,FILE *tokens,struct audits *audit) {
    translate_full(src,size,c,lean,trace,tokens,NULL,audit);
}
