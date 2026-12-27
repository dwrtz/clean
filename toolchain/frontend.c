/* The checked language has no implicit signed arithmetic, preprocessor
   configuration, calls, memory access or control effects. The generated C
   and Lean consume the same typed expression tree. */
#include "internal.h"
#include "checked.h"
#include "arena.h"
#include <inttypes.h>
#include <limits.h>
#include <string.h>
_Static_assert(ULLONG_MAX == UINT64_MAX, "checked C requires 64-bit unsigned long long");

enum { NUM=512, ARG, MAX_DEPTH=64 };
_Static_assert(CL_WIDTH == NAME_LEN, "inconsistent identifier limits");
typedef struct {
    const unsigned char *p, *start;
    struct cl_names args;
    struct cl_arena tree;
} Parser;

static _Noreturn void bad(Parser *s, const char *why) {
    reject("checked C byte %zu: %s", (size_t)(s->p-s->start), why);
}
static unsigned peek(Parser *s) {
    while (cl_space(*s->p)) ++s->p;
    return *s->p;
}
static int take(Parser *s, unsigned ch) {
    if (peek(s)!=ch) return 0;
    ++s->p;
    return 1;
}
static void need(Parser *s, unsigned ch) {
    if (!take(s,ch)) bad(s,"missing punctuation");
}
static struct cl_name ident(Parser *s) {
    if (!cl_letter(peek(s))) bad(s,"expected lowercase identifier");
    struct cl_name out={0};
    uint32_t n=0;
    while (cl_letter(*s->p) || cl_digit(*s->p)) {
        if (!cl_put(&out,n,(char)*s->p)) bad(s,"identifier too long");
        ++n;
        ++s->p;
    }
    return out;
}
static void word(Parser *s, const char *str) {
    struct cl_name id=ident(s);
    if (strcmp(id.text,str)) bad(s,"expected uint64_t function with one return expression");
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
static uint32_t expr(Parser *,unsigned,unsigned);
static uint32_t atom(Parser *s,unsigned child) {
    if (take(s,'(')) {
        uint32_t v=expr(s,0,child);
        need(s,')');
        return v;
    }
    if (cl_digit(peek(s))) {
        if (*s->p=='0' && cl_digit(s->p[1])) bad(s,"octal is not supported");
        uint64_t value=0;
        do {
            unsigned d=*s->p++-'0';
            if (!cl_fits(value,d)) bad(s,"literal exceeds uint64_t");
            value=cl_push(value,d);
        } while (cl_digit(*s->p));
        if (strncmp((const char *)s->p,"ULL",3)) bad(s,"expected unsigned ULL suffix");
        s->p+=3;
        return node(s,(struct cl_record){.op=NUM,.value=value});
    }
    struct cl_name name=ident(s);
    for (unsigned i=0;i<s->args.used;++i) {
        if (!strcmp(name.text,parameter(s,i)))
            return node(s,(struct cl_record){.op=ARG,.value=i});
    }
    bad(s,"reference to unknown parameter");
}
static uint32_t expr(Parser *s,unsigned min,unsigned budget) {
    if (!budget) bad(s,"expression nesting limit");
    unsigned child=(unsigned)cl_fuel(budget);
    uint32_t v=atom(s,child);
    for (;;) {
        unsigned c=peek(s);
        if (!c) break;
        if ((c=='+' || c=='-') && s->p[1]==c) bad(s,"side effects are forbidden");
        unsigned op=(unsigned)cl_op(c,s->p[1]);
        unsigned precedence=(unsigned)cl_prec(op);
        unsigned right=(unsigned)cl_bind(precedence,min);
        if (!right) break;
        s->p+=op>=256 ? 2 : 1;
        uint32_t rhs=expr(s,right,child);
        if (condition(s,v) || condition(s,rhs)) bad(s,"comparisons may only guard a conditional");
        v=node(s,(struct cl_record){.op=(uint16_t)op,.condition=(uint8_t)cl_test(precedence),
                                    .arity=2,.x=v,.y=rhs});
    }
    if (min==0 && take(s,'?')) {
        if (!condition(s,v)) bad(s,"expected comparison before '?'");
        uint32_t yes=expr(s,0,child);
        need(s,':');
        uint32_t no=expr(s,0,child);
        if (condition(s,yes) || condition(s,no)) bad(s,"expected two uint64_t branches");
        return node(s,(struct cl_record){.op='?',.arity=3,.x=v,.y=yes,.z=no});
    }
    return v;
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

/* One traversal drives all three streams. Phase zero opens a node, then
   each completed child triggers its separator or closing parenthesis. */
struct outputs { FILE *c, *lean, *trace; };
static void visit_node(void *ctx,const struct cl_record *n,uint32_t phase) {
    struct outputs *out=ctx;
    if (!phase) trace_node(out->trace,n);
    emit(out->c,n,phase,0);
    emit(out->lean,n,phase,1);
}

void translate(const char *src,FILE *c,FILE *lean,FILE *trace,struct audits *audit) {
    static const char header[]="#include <stdint.h>\n";
    if (strncmp(src,header,sizeof header-1)) reject("expected only #include <stdint.h> on the first line");
    Parser s={.start=(const unsigned char *)src};
    struct outputs out={c,lean,trace};
    s.p=s.start+sizeof header-1;
    fputs(header,c);
    fputs("import Lean\nset_option maxHeartbeats 4000000\n\n",lean);
    while (peek(&s)) {
        char spec[NAME_LEN+16];
        word(&s,"uint64_t");
        struct cl_name fn=ident(&s);
        const char *name=fn.text;
        if (strncmp(name,"cl_",3)) bad(&s,"function names must start with cl_");
        snprintf(spec,sizeof spec,"%s_spec",name);
        if (audit->count==MAX_DEFS) bad(&s,"function limit");
        expect(audit,spec);
        s.args.used=0;
        cl_reset(&s.tree);
        need(&s,'(');
        fprintf(c,"uint64_t %s(",name);
        fprintf(lean,"def %s ",name);
        do {
            word(&s,"uint64_t");
            struct cl_name id=ident(&s);
            if (id.text[0]=='_' && id.text[1]=='_') bad(&s,"reserved parameter");
            unsigned index=s.args.used;
            for (unsigned i=0;i<index;++i)
                if (!strcmp(id.text,parameter(&s,i))) bad(&s,"duplicate argument");
            if (!cl_define(&s.args,id)) bad(&s,"too many arguments");
            fprintf(c,"%suint64_t v%u",index?", ":"",index);
            fprintf(lean,"(v%u : UInt64) ",index);
        } while (take(&s,','));
        need(&s,')');
        need(&s,'{');
        word(&s,"return");
        uint32_t body=expr(&s,0,MAX_DEPTH+1);
        if (condition(&s,body)) bad(&s,"expected uint64_t result");
        need(&s,';');
        need(&s,'}');
        fprintf(trace,"fn %s %" PRIu32 "\n",name,s.args.used);
        for (unsigned j=0;j<s.args.used;++j) fprintf(trace,"param %s\n",parameter(&s,j));
        fputs(") { return ",c);
        fputs(": UInt64 := ",lean);
        if (!cl_walk(&s.tree,body,CL_CAPACITY,visit_node,&out)) bad(&s,"invalid expression tree");
        fputs("; }\n",c);
        fputs("\n\n",lean);
    }
    if (!audit->count) reject("empty checked source");
}
