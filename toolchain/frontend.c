/* The checked language has no implicit signed arithmetic, preprocessor
   configuration, calls, memory access or control effects. The generated C
   and Lean consume the same typed expression tree. */
#include "internal.h"
#include "checked.h"
#include <inttypes.h>
#include <limits.h>
#include <string.h>
_Static_assert(ULLONG_MAX == UINT64_MAX, "checked C requires 64-bit unsigned long long");

enum { NUM=512, ARG, MAX_ARGS=16, MAX_NODES=512, MAX_DEPTH=64 };
typedef struct node {
    unsigned op;
    int condition;
    uint64_t value;
    struct node *x, *y, *z;
} Node;
typedef struct {
    const unsigned char *p, *start;
    char args[MAX_ARGS][NAME_LEN];
    unsigned nargs, used;
    Node nodes[MAX_NODES];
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
static void ident(Parser *s, char *out) {
    if (!cl_letter(peek(s))) bad(s,"expected lowercase identifier");
    size_t n=0;
    while (cl_letter(*s->p) || cl_digit(*s->p)) {
        if (!cl_room(n,2,NAME_LEN)) bad(s,"identifier too long");
        out[n++]=(char)*s->p++;
    }
    out[n]=0;
}
static void word(Parser *s, const char *str) {
    char id[NAME_LEN];
    ident(s,id);
    if (strcmp(id,str)) bad(s,"expected uint64_t function with one return expression");
}
static Node *node(Parser *s,unsigned op) {
    if (!cl_room(s->used,1,MAX_NODES)) bad(s,"too many expression nodes");
    Node *n=&s->nodes[s->used++];
    *n=(Node){.op=op};
    return n;
}
static Node *expr(Parser *,unsigned,unsigned);
static Node *atom(Parser *s,unsigned depth) {
    if (take(s,'(')) {
        Node *v=expr(s,0,depth+1);
        need(s,')');
        return v;
    }
    if (cl_digit(peek(s))) {
        if (*s->p=='0' && cl_digit(s->p[1])) bad(s,"octal is not supported");
        Node *v=node(s,NUM);
        do {
            unsigned d=*s->p++-'0';
            if (!cl_fits(v->value,d)) bad(s,"literal exceeds uint64_t");
            v->value=cl_push(v->value,d);
        } while (cl_digit(*s->p));
        if (strncmp((const char *)s->p,"ULL",3)) bad(s,"expected unsigned ULL suffix");
        s->p+=3;
        return v;
    }
    char name[NAME_LEN];
    ident(s,name);
    for (unsigned i=0;i<s->nargs;++i) {
        if (!strcmp(name,s->args[i])) {
            Node *v=node(s,ARG);
            v->value=i;
            return v;
        }
    }
    bad(s,"reference to unknown parameter");
}
static Node *expr(Parser *s,unsigned min,unsigned depth) {
    if (depth>MAX_DEPTH) bad(s,"expression nesting limit");
    Node *v=atom(s,depth);
    for (;;) {
        unsigned c=peek(s);
        if (!c) break;
        if ((c=='+' || c=='-') && s->p[1]==c) bad(s,"side effects are forbidden");
        unsigned op=(unsigned)cl_op(c,s->p[1]);
        unsigned precedence=(unsigned)cl_prec(op);
        unsigned right=(unsigned)cl_bind(precedence,min);
        if (!right) break;
        s->p+=op>=256 ? 2 : 1;
        Node *b=node(s,op);
        b->condition=(int)cl_test(precedence);
        b->x=v;
        b->y=expr(s,right,depth+1);
        if (v->condition || b->y->condition) bad(s,"comparisons may only guard a conditional");
        v=b;
    }
    if (min==0 && take(s,'?')) {
        if (!v->condition) bad(s,"expected comparison before '?'");
        Node *b=node(s,'?');
        b->x=v;
        b->y=expr(s,0,depth+1);
        need(s,':');
        b->z=expr(s,0,depth+1);
        if (b->y->condition || b->z->condition) bad(s,"expected two uint64_t branches");
        return b;
    }
    return v;
}
static void operator_text(FILE *out,unsigned op,int lean) {
    if (!cl_prec(op)) reject("unknown operator");
    uint64_t bytes=cl_spelling(op,lean);
    fputc(' ',out);
    do {
        fputc((unsigned char)bytes,out);
        bytes>>=8;
    } while (bytes);
    fputc(' ',out);
}
static void emit(FILE *out,Node *n,int lean) {
    if (n->op==NUM) {
        if (lean) fprintf(out,"(%" PRIu64 " : UInt64)",n->value);
        else fprintf(out,"%" PRIu64 "ULL",n->value);
    } else if (n->op==ARG) {
        fprintf(out,"v%" PRIu64,n->value);
    } else {
        fputs(lean && n->op=='?' ? "(if " : "(",out);
        emit(out,n->x,lean);
        if (n->op=='?') {
            fputs(lean?" then ":" ? ",out);
            emit(out,n->y,lean);
            fputs(lean?" else ":" : ",out);
            emit(out,n->z,lean);
        } else {
            operator_text(out,n->op,lean);
            emit(out,n->y,lean);
        }
        fputc(')',out);
    }
}

/* An independent serialization of the actual parsed tree. The checker reads
   the original source again. It treats these bytes as data, never as Lean. */
static void trace_node(FILE *out, const Node *n) {
    if (n->op==NUM) {
        fprintf(out,"lit %" PRIu64 "\n",n->value);
    } else if (n->op==ARG) {
        fprintf(out,"arg %" PRIu64 "\n",n->value);
    } else {
        fprintf(out,"op %u %d\n",n->op,n->condition);
        trace_node(out,n->x);
        trace_node(out,n->y);
        if (n->op=='?') trace_node(out,n->z);
    }
}

void translate(const char *src,FILE *c,FILE *lean,FILE *trace,struct audits *audit) {
    static const char header[]="#include <stdint.h>\n";
    if (strncmp(src,header,sizeof header-1)) reject("expected only #include <stdint.h> on the first line");
    Parser s={.start=(const unsigned char *)src};
    s.p=s.start+sizeof header-1;
    fputs(header,c);
    fputs("import Lean\nset_option maxHeartbeats 4000000\n\n",lean);
    while (peek(&s)) {
        char name[NAME_LEN],spec[NAME_LEN+16];
        word(&s,"uint64_t");
        ident(&s,name);
        if (strncmp(name,"cl_",3)) bad(&s,"function names must start with cl_");
        snprintf(spec,sizeof spec,"%s_spec",name);
        if (audit->count==MAX_DEFS) bad(&s,"function limit");
        expect(audit,spec);
        s.nargs=s.used=0;
        need(&s,'(');
        fprintf(c,"uint64_t %s(",name);
        fprintf(lean,"def %s ",name);
        do {
            if (s.nargs==MAX_ARGS) bad(&s,"too many arguments");
            word(&s,"uint64_t");
            char *id=s.args[s.nargs];
            ident(&s,id);
            if (id[0]=='_' && id[1]=='_') bad(&s,"reserved parameter");
            for (unsigned i=0;i<s.nargs;++i)
                if (!strcmp(id,s.args[i])) bad(&s,"duplicate argument");
            fprintf(c,"%suint64_t v%u",s.nargs?", ":"",s.nargs);
            fprintf(lean,"(v%u : UInt64) ",s.nargs++);
        } while (take(&s,','));
        need(&s,')');
        need(&s,'{');
        word(&s,"return");
        Node *body=expr(&s,0,0);
        if (body->condition) bad(&s,"expected uint64_t result");
        need(&s,';');
        need(&s,'}');
        fprintf(trace,"fn %s %u\n",name,s.nargs);
        for (unsigned j=0;j<s.nargs;++j) fprintf(trace,"param %s\n",s.args[j]);
        trace_node(trace,body);
        fputs(") { return ",c);
        emit(c,body,0);
        fputs("; }\n",c);
        fputs(": UInt64 := ",lean);
        emit(lean,body,1);
        fputs("\n\n",lean);
    }
    if (!audit->count) reject("empty checked source");
}
