/* Bounded parser for stateful procedures. Expressions are built bottom-up
   in the checked arena. One walk emits both the canonical C and Lean term. */
#include "internal.h"
#include "arena.h"
#include "checked.h"
#include "cursor.h"
#include <inttypes.h>
#include <string.h>

enum { MAX_FIELDS=64, MAX_PROCS=32, MAX_STMTS=128, MAX_DEPTH=32 };
typedef struct cl_name Name;
typedef struct cl_cursor Cursor;
typedef struct cl_record Node;

struct parser {
    Cursor cursor;
    FILE *lean, *c;
    Name fields[MAX_FIELDS], functions[MAX_PROCS];
    unsigned scalars, nfields, nfunctions, statements;
    struct cl_arena arena;
};

static _Noreturn void bad(const struct parser *p,const char *why) {
    reject("procedure C byte %zu: %s",p->cursor.pos,why);
}
static void advance(struct parser *p) {
    if (!cl_advance(&p->cursor,1)) bad(p,"input exhausted");
}
static unsigned peek(struct parser *p) {
    Cursor *cur=&p->cursor;
    while (cl_space(cl_read(cur,0))) advance(p);
    unsigned ch=cl_read(cur,0);
    if (!ch && cur->pos<cur->size) bad(p,"embedded NUL");
    return ch;
}
static int follows(unsigned ch) {
    return cl_letter(ch) || cl_digit(ch);
}
static int take(struct parser *p,const char *token) {
    peek(p);
    Cursor end=p->cursor;
    if (!cl_match(&end,token,strlen(token))) return 0;
    if (cl_letter((unsigned char)*token) && follows(cl_read(&end,0))) return 0;
    p->cursor=end;
    return 1;
}
static void need(struct parser *p,const char *token) {
    if (!take(p,token)) reject("procedure C byte %zu: expected '%s'",p->cursor.pos,token);
}
static Name identifier(struct parser *p) {
    static const char *const reserved[]={
        "uint64_t","auto","break","case","char","const","continue","default",
        "do","double","else","enum","extern","float","for","goto","if","inline",
        "int","long","register","restrict","return","short","signed","sizeof",
        "static","struct","switch","typedef","union","unsigned","void","volatile","while"
    };
    Name id={0};
    unsigned ch=peek(p);
    if (ch<'a' || ch>'z') bad(p,"expected lowercase identifier");
    for (unsigned i=0;follows(ch);++i) {
        if (!cl_put(&id,i,(char)ch)) bad(p,"identifier too long");
        advance(p);
        ch=cl_read(&p->cursor,0);
    }
    for (size_t i=0;i<sizeof reserved/sizeof *reserved;++i)
        if (!strcmp(id.text,reserved[i])) bad(p,"reserved identifier");
    return id;
}
static unsigned lookup(const Name *names,unsigned count,Name id) {
    for (unsigned i=0;i<count;++i)
        if (!strcmp(names[i].text,id.text)) return i;
    return count;
}
static unsigned field(struct parser *p) {
    need(p,"s");
    need(p,"->");
    unsigned i=lookup(p->fields,p->nfields,identifier(p));
    if (i>=p->nfields) bad(p,"unknown state field");
    return i;
}
static uint64_t literal(struct parser *p) {
    Cursor *cur=&p->cursor;
    unsigned ch=peek(p);
    if (ch=='0' && cl_digit(cl_read(cur,1))) bad(p,"leading zero");
    uint64_t value=0;
    do {
        if (!cl_fits(value,ch-'0')) bad(p,"literal exceeds uint64_t");
        value=cl_push(value,ch-'0');
        advance(p);
        ch=cl_read(cur,0);
    } while (cl_digit(ch));
    if (!cl_match(cur,"ULL",3) || follows(cl_read(cur,0))) bad(p,"expected ULL suffix");
    return value;
}

/* Longer comparisons go first so each punctuation token is indivisible. */
enum { LIT, FIELD, GET, ADD, SUB, MUL, BAND, BOR, BXOR, LE, GE, EQ, NE, LT, GT };
static const struct { const char *c, *lean; } operators[]={
    {"","lit"},{"","field"},{"","get"},{"+","add"},{"-","sub"},{"*","mul"},
    {"&","band"},{"|","bor"},{"^","bxor"},{"<=","le"},{">=","ge"},
    {"==","eq"},{"!=","ne"},{"<","lt"},{">","gt"}
};
static uint16_t operator_id(struct parser *p,int guard) {
    for (uint16_t i=guard?LE:ADD;i<=(guard?GT:BXOR);++i)
        if (take(p,operators[i].c)) return i;
    bad(p,guard?"expected comparison":"expected binary arithmetic operator");
}
static uint32_t store(struct parser *p,Node n) {
    uint32_t id=cl_store(&p->arena,n);
    if (id>=CL_CAPACITY) bad(p,"expression exceeds arena limit");
    return id;
}
static uint32_t parse_expr(struct parser *p,unsigned depth) {
    if (depth>MAX_DEPTH) bad(p,"expression nesting limit");
    unsigned child=depth+1;
    Node n={0};
    if (cl_digit(peek(p))) {
        n.op=LIT;
        n.value=literal(p);
    } else if (take(p,"(")) {
        n.arity=2;
        n.x=parse_expr(p,child);
        n.op=operator_id(p,0);
        n.y=parse_expr(p,child);
        need(p,")");
    } else {
        n.value=field(p);
        n.op=FIELD;
        if (n.value>=p->scalars) {
            n.op=GET;
            n.arity=1;
            need(p,"[");
            n.x=parse_expr(p,child);
            need(p,"]");
        }
    }
    return store(p,n);
}

static void render(void *ctx,const Node *n,unsigned phase) {
    struct parser *p=ctx;
    FILE *c=p->c, *out=p->lean;
    unsigned op=n->op;
    if (op>GT) bad(p,"invalid procedure operator");
    if (n->op==LIT) {
        fprintf(c,"%" PRIu64 "ULL",n->value);
        fprintf(out,"(.lit %" PRIu64 ")",n->value);
    } else if (n->op==FIELD || n->op==GET) {
        if (!phase) {
            if (n->value>=p->nfields) bad(p,"invalid procedure field index");
            const char *name=p->fields[n->value].text;
            fprintf(c,"s->%s%s",name,n->arity?"[":"");
            fprintf(out,"(.%s \"%s\"%s",operators[n->op].lean,name,n->arity?" ":")");
        } else {
            fputc(']',c);
            fputc(')',out);
        }
    } else {
        int guard=n->op>=LE;
        if (phase==0) {
            if (!guard) fputc('(',c);
            fprintf(out,guard?"⟨.%s, ":"(.bin .%s ",operators[n->op].lean);
        } else if (phase==1) {
            fprintf(c," %s ",operators[n->op].c);
            fputs(guard?", ":" ",out);
        } else {
            if (!guard) fputc(')',c);
            fputs(guard?"⟩":")",out);
        }
    }
}
static void expression(struct parser *p,int guard) {
    cl_reset(&p->arena);
    uint32_t root=parse_expr(p,0);
    if (guard) {
        Node n={.x=root,.arity=2};
        n.op=operator_id(p,1);
        n.y=parse_expr(p,0);
        root=store(p,n);
    }
    if (!cl_walk(&p->arena,root,p->arena.used,render,p)) bad(p,"invalid expression tree");
}

static void indent(FILE *c,unsigned depth) {
    for (unsigned i=0;i<depth;++i) fputs("    ",c);
}
static void block(struct parser *p,unsigned depth) {
    if (depth>MAX_DEPTH) bad(p,"block nesting limit");
    unsigned child=depth+1;
    need(p,"{");
    fputs("{\n",p->c);
    unsigned count=0;
    while (!take(p,"}")) {
        if (p->statements>=MAX_STMTS) bad(p,"statement limit");
        ++p->statements;
        ++count;
        indent(p->c,depth);
        fputs("(.seq ",p->lean);
        int loop=take(p,"while");
        if (loop || take(p,"if")) {
            need(p,"(");
            fputs(loop?"while (":"if (",p->c);
            fputs(loop?"(.loop ":"(.branch ",p->lean);
            expression(p,1);
            need(p,")");
            fputs(") ",p->c);
            fputc(' ',p->lean);
            block(p,child);
            if (!loop) {
                need(p,"else");
                fputs(" else ",p->c);
                fputc(' ',p->lean);
                block(p,child);
            }
        } else if (peek(p)=='s') {
            unsigned i=field(p);
            const char *name=p->fields[i].text;
            fprintf(p->c,"s->%s",name);
            fprintf(p->lean,"(.%s \"%s\" ",i<p->scalars?"assign":"store",name);
            if (i>=p->scalars) {
                need(p,"[");
                fputc('[',p->c);
                expression(p,0);
                need(p,"]");
                fputc(']',p->c);
                fputc(' ',p->lean);
            }
            need(p,"=");
            fputs(" = ",p->c);
            expression(p,0);
            need(p,";");
            fputc(';',p->c);
        } else {
            Name id=identifier(p);
            if (lookup(p->functions,p->nfunctions,id)==p->nfunctions)
                bad(p,"expected a call to an earlier procedure");
            need(p,"(");
            need(p,"s");
            need(p,")");
            need(p,";");
            fprintf(p->c,"%s(s);",id.text);
            fprintf(p->lean,"(.call \"%s\"",id.text);
        }
        fputc('\n',p->c);
        fputs(") ",p->lean);
    }
    indent(p->c,depth-1);
    fputc('}',p->c);
    fputs(".skip",p->lean);
    for (unsigned i=0;i<count;++i) fputc(')',p->lean);
}

static void names(FILE *out,const Name *ids,unsigned count) {
    fputc('[',out);
    for (unsigned i=0;i<count;++i) fprintf(out,"%s\"%s\"",i?",":"",ids[i].text);
    fputs("],",out);
}
static void state_decl(struct parser *p) {
    need(p,"struct");
    need(p,"cl_state");
    need(p,"{");
    fputs("\nstruct cl_state {\n",p->c);
    while (!take(p,"}")) {
        if (p->nfields>=MAX_FIELDS) bad(p,"field limit");
        need(p,"uint64_t");
        int pointer=take(p,"*");
        if (!pointer && p->nfields>p->scalars) bad(p,"scalars must precede buffers");
        Name id=identifier(p);
        if (lookup(p->fields,p->nfields,id)<p->nfields) bad(p,"duplicate state field");
        need(p,";");
        fprintf(p->c,"    uint64_t %s%s;\n",pointer?"*":"",id.text);
        p->fields[p->nfields++]=id;
        if (!pointer) ++p->scalars;
    }
    if (!p->nfields) bad(p,"empty state");
    need(p,";");
    fputs("};\n",p->c);
    fputs("⟨",p->lean);
    names(p->lean,p->fields,p->scalars);
    names(p->lean,p->fields+p->scalars,p->nfields-p->scalars);
    fputc('[',p->lean);
}
void translate_proc(const char *src,size_t size,FILE *lean,FILE *c,struct audits *audit) {
    static const char header[]="#include <stdint.h>\n";
    if (size>16384) reject("procedure C exceeds 16 KiB");
    struct parser p={.cursor={(const unsigned char *)src,size,0},.lean=lean,.c=c};
    if (!cl_match(&p.cursor,header,sizeof header-1)) bad(&p,"expected #include <stdint.h> on the first line");
    fputs(header,c);
    state_decl(&p);
    while (peek(&p)) {
        if (p.nfunctions>=MAX_PROCS) bad(&p,"procedure limit");
        need(&p,"static");
        need(&p,"inline");
        need(&p,"void");
        Name id=identifier(&p);
        if (strncmp(id.text,"cl_",3) || !id.text[3] || !strcmp(id.text,"cl_state"))
            bad(&p,"expected cl_ procedure name");
        if (lookup(p.functions,p.nfunctions,id)<p.nfunctions) bad(&p,"duplicate procedure");
        need(&p,"(");
        need(&p,"struct");
        need(&p,"cl_state");
        need(&p,"*");
        need(&p,"s");
        need(&p,")");
        fprintf(c,"\nstatic inline void %s(struct cl_state *s) ",id.text);
        fprintf(lean,"%s⟨\"%s\", ",p.nfunctions?",\n ":"",id.text);
        p.statements=0;
        block(&p,1);
        fputc('\n',c);
        fputs("⟩",lean);
        p.functions[p.nfunctions++]=id;
        char spec[CL_WIDTH+sizeof "_spec"];
        snprintf(spec,sizeof spec,"%s_spec",id.text);
        expect(audit,spec);
    }
    if (!p.nfunctions) bad(&p,"empty procedure list");
    fputs("]⟩",lean);
}
