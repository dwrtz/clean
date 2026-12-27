/* Checked, single-loop buffer kernels. One parse produces both the C
   header and a typed Lean term. Lean independently checks the source,
   exact output bytes and loop obligations before the header is released. */
#include "internal.h"
#include "checked.h"
#include "cursor.h"
#include "arena.h"
#include <inttypes.h>
#include <string.h>

enum { MAX_KERNELS=32, MAX_COPIES=16 };
typedef struct cl_cursor Cursor;
typedef struct cl_name Name;

/* Zero is reserved for the runtime stride. Constant factors are positive. */
typedef uint32_t Factor;
struct span {
    Name name;
    Factor step;
    uint32_t width;
    int writable;
};
struct access {
    unsigned buf;
    Factor step;
    uint32_t lane;
};
struct copy {
    struct access dst, src;
    int fill;
};
struct element {
    const char *c, *lean;
};
struct kernel {
    Name name, count, stride, index;
    const struct element *type;
    uint32_t limit, stride_limit;
    unsigned nspans, ncopies;
    struct span spans[CL_ARGS];
    struct copy body[MAX_COPIES];
};

static _Noreturn void bad(const Cursor *p,const char *why) {
    reject("loop C byte %zu: %s",p->pos,why);
}
static unsigned peek(Cursor *p) {
    unsigned ch=cl_read(p,0);
    while (cl_space(ch)) {
        if (!cl_advance(p,1)) bad(p,"input exhausted");
        ch=cl_read(p,0);
    }
    if (!ch && p->pos<p->size) bad(p,"embedded NUL");
    return ch;
}
static int name_byte(unsigned ch) {
    return cl_letter(ch) || cl_digit(ch);
}
static int take(Cursor *p,const char *token) {
    peek(p);
    Cursor end=*p;
    if (!cl_match(&end,token,strlen(token))) return 0;
    /* A keyword or formal name must consume the entire identifier. */
    if (name_byte((unsigned char)*token) && name_byte(cl_read(&end,0))) return 0;
    *p=end;
    return 1;
}
static void need(Cursor *p,const char *token) {
    if (!take(p,token)) reject("loop C byte %zu: expected '%s'",p->pos,token);
}

static Name identifier(Cursor *p) {
    static const char *const reserved[]={
        "uint32_t","uint64_t","auto","break","case","char","const","continue",
        "default","do","double","else","enum","extern","float","for","goto",
        "if","inline","int","long","register","restrict","return","short",
        "signed","sizeof","static","struct","switch","typedef","union",
        "unsigned","void","volatile","while"
    };
    Name id={0};
    if (!cl_letter(peek(p))) bad(p,"expected lowercase identifier");
    uint32_t n=0;
    do {
        if (!cl_put(&id,n,(char)cl_read(p,0))) bad(p,"identifier too long");
        if (!cl_advance(p,1)) bad(p,"input exhausted");
        ++n;
    } while (name_byte(cl_read(p,0)));
    if (id.text[0]=='_' && id.text[1]=='_') bad(p,"reserved identifier");
    for (size_t i=0;i<sizeof reserved/sizeof *reserved;++i)
        if (!strcmp(id.text,reserved[i])) bad(p,"reserved identifier");
    return id;
}
static unsigned lookup(const struct kernel *k,const char *name) {
    for (unsigned i=0;i<k->nspans;++i)
        if (!strcmp(name,k->spans[i].name.text)) return i;
    return k->nspans;
}
static Name fresh(Cursor *p,const struct kernel *k) {
    Name id=identifier(p);
    if (!strcmp(id.text,k->count.text) || !strcmp(id.text,k->stride.text) ||
        !strcmp(id.text,k->name.text) || lookup(k,id.text)<k->nspans)
        bad(p,"duplicate identifier");
    return id;
}

/* Annotation numerals are unsuffixed. Index constants always use the
   lowercase unsigned suffix, immediately adjacent to their digits. */
static uint32_t decimal(Cursor *p,int suffix) {
    unsigned ch=peek(p);
    if (!cl_digit(ch)) bad(p,"expected decimal constant");
    if (ch=='0' && cl_digit(cl_read(p,1))) bad(p,"leading zero");
    uint64_t value=0;
    do {
        value=cl_push(value,ch-'0');
        if (value>UINT32_MAX) bad(p,"constant exceeds uint32_t");
        if (!cl_advance(p,1)) bad(p,"input exhausted");
        ch=cl_read(p,0);
    } while (cl_digit(ch));
    if (suffix && !cl_match(p,"u",1)) bad(p,"expected unsigned suffix");
    if (name_byte(cl_read(p,0))) bad(p,"invalid constant boundary");
    return (uint32_t)value;
}
static Factor factor(Cursor *p,const struct kernel *k,int index) {
    if (*k->stride.text && take(p,k->stride.text)) return 0;
    uint32_t n=decimal(p,index);
    if (!n || (index && n==1)) bad(p,"expected positive factor, omit * 1u");
    return n;
}
static void contract(Cursor *p,struct kernel *k) {
    need(p,"/*@");
    need(p,"count");
    k->count=identifier(p);
    k->limit=decimal(p,0);
    need(p,";");
    k->stride_limit=1;
    if (take(p,"stride")) {
        k->stride=fresh(p,k);
        k->stride_limit=decimal(p,0);
        need(p,";");
    }
    while (take(p,"span")) {
        if (k->nspans==CL_ARGS) bad(p,"too many spans");
        struct span *s=&k->spans[k->nspans];
        s->name=fresh(p,k);
        s->step=factor(p,k,0);
        s->width=decimal(p,0);
        need(p,";");
        ++k->nspans;
    }
    if (!k->nspans) bad(p,"expected at least one span");
    need(p,"*/");
}

static const struct element *element(Cursor *p) {
    static const struct element f32={"float",".f32"}, u32={"uint32_t",".u32"},
                                u64={"uint64_t",".u64"}, byte={"unsigned char",".byte"};
    if (take(p,f32.c)) return &f32;
    if (take(p,u32.c)) return &u32;
    if (take(p,u64.c)) return &u64;
    need(p,"unsigned");
    need(p,"char");
    return &byte;
}
static void signature(Cursor *p,struct kernel *k) {
    need(p,"static");
    need(p,"inline");
    need(p,"void");
    k->name=fresh(p,k);
    if (strncmp(k->name.text,"cl_",3)) bad(p,"function names must start with cl_");
    need(p,"(");
    for (unsigned i=0;i<k->nspans;++i) {
        struct span *s=&k->spans[i];
        s->writable=!take(p,"const");
        const struct element *type=element(p);
        if (i && type!=k->type) bad(p,"mixed element types");
        k->type=type;
        need(p,"*");
        need(p,"restrict");
        need(p,s->name.text);
        need(p,",");
    }
    need(p,"unsigned");
    need(p,k->count.text);
    if (*k->stride.text) {
        need(p,",");
        need(p,"unsigned");
        need(p,k->stride.text);
    }
    need(p,")");
}

static struct access subscript(Cursor *p,const struct kernel *k) {
    Name id=identifier(p);
    struct access a={.buf=lookup(k,id.text),.step=1};
    if (a.buf==k->nspans) bad(p,"unknown buffer");
    need(p,"[");
    need(p,k->index.text);
    if (take(p,"*")) a.step=factor(p,k,1);
    if (take(p,"+")) {
        a.lane=decimal(p,1);
        if (!a.lane) bad(p,"omit + 0u");
    }
    need(p,"]");
    return a;
}
static void body(Cursor *p,struct kernel *k) {
    need(p,"{");
    need(p,"for");
    need(p,"(");
    need(p,"unsigned");
    k->index=fresh(p,k);
    need(p,"=");
    need(p,"0");
    need(p,";");
    need(p,k->index.text);
    need(p,"<");
    need(p,k->count.text);
    need(p,";");
    need(p,"++");
    need(p,k->index.text);
    need(p,")");
    need(p,"{");
    while (!take(p,"}")) {
        if (k->ncopies==MAX_COPIES) bad(p,"too many assignments");
        struct copy *c=&k->body[k->ncopies++];
        c->dst=subscript(p,k);
        need(p,"=");
        c->fill=take(p,"0");
        if (!c->fill) c->src=subscript(p,k);
        need(p,";");
    }
    if (!k->ncopies) bad(p,"empty loop body");
    need(p,"}");
}

static void emit_factor(FILE *out,Factor step) {
    if (step) fprintf(out,".fixed %" PRIu32,step);
    else fputs(".stride",out);
}
static void emit_access(FILE *out,struct access a) {
    fprintf(out,"⟨%u, ",a.buf);
    emit_factor(out,a.step);
    fprintf(out,", %" PRIu32 "⟩",a.lane);
}
static void emit_lean(FILE *out,const struct kernel *k) {
    /* The only copied strings are validated [a-z_][a-z_0-9]* names.
       All other text comes from the closed vocabulary or decimal values. */
    fprintf(out,"⟨\"%s\", %s, \"%s\", \"%s\", \"%s\", [",
            k->name.text,k->type->lean,k->count.text,k->stride.text,k->index.text);
    for (unsigned i=0;i<k->nspans;++i)
        fprintf(out,"%s\"%s\"",i?", ":"",k->spans[i].name.text);
    fprintf(out,"], ⟨%" PRIu32 ", %" PRIu32 ", [",k->limit,k->stride_limit);
    for (unsigned i=0;i<k->nspans;++i) {
        const struct span *s=&k->spans[i];
        fputs(i?", ⟨":"⟨",out);
        emit_factor(out,s->step);
        fprintf(out,", %" PRIu32 ", %s⟩",s->width,s->writable?"true":"false");
    }
    fputs("], [",out);
    for (unsigned i=0;i<k->ncopies;++i) {
        const struct copy *c=&k->body[i];
        fputs(i?", ⟨":"⟨",out);
        emit_access(out,c->dst);
        if (c->fill) fputs(", none",out);
        else {
            fputs(", some ",out);
            emit_access(out,c->src);
        }
        fputs("⟩",out);
    }
    fputs("]⟩⟩",out);
}

static void emit_subscript(FILE *out,const struct kernel *k,struct access a) {
    if (a.buf>=k->nspans) reject("invalid buffer index");
    fprintf(out,"%s[%s",k->spans[a.buf].name.text,k->index.text);
    if (!a.step) fprintf(out," * %s",k->stride.text);
    else if (a.step!=1) fprintf(out," * %" PRIu32 "u",a.step);
    if (a.lane) fprintf(out," + %" PRIu32 "u",a.lane);
    fputc(']',out);
}

static void emit_c(FILE *out,const struct kernel *k) {
    fprintf(out,"\n/*@ count %s %" PRIu32 ";",k->count.text,k->limit);
    if (*k->stride.text)
        fprintf(out," stride %s %" PRIu32 ";",k->stride.text,k->stride_limit);
    fputc('\n',out);
    for (unsigned i=0;i<k->nspans;++i) {
        const struct span *s=&k->spans[i];
        fprintf(out,"    span %s ",s->name.text);
        if (s->step) fprintf(out,"%" PRIu32,s->step);
        else fputs(k->stride.text,out);
        fprintf(out," %" PRIu32 ";\n",s->width);
    }
    fprintf(out,"*/\nstatic inline void %s(",k->name.text);
    for (unsigned i=0;i<k->nspans;++i) {
        const struct span *s=&k->spans[i];
        fprintf(out,"%s%s *restrict %s, ",s->writable?"":"const ",k->type->c,s->name.text);
    }
    fprintf(out,"unsigned %s",k->count.text);
    if (*k->stride.text) fprintf(out,", unsigned %s",k->stride.text);
    fprintf(out,") {\n    for (unsigned %s = 0; %s < %s; ++%s) {\n",
            k->index.text,k->index.text,k->count.text,k->index.text);
    for (unsigned i=0;i<k->ncopies;++i) {
        const struct copy *c=&k->body[i];
        fputs("        ",out);
        emit_subscript(out,k,c->dst);
        fputs(" = ",out);
        if (c->fill) fputc('0',out);
        else emit_subscript(out,k,c->src);
        fputs(";\n",out);
    }
    fputs("    }\n}\n",out);
}

void translate_loops(const char *src,size_t size,FILE *out,FILE *c,struct audits *a) {
    static const char header[]="#include <stdint.h>\n";
    Cursor p={(const unsigned char *)src,size,0};
    if (!cl_match(&p,header,sizeof header-1)) bad(&p,"expected #include <stdint.h> on the first line");
    unsigned count=0;
    fputs(header,c);
    fputs("[",out);
    while (peek(&p)) {
        if (count==MAX_KERNELS) bad(&p,"too many kernels");
        struct kernel k={0};
        contract(&p,&k);
        signature(&p,&k);
        body(&p,&k);
        char spec[CL_WIDTH+sizeof "_spec"];
        snprintf(spec,sizeof spec,"%s_spec",k.name.text);
        expect(a,spec);
        if (count) fputs(",\n ",out);
        emit_lean(out,&k);
        emit_c(c,&k);
        ++count;
    }
    if (!count) bad(&p,"empty unit");
    fputs("]",out);
}
