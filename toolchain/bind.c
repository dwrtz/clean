/* Declarative bindings for pure unsigned expressions in reviewed C contexts.
 * The manifest is part of the specification. See Bindings.md. */
#define _POSIX_C_SOURCE 200809L
#include "internal.h"
#include <ctype.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "process.h"
#include <unistd.h>

enum { LIMIT=128, INPUTS=32, PROP=1 };

struct input {
    char *spelling, *name;
    unsigned width, literal;
};

struct expr {
    const char *op, *value;
    unsigned id, left, right, width, literal;
    char digits[24];
};

struct parser {
    const char *p, *name;
    struct input inputs[INPUTS];
    struct expr nodes[LIMIT];
    unsigned count, used;
};

static int initial(char c) {
    return isalpha((unsigned char)c) || c=='_';
}

static const char *identifier(const char *s) {
    if (!initial(*s)) reject("expected an identifier near %.40s",s);
    do ++s; while (isalnum((unsigned char)*s) || *s=='_');
    return s;
}

static void lean_name(const char *s) {
    if (!s || *identifier(s) || !strcmp(s,"_") || strlen(s)>=NAME_LEN)
        reject("invalid Lean name");
}

static const char *field(const char *s) {
    s=identifier(s);
    while (*s=='.' || (*s=='-' && s[1]=='>')) s=identifier(s+(*s=='.' ? 1 : 2));
    return s;
}

static void check_number(const char *s,unsigned width) {
    if (!*s || (s[0]=='0' && s[1])) reject("expected a canonical decimal literal");
    uint64_t max=width==64 ? UINT64_MAX : width==32 ? UINT32_MAX : INT32_MAX;
    uint64_t x=0;
    for (; *s; ++s) {
        unsigned d=(unsigned)(*s-'0');
        if (d>9) reject("invalid decimal literal");
        if (x>(max-d)/10) reject("out-of-range decimal literal");
        x=10*x+d;
    }
}

static void add_input(struct parser *p,char *s) {
    if (p->count>=INPUTS) reject("%s: too many inputs",p->name);
    struct input *a=&p->inputs[p->count];
    if (!strncmp(s,"u32:",4)) a->width=32;
    else if (!strncmp(s,"u64:",4)) a->width=64;
    else reject("%s: expected u32: or u64: before %s",p->name,s);
    a->spelling=s+4;
    a->name=strchr(a->spelling,'=');
    if (a->name) *a->name++=0;
    else a->name=a->spelling;
    if (*field(a->spelling)) reject("%s: invalid C field %s",p->name,a->spelling);
    a->literal=isdigit((unsigned char)*a->name)!=0;
    if (a->literal) check_number(a->name,a->width);
    else lean_name(a->name);
    for (unsigned i=0; i<p->count; ++i) {
        struct input *b=&p->inputs[i];
        if (!strcmp(a->spelling,b->spelling) || (!a->literal && !strcmp(a->name,b->name)))
            reject("%s: duplicate input %s",p->name,a->spelling);
    }
    ++p->count;
}

static struct expr *node(struct parser *p) {
    if (p->used>=LIMIT) reject("%s: expression too large",p->name);
    unsigned id=p->used;
    struct expr *x=&p->nodes[id];
    x->id=id;
    x->left=x->right=LIMIT;
    p->used=id+1;
    return x;
}

static void spaces(struct parser *p) {
    p->p+=strspn(p->p," \t\r\n");
}

static int accept(struct parser *p,const char *text) {
    spaces(p);
    size_t n=strlen(text);
    if (strncmp(p->p,text,n)) return 0;
    p->p+=n;
    return 1;
}

static void need(struct parser *p,const char *text) {
    if (!accept(p,text)) reject("%s: expected %s near %.40s",p->name,text,p->p);
}

static struct expr *atom(struct parser *p) {
    struct expr *x=node(p);
    const char *s=p->p;
    if (isdigit((unsigned char)*s)) {
        size_t n=strspn(s,"0123456789");
        if (n>=sizeof(x->digits)) reject("%s: literal too long",p->name);
        memcpy(x->digits,s,n);
        x->value=x->digits;
        x->literal=1;
        p->p+=n;
        if (!strncmp(p->p,"ULL",3) || !strncmp(p->p,"ull",3)) {
            x->width=64;
            p->p+=3;
        } else if (*p->p=='U' || *p->p=='u') {
            x->width=32;
            ++p->p;
        }
        check_number(x->value,x->width);
        return x;
    }
    p->p=field(s);
    size_t n=(size_t)(p->p-s);
    for (unsigned i=0; i<p->count; ++i) {
        const struct input *a=&p->inputs[i];
        if (strlen(a->spelling)==n && !strncmp(a->spelling,s,n)) {
            x->value=a->name;
            x->width=a->width;
            x->literal=a->literal;
            return x;
        }
    }
    reject("%s: undeclared input near %.40s",p->name,s);
}

/* Zero is a nonnegative int literal. Both the type checker and the
   emitter apply the same unsigned conversion at every binary node. */
static unsigned common_width(unsigned a,unsigned b) {
    if (a>b) return a;
    return b;
}

static struct expr *binary(struct parser *p,struct expr *a,const char *op,struct expr *b) {
    if (a->width==PROP || b->width==PROP || !(a->width || b->width))
        reject("%s: expected unsigned arithmetic",p->name);
    if ((*op=='/' || *op=='%') && (!b->literal || !strcmp(b->value,"0")))
        reject("%s: expected nonzero constant divisor",p->name);
    struct expr *x=node(p);
    x->left=a->id;
    x->right=b->id;
    x->op=op;
    x->width=(strchr("=<>",*op) || !strcmp(op,"≠")) ? PROP : common_width(a->width,b->width);
    return x;
}

/* Width zero denotes an unsuffixed int literal in an unsigned context. */
static struct expr *expression(struct parser *p,unsigned prec,unsigned depth) {
    if (depth>=64) reject("%s: expression too deep",p->name);
    unsigned child=depth+1;
    struct expr *x;
    unsigned cast=accept(p,"(uint64_t)") ? 64 :
        (accept(p,"(uint32_t)") || accept(p,"(unsigned)")) ? 32 : 0;
    if (cast) {
        struct expr *operand=expression(p,4,child);
        if (operand->width==PROP) reject("%s: cast of predicate",p->name);
        x=node(p);
        x->width=cast;
        x->left=operand->id;
    } else if (accept(p,"(")) {
        x=expression(p,0,child);
        need(p,")");
    } else x=atom(p);
    for (;;) {
        static const struct { const char *c, *lean; unsigned prec; } ops[]={
            {"==","=",1},{"!=","≠",1},{"<=","<=",2},{">=",">=",2},{"<","<",2},{">",">",2},
            {"+","+",3},{"-","-",3},{"*","*",4},{"/","/",4},{"%","%",4}
        };
        size_t n=sizeof(ops)/sizeof(*ops), i;
        for (i=0; i<n; ++i)
            if (ops[i].prec>prec && accept(p,ops[i].c)) break;
        if (i==n) return x;
        struct expr *y=expression(p,ops[i].prec,child);
        x=binary(p,x,ops[i].lean,y);
    }
}

/* Convert the result of each operation, preserving intermediate wrap. */
static const struct expr *get(const struct parser *p,unsigned id,unsigned limit) {
    if (id>=limit) reject("%s: invalid binding tree",p->name);
    return &p->nodes[id];
}

static void emit(FILE *out,const struct parser *p,unsigned id,unsigned limit,unsigned want) {
    const struct expr *x=get(p,id,limit);
    unsigned width=x->width ? x->width : want;
    if (width!=want) fputc('(',out);
    if (x->right!=LIMIT) {
        unsigned common=common_width(get(p,x->left,id)->width,get(p,x->right,id)->width);
        fputc('(',out);
        emit(out,p,x->left,id,common);
        fprintf(out," %s ",x->op);
        emit(out,p,x->right,id,common);
        fputc(')',out);
    } else if (x->left!=LIMIT) emit(out,p,x->left,id,width);
    else if (x->literal) fprintf(out,"(%s : UInt%u)",x->value,width);
    else fputs(x->value,out);
    if (width!=want) fprintf(out,").toUInt%u",want);
}

static int ends(const char *s,const char *suffix) {
    size_t n=strlen(s),m=strlen(suffix);
    return n>=m && !strcmp(s+n-m,suffix);
}

static void unescape(char *s) {
    char *out=s;
    while (*s) {
        if (*s=='\\') {
            ++s;
            if (*s=='n') *out++='\n';
            else if (*s=='t') *out++='\t';
            else if (*s=='s') *out++=' ';
            else if (*s=='\\') *out++='\\';
            else reject("invalid anchor escape");
            ++s;
        } else *out++=*s++;
    }
    *out=0;
}

static const char *binding(struct parser *p,const char *kind,const char *anchor,
                           const char *rest,FILE *context,FILE *out) {
    int guard=!strcmp(kind,"guard"), cast=!strcmp(kind,"cast32");
    int add=!strcmp(kind,"add32") || !strcmp(kind,"add64");
    unsigned width=guard ? PROP : ends(kind,"64") ? 64 : 32;
    if (!guard && !cast && !add && strcmp(kind,"u32") && strcmp(kind,"u64"))
        reject("unknown binding kind %s",kind);
    if (guard) {
        if (!ends(anchor,"(")) reject("%s: guard anchor must end in (",p->name);
    } else if (cast) {
        if (!ends(anchor,"(unsigned)") && !ends(anchor,"(uint32_t)"))
            reject("%s: missing cast in anchor",p->name);
    } else if (add) {
        const struct input *dest=p->inputs;
        if (!p->count || dest->width!=width || dest->literal || !ends(anchor,"+=")
            || strlen(anchor)!=strlen(dest->spelling)+2
            || strncmp(anchor,dest->spelling,strlen(dest->spelling)))
            reject("%s: expected first input followed by +=",p->name);
    } else if (!(ends(anchor,"=") || ends(anchor,"return ")))
        reject("%s: expected an assignment or return anchor",p->name);
    const char *start=strstr(rest,anchor);
    if (!start) reject("%s: missing source anchor",p->name);
    if (add && start!=rest && (initial(start[-1]) || isdigit((unsigned char)start[-1])
        || start[-1]=='.' || start[-1]=='>'))
        reject("%s: partial destination name",p->name);
    start+=strlen(anchor);
    size_t n=(size_t)(start-rest);
    if (!add && start[-1]=='=' && n>1 && strchr("+-*/%&|^!<>=",start[-2]))
        reject("%s: expected plain assignment",p->name);
    if (fwrite(rest,1,n,context)!=n || fputc(0,context)==EOF) reject("cannot save C context");
    p->p=start;
    if (cast) need(p,"(");
    struct expr *x=expression(p,0,0);
    if (cast) need(p,")");
    spaces(p);
    if (*p->p!=(guard ? ')' : ';') || (x->width==PROP)!=guard)
        reject("%s: malformed or unsupported expression near %.40s",p->name,p->p);
    if (add) {
        struct expr *dest=node(p);
        dest->value=p->inputs->name;
        dest->width=width;
        x=binary(p,dest,"+",x);
    }
    fprintf(out,"def %s",p->name);
    for (unsigned i=0; i<p->count; ++i) {
        const struct input *a=&p->inputs[i];
        if (!a->literal) fprintf(out," (%s : UInt%u)",a->name,a->width);
    }
    if (guard) fputs(" : Prop := ",out);
    else fprintf(out," : UInt%u := ",width);
    emit(out,p,x->id,p->used,width);
    fputc('\n',out);
    return p->p;
}

static void check_context(FILE *context,const char *expected) {
    if (ferror(context) || fflush(context) || lseek(fileno(context),0,SEEK_SET)!=0)
        reject("cannot rewind binding context");
    FILE *digest=tmpfile();
    if (!digest) reject("cannot buffer context digest");
    pid_t child=fork();
    if (!child) {
        if (dup2(fileno(context),STDIN_FILENO)<0 || dup2(fileno(digest),STDOUT_FILENO)<0)
            _exit(126);
        execlp("sha256sum","sha256sum",(char *)0);
        _exit(127);
    }
    int ok;
    wait_success(child,&ok);
    char hex[69]={0};
    if (!ok || fseek(digest,0,SEEK_SET) || fread(hex,1,sizeof(hex),digest)!=68 ||
        memcmp(hex+64,"  -\n",4) || ferror(digest) || fclose(digest))
        reject("cannot compute context digest with sha256sum");
    hex[64]=0;
    if (strcmp(hex,expected)) reject("unreviewed C context (SHA-256 %s)",hex);
}

void bind_expressions(const char *config,FILE *out) {
    char *text=read_text(config),*source=NULL,*line_state;
    const char *expected=NULL,*ns=NULL,*rest=NULL,*files[LIMIT],*defs[LIMIT];
    unsigned inputs=0,count=0;
    FILE *context=tmpfile();
    char *terms=NULL;
    size_t size=0;
    FILE *lean=open_memstream(&terms,&size);
    if (!context || !lean) reject("cannot buffer bindings");
    for (char *line=strtok_r(text,"\n",&line_state); line; line=strtok_r(NULL,"\n",&line_state)) {
        line+=strspn(line," \t");
        size_t len=strlen(line);
        if (len && line[len-1]=='\r') line[len-1]=0;
        if (strchr(line,'\r')) reject("%s: invalid carriage return",config);
        if (!*line || *line=='#') continue;
        char *anchor=strchr(line,'|'),*state;
        if (anchor) *anchor++=0;
        char *kind=strtok_r(line," \t",&state),*arg=strtok_r(NULL," \t",&state);
        if (!kind || !arg) reject("%s: incomplete binding directive",config);
        if (!anchor) {
            if (count || strtok_r(NULL," \t",&state)) reject("%s: invalid header %s",config,kind);
            if (!strcmp(kind,"source") && !source) {
                project_input(arg);
                rest=source=read_text(arg);
            } else if (!strcmp(kind,"context") && !expected) {
                if (strlen(arg)!=64 || strspn(arg,"0123456789abcdef")!=64)
                    reject("expected lowercase SHA-256 hex digest");
                expected=arg;
            } else if (!strcmp(kind,"include") && inputs<LIMIT) {
                project_input(arg);
                files[inputs++]=arg;
            } else if (!strcmp(kind,"namespace") && !ns) {
                lean_name(arg);
                ns=arg;
                fprintf(lean,"\nnamespace %s\n",ns);
            } else reject("%s: unknown, repeated or excessive directive %s",config,kind);
        } else {
            if (!source || !expected) reject("%s: missing header",config);
            if (count>=LIMIT) reject("%s: too many bindings",config);
            lean_name(arg);
            for (unsigned i=0; i<count; ++i)
                if (!strcmp(defs[i],arg)) reject("duplicate binding %s",arg);
            defs[count++]=arg;
            struct parser p={.name=arg};
            char *s;
            while ((s=strtok_r(NULL," \t",&state))) add_input(&p,s);
            unescape(anchor);
            rest=binding(&p,kind,anchor,rest,context,lean);
        }
    }
    if (!count) reject("%s: empty binding set",config);
    fputs(rest,context);
    for (unsigned i=0; i<inputs; ++i) {
        char *input=read_text(files[i]);
        fputs(input,context);
        fputc(0,context);
        free(input);
    }
    check_context(context,expected);
    if (ns) fprintf(lean,"end %s\n",ns);
    if (fclose(context) || ferror(lean) || fclose(lean) || fwrite(terms,1,size,out)!=size)
        reject("cannot write bindings");
    free(terms);
    free(source);
    free(text);
}
