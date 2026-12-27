#ifndef CLEAN_PARSER_H
#define CLEAN_PARSER_H
enum { MAX_DEPTH=64 };

static unsigned current(Parser *s) {
    unsigned c=cl_read(&s->in,0);
    if (!c && s->in.pos<s->in.size) bad(s,"embedded NUL");
    return c;
}

static void consume(Parser *s,size_t count,int tag) {
    if (!cl_advance(&s->in,count)) bad(s,"input exhausted");
    mark(s->tokens,count,tag);
}

static unsigned peek(Parser *s) {
    while (cl_space(current(s))) consume(s,1,'W');
    return current(s);
}

static int take(Parser *s,unsigned ch) {
    if (peek(s)!=ch) return 0;
    consume(s,1,'P');
    return 1;
}

static void need(Parser *s,unsigned ch) {
    if (!take(s,ch)) bad(s,"missing punctuation");
}

static struct cl_name ident(Parser *s) {
    if (!cl_letter(peek(s))) bad(s,"expected lowercase identifier");
    struct cl_name out={0};
    uint32_t n=0;
    do {
        if (!cl_put(&out,n,(char)current(s))) bad(s,"identifier too long");
        consume(s,1,n ? '.' : 'I');
        ++n;
    } while (cl_letter(current(s)) || cl_digit(current(s)));
    return out;
}

static void word(Parser *s,const char *str) {
    struct cl_name id=ident(s);
    if (strcmp(id.text,str)) bad(s,"expected uint64_t function with one return expression");
}

static uint32_t number(Parser *s) {
    if (current(s)=='0' && cl_digit(cl_read(&s->in,1))) bad(s,"octal is not supported");
    uint64_t value=0;
    int tag='L';
    do {
        unsigned d=current(s)-'0';
        if (!cl_fits(value,d)) bad(s,"literal exceeds uint64_t");
        value=cl_push(value,d);
        consume(s,1,tag);
        tag='.';
    } while (cl_digit(current(s)));
    if (!cl_match(&s->in,"ULL",3)) bad(s,"expected unsigned ULL suffix");
    mark(s->tokens,3,'.');
    return node(s,(struct cl_record){.op=NUM,.value=value});
}

static uint32_t expr(Parser *s,unsigned min,unsigned budget) {
    if (!budget) bad(s,"expression nesting limit");
    unsigned child=(unsigned)cl_fuel(budget);
    uint32_t v;
    if (take(s,'(')) {
        v=expr(s,0,child);
        need(s,')');
    } else if (cl_digit(peek(s))) {
        v=number(s);
    } else {
        v=argument(s,ident(s));
    }
    for (;;) {
        unsigned c=peek(s);
        if (!c) break;
        unsigned next=cl_read(&s->in,1);
        if ((c=='+' || c=='-') && next==c) bad(s,"side effects are forbidden");
        unsigned op=(unsigned)cl_op(c,next);
        unsigned precedence=(unsigned)cl_prec(op);
        unsigned right=(unsigned)cl_bind(precedence,min);
        if (!right) break;
        consume(s,op>=256 ? 2 : 1,'O');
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
        v=node(s,(struct cl_record){.op='?',.arity=3,.x=v,.y=yes,.z=no});
    }
    return v;
}

static void program(Parser *s,struct outputs *out,struct audits *audit) {
    static const char header[]="#include <stdint.h>\n";
    if (!cl_match(&s->in,header,sizeof header-1))
        reject("expected only #include <stdint.h> on the first line");
    mark(s->tokens,sizeof header-1,'H');
    preamble(out,header);
    while (peek(s)) {
        word(s,"uint64_t");
        struct cl_name fn=ident(s);
        begin_function(s,out,audit,fn.text);
        need(s,'(');
        do {
            word(s,"uint64_t");
            declare(s,out,ident(s));
        } while (take(s,','));
        need(s,')');
        need(s,'{');
        word(s,"return");
        uint32_t body=expr(s,0,MAX_DEPTH+1);
        if (condition(s,body)) bad(s,"expected uint64_t result");
        need(s,';');
        need(s,'}');
        end_function(s,out,fn.text,body);
    }
    if (!audit->count) reject("empty checked source");
}
#endif
