/* Direct-call effects for the structured host profile. This is a lexical
   projection of C before preprocessing. Macros, indirect calls, callbacks
   and non-local transfers need a separate interface contract. */
#ifndef CLEAN_FLOW_H
#define CLEAN_FLOW_H

enum { FLOW_LIMIT=65536, FLOW_DEPTH=96 };
struct flow_token {
    const char *s;
    size_t len, peer;
};
struct flow {
    FILE *out;
    struct flow_token *tokens;
    size_t count, at;
};

static int flow_letter(unsigned char c) {
    return c=='_' || ('a'<=c && c<='z') || ('A'<=c && c<='Z');
}

static int flow_is(const struct flow *p,size_t i,const char *s) {
    return i<p->count && p->tokens[i].len==strlen(s) &&
        !memcmp(p->tokens[i].s,s,p->tokens[i].len);
}

static void flow_scan(struct flow *p,const char *s) {
    size_t stack[FLOW_DEPTH],depth=0;
    int line=1;
    while (*s) {
        if (*s=='\n') { ++s; line=1; continue; }
        if (*s==' ' || *s=='\t' || *s=='\r') { ++s; continue; }
        if (*s=='/' && s[1]=='*') {
            s=strstr(s+2,"*/");
            if (!s) reject("flow: unterminated comment");
            s+=2;
            continue;
        }
        if ((*s=='/' && s[1]=='/') || (line && *s=='#' && !depth)) {
            s+=strcspn(s,"\n");
            continue;
        }
        line=0;
        const char *start=s++;
        char c=*start;
        if (flow_letter(c)) {
            while (flow_letter(*s) || ('0'<=*s && *s<='9')) ++s;
        } else if (c=='"' || c=='\'') {
            while (*s && *s!=c && *s!='\n') {
                if (*s=='\\' && s[1]) ++s;
                ++s;
            }
            if (*s!=c) reject("flow: unterminated literal");
            ++s;
        } else if (c=='#' || c=='\\' || (unsigned char)c>127)
            reject("flow: unsupported token");
        if (p->count>=FLOW_LIMIT) reject("flow: token limit");
        size_t i=p->count++;
        struct flow_token *t=&p->tokens[i];
        t->s=start;
        t->len=(size_t)(s-start);
        t->peer=i;
        if (c=='(' || c=='[' || c=='{') {
            if (depth>=FLOW_DEPTH) reject("flow: delimiter depth");
            stack[depth++]=i;
        } else if (c==')' || c==']' || c=='}') {
            if (!depth) reject("flow: unmatched delimiter");
            size_t j=stack[--depth];
            if (*p->tokens[j].s!=(c==')'?'(':c==']'?'[':'{')) reject("flow: unmatched delimiter");
            t->peer=j;
            p->tokens[j].peer=i;
        }
        if (flow_is(p,i,"goto") || flow_is(p,i,"longjmp") || flow_is(p,i,"setjmp") ||
            flow_is(p,i,"asm") || flow_is(p,i,"__asm__")) reject("flow: unsupported transfer");
    }
    if (depth) reject("flow: unmatched delimiter");
}

static void flow_name(const struct flow *p,size_t i) {
    const struct flow_token *t=&p->tokens[i];
    fputc('"',p->out);
    fwrite(t->s,1,t->len,p->out);
    fputc('"',p->out);
}

static int flow_call(const struct flow *p,size_t i) {
    return flow_is(p,i+1,"(") && flow_letter(*p->tokens[i].s) &&
        !flow_is(p,i,"if") && !flow_is(p,i,"while") && !flow_is(p,i,"for") &&
        !flow_is(p,i,"switch") && !flow_is(p,i,"sizeof") && !flow_is(p,i,"return");
}

/* No proof credit for an expression with uncertain order or execution.
   A standalone direct call completes after all of its argument effects. */
static void flow_expr(struct flow *p,size_t start,size_t end,int direct) {
    FILE *f=p->out;
    int root=direct && start<end && flow_call(p,start) && p->tokens[start+1].peer+1==end;
    int any=0;
    for (size_t i=start+(size_t)root;i<end;++i) {
        if (flow_is(p,i,"return") && direct) reject("flow: unsupported nested return");
        if (flow_call(p,i)) {
            if (!any) fputs(root?"(.seq (.may [":"(.may [",f);
            else fputc(',',f);
            flow_name(p,i);
            any=1;
        }
    }
    if (any) fputs("]) ",f);
    if (root) {
        int terminal=flow_is(p,start,"reject") || flow_is(p,start,"exit") || flow_is(p,start,"_exit");
        if (terminal) fputs("(.seq ",f);
        fputs("(.call ",f);
        flow_name(p,start);
        fputc(')',f);
        if (terminal) fputs(" .stop)",f);
        if (any) fputc(')',f);
    } else if (!any) fputs("(.may [])",f);
}

static void flow_take(struct flow *p,const char *s) {
    if (!flow_is(p,p->at,s)) reject("flow: expected %s at token %zu",s,p->at);
    ++p->at;
}

static void flow_condition(struct flow *p) {
    size_t i=p->at;
    flow_take(p,"(");
    size_t end=p->tokens[i].peer;
    flow_expr(p,i+1,end,0);
    p->at=end+1;
}

static void flow_stmt(struct flow *p,unsigned depth) {
    if (depth>=FLOW_DEPTH || p->at>=p->count) reject("flow: missing statement or depth limit");
    FILE *f=p->out;
    size_t i=p->at;
    if (flow_is(p,i,"{")) {
        size_t end=p->tokens[i].peer, n=0;
        ++p->at;
        while (p->at<end) {
            if (n>=512) reject("flow: block length limit");
            ++n;
            fputs("(.seq ",f);
            flow_stmt(p,depth+1);
            fputc('\n',f);
        }
        flow_take(p,"}");
        fputs("(.may [])",f);
        while (n) { --n; fputc(')',f); }
    } else if (flow_is(p,i,"if")) {
        ++p->at;
        fputs("(.seq ",f);
        flow_condition(p);
        fputs(" (.either ",f);
        flow_stmt(p,depth+1);
        fputc(' ',f);
        if (flow_is(p,p->at,"else")) {
            ++p->at;
            flow_stmt(p,depth+1);
        } else fputs("(.may [])",f);
        fputs("))",f);
    } else if (flow_is(p,i,"do") || flow_is(p,i,"while") || flow_is(p,i,"for")) {
        ++p->at;
        /* Each test, update or body can occur again. This includes the
           last false test and a continue before reaching a do-test. */
        fputs("(.loop (.either ",f);
        if (flow_is(p,i,"do")) {
            flow_stmt(p,depth+1);
            flow_take(p,"while");
            fputc(' ',f);
            flow_condition(p);
            flow_take(p,";");
        } else {
            flow_condition(p);
            fputc(' ',f);
            flow_stmt(p,depth+1);
        }
        fputs("))",f);
    } else if (flow_is(p,i,"switch")) {
        ++p->at;
        fputs("(.seq ",f);
        flow_condition(p);
        size_t start=p->at;
        flow_take(p,"{");
        size_t end=p->tokens[start].peer;
        fputs(" (.seq ",f);
        flow_expr(p,start+1,end,0);
        /* Overapproximate case selection, fallthrough and transfers. */
        fputs(" (.either .ret (.either .cut (.may [])))))",f);
        p->at=end+1;
    } else {
        if (flow_is(p,i,"else") || flow_is(p,i,"case") || flow_is(p,i+1,":"))
            reject("flow: unsupported label or else");
        size_t end=i;
        while (end<p->count && !flow_is(p,end,";")) {
            if (p->tokens[end].peer<end) reject("flow: missing semicolon");
            end=p->tokens[end].peer+1;
        }
        if (end>=p->count) reject("flow: missing semicolon");
        if (flow_is(p,i,"return")) {
            fputs("(.seq ",f);
            flow_expr(p,i+1,end,1);
            fputs(" .ret)",f);
        } else if (flow_is(p,i,"break") || flow_is(p,i,"continue")) {
            if (end!=i+1) reject("flow: invalid transfer");
            fputs(".cut",f);
        } else flow_expr(p,i,end,1);
        p->at=end+1;
    }
}

void host_flow(FILE *out,const char *name,const char *file) {
    char *text=read_text(file);
    if (strstr(text,"\\\n") || strstr(text,"\\\r") || strstr(text,"?" "?"))
        reject("flow: line splices and trigraphs are unsupported");
    struct flow p={.out=out,.tokens=malloc(FLOW_LIMIT*sizeof(struct flow_token))};
    if (!p.tokens) reject("flow: out of memory");
    flow_scan(&p,text);
    char source[NAME_LEN+16];
    if (strlen(name)>=NAME_LEN) reject("flow: long identifier");
    snprintf(source,sizeof source,"%sSource",name);
    quote_literal(out,source,text);
    fprintf(out,"def %s : CLean.Flow.Unit := [\n",name);
    size_t functions=0;
    while (p.at<p.count) {
        size_t i=p.at;
        if (i && flow_is(&p,i,"{") && flow_is(&p,i-1,")")) {
            size_t paren=p.tokens[i-1].peer;
            if (!paren || !flow_letter(*p.tokens[paren-1].s)) reject("flow: expected direct function");
            if (functions>=256) reject("flow: function limit");
            if (functions++) fputs(",\n",out);
            fputc('(',out);
            flow_name(&p,paren-1);
            fputs(", ",out);
            flow_stmt(&p,0);
            fputc(')',out);
        } else p.at=p.tokens[i].peer+1;
    }
    if (!functions) reject("flow: no functions");
    fprintf(out,"]\nrun_cmd CLean.Flow.replay %s %s\n",source,name);
    free(p.tokens);
    free(text);
}
#endif
