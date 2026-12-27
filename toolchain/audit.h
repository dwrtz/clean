static int permitted(const char *s) {
    if (!strcmp(s,"does not depend on any axioms")) return 1;
    const char *prefix="depends on axioms: [";
    if (strncmp(s,prefix,strlen(prefix))) return 0;
    s+=strlen(prefix);
    static const char *const ok[]={"propext","Classical.choice","Quot.sound"};
    uint64_t codes[3],used[3]={0};
    struct cl_state check={0,0,codes,used};
    for (;;) {
        if (check.cursor==3) return 0;
        size_t n=strcspn(s,",]");
        unsigned i=0;
        while (i<3 && (n!=strlen(ok[i]) || memcmp(s,ok[i],n))) ++i;
        codes[check.cursor++]=i;
        s+=n;
        if (!strcmp(s,"]")) break;
        if (strncmp(s,", ",2)) return 0;
        s+=2;
    }
    cl_policy(&check);
    return check.ok==1;
}

void audit_log(const char *file,const char *log,const struct audits *a) {
    char *text=read_text(log), *p=text;
    for (size_t i=0;i<a->count;++i) {
        char *nl=strchr(p,'\n');
        if (!nl) {
            free(text);
            reject("missing audit for %s",a->names[i]);
        }
        *nl=0;
        char prefix[NAME_LEN+40];
        size_t n=(size_t)snprintf(prefix,sizeof prefix,"'%s' ",a->names[i]);
        if (n>=sizeof prefix || strncmp(p,prefix,n) || !permitted(p+n)) {
            fprintf(stderr,"unexpected declaration or axioms: %s\n",p);
            free(text);
            reject("invalid Lean audit for %s",a->names[i]);
        }
        p=nl+1;
    }
    if (*p) {
        fprintf(stderr,"unexpected Lean output: %s\n",p);
        free(text);
        reject("extra Lean audit output");
    }
    free(text);
    printf("Checked %zu declarations in %s\n",a->count,file);
}
