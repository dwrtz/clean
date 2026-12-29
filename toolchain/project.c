/* Declarative, ordered verification of C units and Lean modules. Project
   proofs are trusted programs. No project directive runs a shell command. */
#define _XOPEN_SOURCE 700
#include "internal.h"
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

enum { LIMIT=2048, MAX_NAME=24 };
struct project {
    char *root;
    FILE *stream;
    struct audits goals;
    /* Entries point into the original tokenized recipe until audit. */
    struct { size_t n; char **terms; } exact[MAX_AUDITS];
    char name[MAX_NAME+1],source[LIMIT],digest[65];
};

static void join(char *dest,const char *dir,const char *name,const char *suffix) {
    int n=snprintf(dest,LIMIT,"%s/%s%s",dir,name,suffix);
    if (n<0 || n>=LIMIT) reject("path too long");
}

static void enter(const char *dir) {
    if (chdir(dir)) reject("cannot enter %s: %s",dir,strerror(errno));
}

static FILE *create(const char *name) {
    FILE *out=fopen(name,"wx");
    if (!out) reject("cannot create %s: %s",name,strerror(errno));
    return out;
}

static void close_out(FILE *f) {
    if (ferror(f) || fclose(f)) reject("project write failed");
}

static int letter(char c) {
    return ('a'<=c && c<='z') || ('A'<=c && c<='Z') || c=='_';
}

static int number(char c) { return '0'<=c && c<='9'; }

static void check_name(const char *s,int dotted) {
    if (!letter(*s)) reject("invalid name: %s",s);
    for (size_t i=0;s[i];++i) {
        if (letter(s[i]) || number(s[i])) continue;
        if (dotted && s[i]=='.' && letter(s[i+1])) continue;
        reject("invalid name: %s",s);
    }
    if (!dotted && strlen(s)>MAX_NAME) reject("module name too long");
}

/* Validate each component before copying inputs. A verified manifest
   switches the working directory to the private snapshot permanently. */
void project_input(const char *s) {
    char prefix[LIMIT];
    if (!*s || strlen(s)>=sizeof prefix) reject("invalid input path");
    strcpy(prefix,s);
    for (char *p=prefix;;) {
        size_t len=strcspn(p,"/");
        if (!len || *p=='.' || *p=='-') reject("invalid input path: %s",s);
        for (size_t i=0;i<len;++i)
            if (!letter(p[i]) && !number(p[i]) && p[i]!='-' && p[i]!='.')
                reject("invalid input path: %s",s);
        p+=len;
        int more=*p!=0;
        *p=0;
        struct stat st;
        if (lstat(prefix,&st) || !(more?S_ISDIR(st.st_mode):S_ISREG(st.st_mode)))
            reject("expected regular project input: %s",s);
        if (!more) break;
        *p++='/';
    }
}

static void check_hash(const char *hex) {
    if (strlen(hex)!=64 || strspn(hex,"0123456789abcdef")!=64)
        reject("invalid SHA-256 digest");
}

static void check_file(const char *root,const char *path,const char *hex,const char *label) {
    check_hash(hex);
    char tmp[LIMIT];
    join(tmp,root,".digest","");
    run(path,tmp,(const char *const[]){"sha256sum",NULL});
    char *hash=read_text(tmp);
    if (strncmp(hash,hex,64) || strcmp(hash+64,"  -\n")) reject("digest mismatch: %s",label);
    free(hash);
    if (unlink(tmp)) reject("cannot remove digest output");
}

static void snapshot(const char *root,const char *sub,const char *file,const char *hex) {
    project_input(file);
    char target[LIMIT];
    join(target,sub,file,"");
    for (char *p=target+strlen(sub)+1;*p;++p) if (*p=='/') {
        *p=0;
        if (mkdir(target,0700) && errno!=EEXIST) reject("cannot create input directory");
        *p='/';
    }
    copy_file(file,target);
    check_file(root,target,hex,file);
}

static void manifest(const char *root,const char *file,const char *hex) {
    char sub[LIMIT],path[LIMIT];
    join(sub,root,"source","");
    if (mkdir(sub,0700)) reject("cannot create source snapshot");
    snapshot(root,sub,file,hex);
    join(path,sub,file,"");
    char *s=read_text(path), *p=s;
    if (!*p) reject("empty input manifest");
    while (*p) {
        char *nl=strchr(p,'\n');
        if (!nl || nl-p<67 || p[64]!=' ' || p[65]!=' ') reject("invalid input manifest");
        *nl=0;
        p[64]=0;
        snapshot(root,sub,p+66,p);
        p=nl+1;
    }
    free(s);
    enter(sub);
}

static void require(struct audits *goals,const char *prefix,const char *name) {
    check_name(name,1);
    if (!strcmp(prefix,"-")) {
        expect(goals,name);
        return;
    }
    check_name(prefix,1);
    char full[NAME_LEN+32];
    int n=snprintf(full,sizeof full,"%s.%s",prefix,name);
    if (n<0 || (size_t)n>=sizeof full) reject("audit name too long");
    expect(goals,full);
}

/* A challenge is a closed application of an owner-supplied predicate
   to named inputs. Never elaborate a goal string in the proof module. */
static void oblige(struct project *p,size_t n,char **args) {
    for (size_t i=1;i<n;++i) check_name(args[i],1);
    size_t index=p->goals.count;
    expect(&p->goals,args[1]);
    char **terms=malloc((n-2)*sizeof *terms);
    if (!terms) reject("cannot allocate challenge");
    memcpy(terms,args+2,(n-2)*sizeof *terms);
    p->exact[index].terms=terms;
    p->exact[index].n=n-2;
}

static void challenges(struct project *p,FILE *f) {
    for (size_t i=0;i<p->goals.count;++i) {
        char **terms=p->exact[i].terms;
        if (!terms) continue;
        fprintf(f,"  let some (.thmInfo info) := env.find? `%s | throwError \"missing proof\"\n"
                  "  let expected := mkConst `%s\n",p->goals.names[i],terms[0]);
        for (size_t j=0;j<p->exact[i].n;++j) {
            fprintf(f,"  let some owner := env.getModuleIdxFor? `%s | throwError \"missing input %s\"\n"
                      "  if env.header.moduleNames[owner.toNat]! == `%s then\n"
                      "    throwError \"contract and inputs must precede the proof module\"\n",
                      terms[j],terms[j],p->name);
            if (j) fprintf(f,"  let expected := mkApp expected (mkConst `%s)\n",terms[j]);
        }
        fprintf(f,"  unless info.levelParams.isEmpty && info.type == expected do\n"
                  "    throwError \"wrong proposition for %s, expected {expected}\"\n",p->goals.names[i]);
        free(terms);
        p->exact[i].terms=NULL;
    }
}

static void embedded(struct project *p,const char *prefix,const char *count) {
    char *s=read_text(p->source), *state;
    for (char *line=strtok_r(s,"\n",&state);line;line=strtok_r(NULL,"\n",&state)) {
        if (strncmp(line,"#print axioms ",14)) continue;
        char *name=line+14;
        require(&p->goals,strchr(name,'.')?"-":prefix,name);
    }
    free(s);
    char n[32];
    snprintf(n,sizeof n,"%zu",p->goals.count);
    if (!p->goals.count || strcmp(n,count)) reject("embedded audit count mismatch");
}

/* Keep audited sources byte-exact. New modules get a separate consumer
   which checks theorem kinds after import and prints the axiom reports. */
static void audit(struct project *p,int legacy) {
    if (!p->goals.count) reject("module has no obligations");
    char root[LIMIT],path[LIMIT],log[LIMIT],object[LIMIT],check[LIMIT];
    snprintf(root,sizeof root,"--root=%s",p->root);
    join(object,p->root,p->name,".olean");
    join(log,p->root,p->name,".log");
    snprintf(path,sizeof path,"%s:%s",getenv("CLEAN_VERIFY_DIR"),p->root);
    if (setenv("LEAN_PATH",path,1)) reject("cannot install proof path");
    const char *lean=tool("LEAN","lean");
    const char *argv[]={lean,"-j2","-s65536","-DwarningAsError=true",root,"-o",object,
                        p->source,legacy?"-t0":NULL,"-DmaxHeartbeats=4800000",
                        "-DmaxRecDepth=4096","-Dlinter.unusedSimpArgs=false",NULL};
    run(NULL,log,argv);
    if (!legacy) {
        char *text=read_text(log);
        if (*text) reject("unexpected module output: %s",text);
        free(text);
        join(check,p->root,p->name,".audit.lean");
        FILE *f=create(check);
        fprintf(f,"import Lean\nimport %s\nopen Lean Elab Command in\nrun_cmd do\n"
                  "  let env ← getEnv\n  for name in [",p->name);
        for (size_t i=0;i<p->goals.count;++i)
            fprintf(f,"%s`%s",i?", ":"",p->goals.names[i]);
        fputs("] do\n    let some (.thmInfo _) := env.find? name |\n"
              "      throwError \"required theorem {name}\"\n"
              "    let some idx := env.getModuleIdxFor? name |\n"
              "      throwError \"missing module for {name}\"\n",f);
        fprintf(f,"    unless env.header.moduleNames[idx.toNat]! == `%s do\n"
                  "      throwError \"expected {name} in %s\"\n",p->name,p->name);
        challenges(p,f);
        for (size_t i=0;i<p->goals.count;++i)
            fprintf(f,"#print axioms %s\n",p->goals.names[i]);
        close_out(f);
        run(NULL,log,(const char *const[]){lean,"-j2","-DwarningAsError=true",check,NULL});
    }
    audit_log(p->source,log,&p->goals);
    p->goals.count=0;
    p->digest[0]=0;
}

/* Imports must resolve to the module that was just built. Never replace
   an earlier unit or shadow a verifier or core library. */
static void module_name(const char *root,const char *name) {
    check_name(name,0);
    static const char *const reserved[]={"Init","Lean","Std","Lake","verified","source",NULL};
    for (size_t i=0;reserved[i];++i)
        if (!strcmp(name,reserved[i])) reject("reserved module: %s",name);
    const char *dirs[]={root,getenv("CLEAN_VERIFY_DIR")};
    for (size_t i=0;i<2;++i) {
        char path[LIMIT];
        struct stat st;
        join(path,dirs[i],name,".olean");
        if (!lstat(path,&st) || errno!=ENOENT) reject("module already exists: %s",name);
    }
}

static void unit(const char *root,const char *name,const char *src,const char *spec) {
    module_name(root,name);
    if (!strcmp(name,"Checked") || !strcmp(name,"Definitions") ||
        !strcmp(name,"Preflight") || !strcmp(name,"Translation"))
        reject("reserved unit: %s",name);
    project_input(src);
    project_input(spec);
    char dir[LIMIT],object[LIMIT],dest[LIMIT];
    join(dir,root,name,"");
    build_unit(dir,name,src,spec);
    join(object,dir,name,".olean");
    join(dest,root,name,".olean");
    copy_file(object,dest);
}

void bind_file(const char *root,const char *config,const char *out) {
    int here=open(".",O_RDONLY);
    if (here<0) reject("cannot save working directory");
    enter(root);
    project_input(config);
    char *text=NULL;
    size_t n=0;
    FILE *f=open_memstream(&text,&n);
    if (!f) reject("cannot buffer bindings");
    bind_expressions(config,f);
    close_out(f);
    if (fchdir(here) || close(here)) reject("cannot restore working directory");
    f=create(out);
    if (fwrite(text,1,n,f)!=n) reject("cannot write bindings");
    free(text);
    close_out(f);
}

/* Both audit modes close the source before any compiler can consume it.
   The phase guards below distinguish declared goals from pinned reports. */
static void finish_module(struct project *p,char **args,int legacy) {
    close_out(p->stream);
    p->stream=NULL;
    if (*p->digest) check_file(p->root,p->source,p->digest,p->name);
    if (legacy) embedded(p,args[1],args[2]);
    audit(p,legacy);
}

void verify_project(const char *project,const char *out) {
    char *script=read_text(project), *location=realpath(project,NULL);
    if (!location || !strrchr(location,'/')) reject("invalid project path");
    checker_path();
    char *checker=realpath(getenv("LEAN_PATH"),NULL);
    if (!checker || strlen(checker)>1000 || strchr(checker,':') || setenv("CLEAN_VERIFY_DIR",checker,1))
        reject("invalid checker directory");
    free(checker);
    if (mkdir(out,0700)) reject("need a fresh output directory %s: %s",out,strerror(errno));
    struct project p={0};
    p.root=realpath(out,NULL);
    if (!p.root || strlen(p.root)>960 || strchr(p.root,':')) reject("invalid output directory");
    strrchr(location,'/')[1]=0;
    enter(location);
    free(location);

    _Static_assert(SIZE_MAX==UINT64_MAX,"project binding requires 64-bit size_t");
    size_t checked=0;
    int first=1;
    char *lines;
    for (char *line=strtok_r(script,"\n",&lines);line;line=strtok_r(NULL,"\n",&lines)) {
        char *words, *args[64];
        size_t n=0;
        for (char *s=strtok_r(line," \t\r",&words);s;s=strtok_r(NULL," \t\r",&words)) {
            if (*s=='#') break;
            if (n>=64) reject("too many project arguments");
            args[n++]=s;
        }
        if (!n) continue;
        const char *op=args[0];
        if (first && !strcmp(op,"manifest") && (n==3)) {
            manifest(p.root,args[2],args[1]);
        } else if (!p.stream && !strcmp(op,"pin") && (n==3)) {
            project_input(args[2]);
            check_file(p.root,args[2],args[1],args[2]);
        } else if (!p.stream && !strcmp(op,"unit") && (n==4)) {
            unit(p.root,args[1],args[2],args[3]);
            checked+=1;
        } else if (!p.stream && !strcmp(op,"module") && (n==2)) {
            char *ext=strchr(args[1],'.');
            if (!ext || strcmp(ext,".lean")) reject("expected Module.lean");
            *ext=0;
            module_name(p.root,args[1]);
            strcpy(p.name,args[1]);
            join(p.source,p.root,p.name,".lean");
            p.stream=create(p.source);
        } else if (p.stream && p.goals.count && !strcmp(op,"audit") && (n==1)) {
            finish_module(&p,args,0);
            checked+=1;
        } else if (p.stream && *p.digest && !p.goals.count && !strcmp(op,"audit-embedded") && (n==3)) {
            finish_module(&p,args,1);
            checked+=1;
        } else if (p.stream && !*p.digest && !strcmp(op,"digest") && (n==2)) {
            check_hash(args[1]);
            strcpy(p.digest,args[1]);
        } else if (p.stream && !*p.digest && !strcmp(op,"require") && (n>=3)) {
            for (size_t i=2;i<n;++i) require(&p.goals,args[1],args[i]);
        } else if (p.stream && !*p.digest && !strcmp(op,"oblige") && (n>=4)) {
            oblige(&p,n,args);
        } else if (p.stream && !*p.digest && !strcmp(op,"newline") && (n==1)) {
            if (fputc('\n',p.stream)==EOF) reject("project write failed");
        } else if (p.stream && !*p.digest && !strcmp(op,"append") && (n==2)) {
            project_input(args[1]);
            char *text=read_text(args[1]);
            if (fputs(text,p.stream)==EOF) reject("project write failed");
            free(text);
        } else if (p.stream && !*p.digest && !strcmp(op,"flow") && (n==3)) {
            check_name(args[1],0);
            project_input(args[2]);
            host_flow(p.stream,args[1],args[2]);
        } else if (p.stream && !*p.digest && !strcmp(op,"source") && (n==3)) {
            check_name(args[1],0);
            project_input(args[2]);
            char *text=read_text(args[2]);
            quote_literal(p.stream,args[1],text);
            free(text);
        } else if (p.stream && !*p.digest && !strcmp(op,"bind") && (n==2)) {
            project_input(args[1]);
            bind_expressions(args[1],p.stream);
        } else if (!p.stream) reject("invalid project directive: %s",op);
        else if (!strcmp(op,"audit")) reject("module has no obligations or invalid audit arguments");
        else if (!strcmp(op,"audit-embedded")) reject("embedded audits need a digest and no require");
        else if (*p.digest) reject("expected audit after digest");
        else reject("invalid module directive: %s",op);
        first=0;
    }
    if (p.stream || (checked==0)) reject("incomplete verification project");
    char result[LIMIT],pending[LIMIT];
    join(result,p.root,"verified","");
    join(pending,p.root,".verified","");
    FILE *f=create(pending);
    if (fprintf(f,"%zu checked units and modules\n",checked)<0) reject("project write failed");
    close_out(f);
    if (link(pending,result)) reject("cannot publish project verification");
    if (unlink(pending)) fprintf(stderr,"clean: retained receipt copy %s\n",pending);
    free(p.root);
    free(script);
}
