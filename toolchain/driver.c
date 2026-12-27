/* Native bootstrap driver. All children receive argv directly, with no shell.
   The destination must be new. A failed build never publishes a 'clean' binary. */
#define _POSIX_C_SOURCE 200809L
#include "internal.h"
#include "checked.h"
#include "bytes.h"
#include <errno.h>
#include <fcntl.h>
#include <stdarg.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

_Noreturn void reject(const char *fmt,...) {
    va_list ap;
    fputs("clean: ",stderr);
    va_start(ap,fmt);
    vfprintf(stderr,fmt,ap);
    va_end(ap);
    fputc('\n',stderr);
    exit(1);
}

const char *tool(const char *name,const char *fallback) {
    const char *v=getenv(name);
    return v && *v ? v : fallback;
}
const char *backend(void) {
    return tool("CC",tool("FTLC","ftlc"));
}
int is_ftlc(void) {
    const char *cc=backend(), *slash=strrchr(cc,'/');
    return !strcmp(slash?slash+1:cc,"ftlc") || !strcmp(cc,tool("FTLC","ftlc"));
}
static FILE *open_file(const char *name,const char *mode) {
    FILE *f=fopen(name,mode);
    if (!f) reject("%s: %s",name,strerror(errno));
    return f;
}
static void finish(FILE *f) {
    int failed=ferror(f);
    if (fclose(f) || failed) reject("file I/O failure");
}

/* Compare full streams, including binary objects and any trailing bytes.
   Use the same operation for C output checks and bootstrap reproducibility. */
void require_equal(const char *left,const char *right) {
    FILE *a=open_file(left,"rb"), *b=open_file(right,"rb");
    unsigned char x[8192],y[8192];
    for (;;) {
        size_t n=fread(x,1,sizeof x,a), m=fread(y,1,sizeof y,b);
        if (n!=m || memcmp(x,y,n)) reject("files differ: %s and %s",left,right);
        if (n<sizeof x) break;
    }
    finish(a);
    finish(b);
}
void copy_file(const char *input,const char *output) {
    FILE *src=open_file(input,"rb"), *dst=open_file(output,"wbx");
    unsigned char buf[8192];
    size_t n;
    while ((n=fread(buf,1,sizeof buf,src)))
        if (fwrite(buf,1,n,dst)!=n) reject("cannot write %s",output);
    finish(src);
    finish(dst);
}
static char *read_sized(const char *name,size_t *length) {
    FILE *f=open_file(name,"rb");
    if (fseek(f,0,SEEK_END)) reject("cannot seek %s",name);
    long n=ftell(f);
    if (n<0 || n>4*1024*1024) reject("unsupported input size for %s",name);
    char *buf=malloc((size_t)n+1);
    if (!buf) reject("out of memory");
    rewind(f);
    if (fread(buf,1,(size_t)n,f)!=(size_t)n || memchr(buf,0,(size_t)n) ||
        fgetc(f)!=EOF) {
        free(buf);
        finish(f);
        reject("invalid text or changed input: %s",name);
    }
    finish(f);
    buf[n]=0;
    if (length) *length=(size_t)n;
    return buf;
}
char *read_text(const char *name) {
    return read_sized(name,NULL);
}
void run(const char *input,const char *output,const char *const argv[]) {
    fflush(stdout);
    pid_t pid=fork();
    if (pid<0) reject("fork: %s",strerror(errno));
    if (!pid) {
        if (input && !freopen(input,"rb",stdin)) _exit(126);
        if (output && !freopen(output,"wb",stdout)) _exit(126);
        execvp(argv[0],(char *const *)argv);
        perror(argv[0]);
        _exit(127);
    }
    int status;
    pid_t r;
    do r=waitpid(pid,&status,0); while (r<0 && errno==EINTR);
    if (r<0 || !WIFEXITED(status) || WEXITSTATUS(status)) {
        if (output) {
            char *msg=read_text(output);
            fputs(msg,stderr);
            free(msg);
        }
        reject("%s failed",argv[0]);
    }
}
static const char *directory;
static size_t path_count;
static void new_dir(const char *dir) {
    if (!*dir || *dir=='-' || *dir=='@' || strlen(dir)>1000)
        reject("invalid output directory");
    if (mkdir(dir,0700)) reject("need a fresh output directory %s: %s",dir,strerror(errno));
    path_count=0;
    directory=dir;
}
static const char *dest(const char *file) {
    static char names[32][1100];
    if (path_count==32 || strlen(file)>80) reject("internal path limit");
    char *buf=names[path_count++];
    snprintf(buf,1100,"%s/%s",directory,file);
    return buf;
}
void expect(struct audits *a,const char *name) {
    _Static_assert(sizeof a->names[0] <= 96,"increase cl_copy_name bound");
    size_t length=strlen(name);
    if (!cl_room(a->count,1,MAX_AUDITS) || length>=sizeof a->names[0])
        reject("declaration limit");
    for (size_t i=0;i<a->count;++i)
        if (!strcmp(a->names[i],name)) reject("duplicate declaration %s",name);
    cl_copy_name((unsigned char *)a->names[a->count],(const unsigned char *)name,
                 (unsigned)length+1);
    ++a->count;
}
static int permitted(const char *s) {
    if (!strcmp(s,"does not depend on any axioms")) return 1;
    const char *prefix="depends on axioms: [";
    if (strncmp(s,prefix,strlen(prefix))) return 0;
    s+=strlen(prefix);
    static const char *const ok[]={"propext","Classical.choice","Quot.sound"};
    unsigned seen=0;
    for (;;) {
        unsigned i;
        for (i=0;i<3;++i) if (!strncmp(s,ok[i],strlen(ok[i]))) break;
        if (i==3 || (seen & (1u<<i))) return 0;
        seen|=1u<<i;
        s+=strlen(ok[i]);
        if (!strcmp(s,"]")) return 1;
        if (strncmp(s,", ",2)) return 0;
        s+=2;
    }
}
static void prove(const char *file,const char *log,struct audits *a,const char *module) {
    if (!a->count) reject("no obligations");
    FILE *f=open_file(file,"a");
    fputs("\n",f);
    for (size_t i=0;i<a->count;++i)
        fprintf(f,"#print axioms %s\n",a->names[i]);
    finish(f);
    const char *output=NULL;
    char root[1110];
    if (module) {
        char name[80];
        snprintf(root,sizeof root,"--root=%s",directory);
        snprintf(name,sizeof name,"%s.lean",module);
        const char *source=dest(name);
        copy_file(file,source);
        file=source;
        snprintf(name,sizeof name,"%s.olean",module);
        output=dest(name);
    }
    const char *argv[]={tool("LEAN","lean"),"-j2","-s65536","-DwarningAsError=true",
                        file,module?root:NULL,"-o",output,NULL};
    run(NULL,log,argv);
    audit_log(file,log,a);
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
        if (strncmp(p,prefix,n) || !permitted(p+n)) {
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

#define BASE "-std=c17","-ffp-contract=off","-O2","-g0","-Wall","-Wextra","-Werror"
/* Assert a real named theorem whose statement refers to the checked definition.
   Contract strength and the user's Lean program still require review. */
static void check_statements(FILE *lean,const struct audits *a,int proc,const char *module) {
    fputs("\nopen Lean Elab Command in\nrun_cmd do\n"
          "  let env ← getEnv\n"
          "  for (fn,proof) in [",lean);
    for (size_t i=0;i<a->count;++i) {
        const char *name=a->names[i];
        fprintf(lean,"%s(`%.*s, `%s)",i?", ":"",(int)strlen(name)-5,name,name);
    }
    fputs("] do\n"
          "    let some (.thmInfo info) := env.find? proof | throwError \"required theorem {proof}\"\n"
          "    unless (info.type.find? (·.isConstOf fn)).isSome do\n"
          "      throwError \"statement of {proof} must mention {fn}\"\n",lean);
    if (proc)
        fprintf(lean,
                "    let target := info.type\n"
                "    let args := target.getAppArgs\n"
                "    unless target.getAppFn.isConstOf `CLean.Proc.Total && args.size == 4 &&\n"
                "        args[0]!.isConstOf `%s%sTranslation.program && args[1]!.isConstOf fn do\n"
                "      throwError \"expected Total Translation.program {fn} pre post\"\n",
                module?module:"",module?".":"");
}
static void compile(const char *input,const char *obj) {
    const char *argv[]={backend(),BASE,"-x","c","-c","-","-o",obj,NULL};
    run(input,NULL,argv);
}
void checker_path(void) {
    /* Resolve the installed checker next to the executable. In particular
       do not load arbitrary Lean modules from a project's build directory. */
    char sibling[1120];
    const char *modules=tool("CLEAN_VERIFY_DIR",NULL);
    if (!modules) {
        ssize_t n=readlink("/proc/self/exe",sibling,1101);
        if (n<=0 || n>1100) reject("set CLEAN_VERIFY_DIR to the trusted checker directory");
        sibling[n]=0;
        char *slash=strrchr(sibling,'/');
        if (!slash) reject("missing executable path");
        strcpy(slash+1,"verify");
        modules=sibling;
    }
    if (strlen(modules)>1100 || *modules=='-' || *modules=='@' || strchr(modules,':') ||
        setenv("LEAN_PATH",modules,1)) reject("invalid checker directory");
}
/* The frontend already restricts source names and numerals to ASCII.
   The generated Lean definitions additionally contain UTF-8 operators.
   Keep every captured file a string until the independent check passes. */
static void literal(FILE *f,const char *name,const char *s) {
    fprintf(f,"def %s := \"",name);
    for (const unsigned char *p=(const unsigned char *)s; *p; ++p) {
        if (*p=='\n') fputs("\\n",f);
        else if (*p<32 || *p==127) fprintf(f,"\\x%02x",(unsigned)*p);
        else {
            if (*p=='"' || *p=='\\') fputc('\\',f);
            fputc(*p,f);
        }
    }
    fputs("\"\n",f);
}

static void capture(FILE *f,const char *name,const char *file) {
    char *text=read_text(file);
    literal(f,name,text);
    free(text);
}

/* C owns the typed term, certificate, obligation list and both target
   files. Lean independently checks the five captured strings before any
   generated definition is elaborated. The proof repeats that check in the
   kernel and binds the proposed term and contract order to the parse. */
static void scalar_translation(const char *src,size_t length,const char *defs,
                               const char *lowered,struct audits *contracts) {
    checker_path();
    const char *trace=dest("parse.trace"), *tokens=dest("tokens.trace");
    char *term=NULL;
    size_t term_len=0;
    FILE *ast=open_memstream(&term,&term_len);
    if (!ast) reject("cannot buffer typed tree");
    FILE *c=open_file(lowered,"wx"), *lean=open_file(defs,"wx");
    FILE *tree=open_file(trace,"wx"), *tags=open_file(tokens,"wx");
    translate(src,length,c,lean,tree,tags,ast,contracts);
    finish(tags);
    finish(tree);
    finish(c);
    finish(lean);
    finish(ast);

    char *data=NULL, *decls=read_text(defs);
    size_t size=0;
    FILE *f=open_memstream(&data,&size);
    if (!f) reject("cannot buffer certificate");
    fputs("\nnamespace Translation\nset_option maxHeartbeats 32000000\n"
          "set_option maxRecDepth 16384\n\n",f);
    literal(f,"src",src);
    capture(f,"tokens",tokens);
    capture(f,"ast",trace);
    capture(f,"native",lowered);
    literal(f,"defs",decls);
    finish(f);

    const char *preflight=dest("Preflight.lean");
    f=open_file(preflight,"wx");
    fputs("import Validate\nimport Lean\n",f);
    fputs(data,f);
    fputs("open Lean Elab Command in\nrun_cmd do\n"
          "  match CLean.validate src tokens ast native defs with\n"
          "  | .error why => throwError \"translation rejected: {why}\"\n"
          "  | .ok _ => pure ()\nend Translation\n",f);
    finish(f);
    const char *cmd[]={tool("LEAN","lean"),"-j2","-s65536","-DwarningAsError=true",
                       preflight,NULL};
    run(NULL,NULL,cmd);

    struct audits a={0};
    expect(&a,"CLean.Scanned.coverage");
    expect(&a,"CLean.Marked.byteCoverage");
    expect(&a,"CLean.parseExpr_sound");
    expect(&a,"CLean.parseProgram_sound");
    expect(&a,"CLean.ParsedProgram.unitOK");
    expect(&a,"CLean.emitC_correct");
    expect(&a,"CLean.emitLean_correct");
    expect(&a,"CLean.validate_sound");
    expect(&a,"Translation.verified");
    expect(&a,"Translation.obligations");
    const char *proof=dest("Translation.lean");
    FILE *goals=open_file(dest("obligations.txt"),"wx");
    f=open_file(proof,"wx");
    fputs("import Validate\n",f);
    fputs(decls,f);
    free(decls);
    fputs(data,f);
    free(data);
    fprintf(f,"def program : List CLean.Fn := %s\n\n",term);
    free(term);
    fputs("theorem verified : CLean.Accepted src tokens ast native defs program :=\n"
          "  CLean.validate_sound (by rfl)\n\n"
          "theorem obligations : program.map (fun fn => (fn.name ++ \"_spec\", fn.params.length)) = [",f);
    for (size_t i=0;i<contracts->count;++i) {
        const char *s=contracts->names[i];
        fprintf(goals,"%s\n",s);
        fprintf(f,"%s(\"%s\", %u)",i?", ":"",s,contracts->arity[i]);
    }
    finish(goals);
    fputs("] := by rfl\n\n",f);
    for (size_t i=0;i<contracts->count;++i) {
        const char *s=contracts->names[i];
        fprintf(f,"theorem body%zu (ρ : Nat → UInt64) :\n    %.*s",i,(int)strlen(s)-5,s);
        for (unsigned j=0;j<contracts->arity[i];++j) fprintf(f," (ρ %u)",j);
        fprintf(f," = program[%zu].body.eval ρ := by rfl\n",i);
        char name[64];
        snprintf(name,sizeof name,"Translation.body%zu",i);
        expect(&a,name);
    }
    fputs("end Translation\n",f);
    finish(f);
    prove(proof,dest("translation.log"),&a,NULL);
}

static void quote_header(FILE *f,const char *name,const char *text);

/* Each definition projects a kernel from the same program used to check
   the header. Certify the names and order too, so a swapped binding cannot
   silently put the user's contract on a different function. */
static void loop_translation(const char *text,size_t length,const char *defs,
                             const char *lowered,struct audits *contracts) {
    checker_path();
    if (length>16384) reject("buffer header exceeds 16384 bytes");
    const char *proof=dest("Translation.lean");
    FILE *f=open_file(defs,"wx"), *c=open_file(lowered,"wx");
    int vector=numeric_unit(text);
    const char *kind=vector?"CLean.Vector":"CLean.Loop";
    fprintf(f,"import Lean\nimport %s\nnamespace Translation\n"
              "set_option maxHeartbeats 16000000\nset_option maxRecDepth 32768\n"
              "def program : List %ss.Function := ",vector?"LoopNumeric":"LoopSource",kind);
    translate_loops(text,length,f,c,contracts);
    fputs("\nend Translation\n",f);
    finish(c);

    struct audits audit={0};
    expect(&audit,vector?"CLean.Vector.Checked.load":"CLean.Loop.Checked.load");
    expect(&audit,vector?"CLean.Vector.Checked.store":"CLean.Loop.Checked.store");
    expect(&audit,vector?"CLean.Vector.sound":"CLean.Loop.sound");
    expect(&audit,vector?"CLean.Vectors.certify":"CLean.Loops.certify");
    if (vector) {
        expect(&audit,"CLean.Vector.Checked.lane");
        expect(&audit,"CLean.Vector.Correct.vectorize");
    }
    expect(&audit,"Translation.verified");
    expect(&audit,"Translation.bindings");
    fputs("set_option maxHeartbeats 16000000\nset_option maxRecDepth 32768\n",f);
    for (size_t i=0;i<contracts->count;++i) {
        const char *s=contracts->names[i];
        int n=(int)strlen(s)-5;
        char theorem[NAME_LEN+16];
        snprintf(theorem,sizeof theorem,"%.*s_correct",n,s);
        expect(&audit,theorem);
        fprintf(f,"def %.*s : %s.Kernel := Translation.program[%zu].kernel\n"
                  "theorem %s : %s.Correct %.*s := %s.sound (by rfl)\n",
                n,s,kind,i,theorem,kind,n,s,kind);
    }
    finish(f);

    f=open_file(proof,"wx");
    char *decls=read_text(defs), *emitted=read_text(lowered);
    fputs(decls,f);
    free(decls);
    fputs("namespace Translation\n",f);
    quote_header(f,"src",text);
    quote_header(f,"emitted",emitted);
    free(emitted);
    fprintf(f,"theorem verified : %ss.Certified src emitted program :=\n"
              "  %ss.certify (by decide +kernel) (by decide +kernel) (by rfl) (by decide +kernel)\n"
              "theorem bindings : program.map (fun f => (f.name, f.kernel)) = [",kind,kind);
    for (size_t i=0;i<contracts->count;++i) {
        const char *s=contracts->names[i];
        int n=(int)strlen(s)-5;
        fprintf(f,"%s(\"%.*s\", %.*s)",i?", ":"",n,s,n,s);
    }
    fputs("] := by rfl\nend Translation\n",f);
    finish(f);
    prove(proof,dest("translation.log"),&audit,NULL);
}

/* A checked procedure projects a body from a single program. Callees
   resolve against that same program in the execution relation. */
static void proc_translation(const char *text,size_t length,const char *defs,
                             const char *lowered,struct audits *contracts) {
    checker_path();
    FILE *f=open_file(defs,"wx"), *c=open_file(lowered,"wx");
    fputs("import Lean\nimport ProcSource\n"
          "set_option maxHeartbeats 16000000\nset_option maxRecDepth 32768\n"
          "namespace Translation\ndef program : CLean.Proc.Program := ",f);
    translate_proc(text,length,f,c,contracts);
    finish(c);
    fputs("\nend Translation\n",f);
    for (size_t i=0;i<contracts->count;++i) {
        const char *s=contracts->names[i];
        fprintf(f,"def %.*s : CLean.Proc.Stmt := Translation.program.functions[%zu].body\n",
                (int)strlen(s)-5,s,i);
    }
    finish(f);
    const char *proof=dest("Translation.lean");
    f=open_file(proof,"wx");
    char *decls=read_text(defs), *emitted=read_text(lowered);
    fputs(decls,f);
    free(decls);
    fputs("namespace Translation\n",f);
    quote_header(f,"src",text);
    quote_header(f,"emitted",emitted);
    free(emitted);
    fputs("theorem verified : CLean.Proc.Certified src emitted program :=\n"
          "  ⟨by decide +kernel, by decide +kernel, by rfl, by decide +kernel⟩\n"
          "theorem bindings : program.functions = [",f);
    for (size_t i=0;i<contracts->count;++i) {
        const char *s=contracts->names[i];
        int n=(int)strlen(s)-5;
        fprintf(f,"%s⟨\"%.*s\", %.*s⟩",i?", ":"",n,s,n,s);
    }
    fputs("] := by rfl\nend Translation\n",f);
    finish(f);
    struct audits audit={0};
    expect(&audit,"CLean.Proc.Runs.deterministic");
    expect(&audit,"CLean.Proc.Total.unique");
    expect(&audit,"CLean.Proc.Total.call");
    expect(&audit,"CLean.Proc.Total.thenDo");
    expect(&audit,"CLean.Proc.Total.whileLoop");
    expect(&audit,"Translation.verified");
    expect(&audit,"Translation.bindings");
    prove(proof,dest("translation.log"),&audit,NULL);
}

/* A static inline header alone can compile to an empty object. Take each
   address in an external constant so both comparisons include every body.
   Only these test probes use the compiler's __typeof__ extension. */
static const char *probe(const char *src,const char *file,const struct audits *a) {
    const char *path=dest(file);
    FILE *f=open_file(path,"wx");
    char *code=read_text(src);
    fputs(code,f);
    free(code);
    fputs("\n_Static_assert((unsigned)-1 == UINT32_MAX, \"need 32-bit unsigned\");\n",f);
    for (size_t i=0;i<a->count;++i) {
        const char *s=a->names[i];
        int n=(int)strlen(s)-5;
        fprintf(f,"__typeof__(&%.*s) const clean_probe_%zu = &%.*s;\n",n,s,i,n,s);
    }
    finish(f);
    return path;
}

/* FTLC -c archives source text. Compare its decoded instructions instead.
   Expose inline kernels only during this inspection so that -S cannot
   discard every body. The actual objects and host builds keep their ABI. */
static void ftlc_listing(const char *src,const char *out,int loops,const struct audits *a) {
    const char *argv[]={backend(),BASE,"-x","c","-S","-","-o",out,
                        loops?"-Dstatic=":NULL,"-Dinline=",NULL};
    run(src,NULL,argv);
    char *listing=read_text(out);
    for (size_t i=0;i<a->count;++i) {
        char label[NAME_LEN+8];
        const char *name=a->names[i];
        snprintf(label,sizeof label,"\n%.*s:\n",(int)strlen(name)-5,name);
        if (!strstr(listing,label)) reject("missing FTLC assembly for %s",name);
    }
    free(listing);
}

static int after_header(const char *src,const char *prefix) {
    static const char header[]="#include <stdint.h>\n";
    if (strncmp(src,header,sizeof header-1)) return 0;
    src+=sizeof header-1;
    return !strncmp(src+strspn(src," \t\r\n\v\f"),prefix,strlen(prefix));
}

static void build(const char *src,const char *contracts,int nhost,char **host,const char *module) {
    const char *original=dest("input.c");
    const char *spec=dest("Checked.lean"), *object=dest("checked.o");
    const char *ref=dest("input.o");
    size_t length;
    char *text=read_sized(src,&length);
    FILE *copy=open_file(original,"wx");
    fputs(text,copy);
    finish(copy);
    const char *defs=dest("Definitions.lean");
    struct audits a={0};
    const char *ext=strrchr(src,'.');
    int proc=after_header(text,"struct");
    int loops=proc || (ext && !strcmp(ext,".h")) || after_header(text,"/*@");
    const char *lowered=dest(loops?"candidate.h":"checked.c");
    if (proc) proc_translation(text,length,defs,lowered,&a);
    else if (loops) loop_translation(text,length,defs,lowered,&a);
    else scalar_translation(text,length,defs,lowered,&a);
    free(text);
    FILE *lean=open_file(spec,"wx");
    if (!loops) fputs("import Validate\nimport Progress\n",lean);
    char *decls=read_text(defs), *body=decls;
    struct audits scoped={0};
    if (module) {
        /* Only the import prelude lives outside the unit namespace. */
        while (!strncmp(body,"import ",7)) {
            char *line=strchr(body,'\n');
            if (!line) reject("invalid import prelude");
            ++line;
            fwrite(body,1,(size_t)(line-body),lean);
            body=line;
        }
        fprintf(lean,"namespace %s\n",module);
        for (size_t i=0;i<a.count;++i) {
            char name[NAME_LEN+64];
            snprintf(name,sizeof name,"%s.%s",module,a.names[i]);
            expect(&scoped,name);
        }
    }
    fputs(body,lean);
    free(decls);
    char *proof=read_text(contracts);
    fputs(proof,lean);
    free(proof);
    if (module) fprintf(lean,"\nend %s\n",module);
    struct audits *goals=module?&scoped:&a;
    check_statements(lean,goals,proc,module);
    finish(lean);
    prove(spec,dest("audit.log"),goals,module);

    /* Keep file names out of .file directives. Each compilation sees one
       immutable snapshot via stdin with identical flags. */
    compile(loops?probe(original,"input-probe.c",&a):original,ref);
    compile(loops?probe(lowered,"checked-probe.c",&a):lowered,object);
    const char *cc=backend();
    int ftlc=is_ftlc();
    if (ftlc) {
        const char *before=dest("input.s"), *after=dest("checked.s");
        ftlc_listing(original,before,loops,&a);
        ftlc_listing(lowered,after,loops,&a);
        require_equal(before,after);
    } else require_equal(ref,object);
    printf("Matched original and generated C %s for %s\n",ftlc?"listings":"objects",src);
    if (loops) {
        const char *header=dest("checked.h");
        if (rename(lowered,header)) reject("rename: %s",strerror(errno));
        lowered=header;
    }
    if (!nhost) return;
    if (nhost>64) reject("too many trusted C translation units");
    const char *argv[90]={cc,BASE};
    size_t n=0;
    while (argv[n]) ++n;
    if (loops) argv[n++]="-include";
    size_t unit=n;
    argv[n++]=loops?lowered:object;
    for (int i=0;i<nhost;++i) {
        const char *p=host[i];
        size_t len=strlen(p);
        if (*p=='-' || *p=='@' || len<3 || strcmp(p+len-2,".c"))
            reject("expected trusted .c file: %s",p);
        argv[n++]=p;
    }
    const char *tmp=dest("linked"), *bin=dest("clean");
    argv[n++]="-o";
    argv[n++]=tmp;
    argv[n]=NULL;
    run(NULL,NULL,argv);
    if (ftlc) {
        const char *baseline=dest("original-linked");
        argv[unit]=loops?original:ref;
        argv[n-1]=baseline;
        run(NULL,NULL,argv);
        require_equal(baseline,tmp);
    }
    if (rename(tmp,bin)) reject("rename: %s",strerror(errno));
    printf("Linked %s with %d trusted C units\n",bin,nhost);
}

static void add_names(struct audits *a,const char *prefix,const char *names) {
    while (*names) {
        size_t n=strcspn(names," ");
        char buf[NAME_LEN+32];
        if (strlen(prefix)+n>=sizeof buf) reject("bad audit name");
        snprintf(buf,sizeof buf,"%s%.*s",prefix,(int)n,names);
        expect(a,buf);
        names+=n;
        if (*names) ++names;
    }
}

/* Quote both headers as string data. Only the fixed theorem below is
   executable. The compilation stage receives the bytes checked here. */
static void quote_header(FILE *f,const char *name,const char *text) {
    if (strlen(text)>65536) reject("oversized header");
    fprintf(f,"def %s : String := \"",name);
    for (const unsigned char *p=(const unsigned char *)text; *p; ++p) {
        if (*p=='\n') fputs("\\n",f);
        else if (*p>=9 && *p<=13) fprintf(f,"\\x%02x",*p);
        else {
            if (*p<32 || *p>126) reject("unsupported header character");
            if (*p=='"' || *p=='\\') fputc('\\',f);
            fputc(*p,f);
        }
    }
    fputs("\"\n",f);
}
static void parser_profile(const char *cursor_file,const char *parser_file) {
    checker_path();
    char *cursor=read_text(cursor_file);
    char *parser=read_text(parser_file);
    if (strlen(cursor)>16384 || strlen(parser)>16384) reject("oversized parser header");
    const char *proof=dest("ParserCertificate.lean");
    FILE *f=open_file(proof,"wx");
    fputs("import ParserControl\nnamespace ParserCertificate\n"
          "set_option maxRecDepth 16384\nset_option maxHeartbeats 4000000\n",f);
    quote_header(f,"cursor",cursor);
    quote_header(f,"parser",parser);
    fputs("theorem verified : CLean.ParserControl.Certified cursor parser :=\n"
          "  CLean.ParserControl.certify (by rfl) (by rfl)\n"
          "end ParserCertificate\n",f);
    finish(f);
    struct audits a={0};
    add_names(&a,"CLean.Cursor.","read_guard span_guard add_exact read_safe advance_safe "
              "progress next_exact loop_safe match_safe certified");
    add_names(&a,"CLean.Progress.","run_bound loop_progress run_call call_zero call_progress "
              "run_nop run_eat run_seq run_alt run_loop prefix_bound run_iterations");
    add_names(&a,"CLean.ParserControl.","safe positive iteration_bound expr_progress "
              "advance_step literal_step eof certify");
    expect(&a,"ParserCertificate.verified");
    prove(proof,dest("parser.log"),&a,NULL);
    f=open_file(dest("cursor.h"),"wx");
    fputs(cursor,f);
    finish(f);
    f=open_file(dest("parser.h"),"wx");
    fputs(parser,f);
    finish(f);
    free(cursor);
    free(parser);
}

/* The capacity is the only free parameter of the bounded record profile.
   Replay the exact header as data in Lean, including all declarations and
   layout. The header made available to the compiler is the captured copy. */
static void arena(const char *input) {
    checker_path();
    char *text=read_text(input);
    const char *key="#define CL_CAPACITY ";
    const char *p=strstr(text,key);
    if (!p || strlen(text)>16384) reject("invalid arena header");
    p+=strlen(key);
    char *end;
    errno=0;
    unsigned long capacity=strtoul(p,&end,10);
    if (*p<'1' || *p>'9' || errno || !capacity || capacity>UINT32_MAX || *end!='u')
        reject("invalid arena capacity");

    const char *proof=dest("ArenaCertificate.lean");
    FILE *f=open_file(proof,"wx");
    fputs("import ArenaC\nnamespace ArenaCertificate\n"
          "set_option maxRecDepth 8192\n"
          "def header : String := \"",f);
    for (const unsigned char *ch=(const unsigned char *)text; *ch; ++ch) {
        if (*ch=='\n') fputs("\\n",f);
        else if (*ch>=32 && *ch<=126 && *ch!='"' && *ch!='\\') fputc(*ch,f);
        else reject("unsupported arena header character");
    }
    fprintf(f,"\"\ntheorem verified : CLean.ArenaC.Certified header %lu :=\n"
              "  CLean.ArenaC.certify (by unfold CLean.Arena.Capacity; decide) (by rfl)\n"
              "end ArenaCertificate\n",capacity);
    finish(f);
    struct audits a={0};
    add_names(&a,"CLean.Arena.","reset_valid get_safe get_none store_safe store_preserves "
              "store_read store_prefix walk_rank walk_safe walk_complete walk_trace walk_stable");
    add_names(&a,"CLean.ArenaC.","checkStore checkGet write_index append_eq lookup_eq "
              "runEdges_eq traverse_eq certify");
    add_names(&a,"CLean.Names.","put_safe put_prefix define_safe lookup_safe identifier "
              "define_valid lookup_valid certified");
    expect(&a,"ArenaCertificate.verified");
    prove(proof,dest("arena.log"),&a,NULL);
    const char *snapshot=dest("input.h");
    f=open_file(snapshot,"wx");
    fputs(text,f);
    finish(f);
    free(text);
    const char *cmd[]={backend(),BASE,"-x","c-header","-fsyntax-only",snapshot,NULL};
    run(NULL,NULL,cmd);
    if (rename(snapshot,dest("arena.h"))) reject("rename: %s",strerror(errno));
    printf("Checked record arena with %lu slots\n",capacity);
}
void build_unit(const char *dir,const char *module,const char *src,const char *proof) {
    new_dir(dir);
    build(src,proof,0,NULL,module);
}
int main(int argc,char **argv) {
    if (argc==2 && !strcmp(argv[1],"bootstrap")) {
        clean_bootstrap();
    } else if (argc>=5 && !strcmp(argv[1],"build")) {
        new_dir(argv[4]);
        build(argv[2],argv[3],argc-5,argv+5,NULL);
    } else if (argc==5 && !strcmp(argv[1],"machine")) {
        if (setenv("CC",tool("HOST_CC","gcc"),1)) reject("cannot select ELF backend");
        new_dir(argv[4]);
        build(argv[2],argv[3],0,NULL,NULL);
        machine_check(argv[4]);
    } else if (argc==5 && !strcmp(argv[1],"parser")) {
        new_dir(argv[4]);
        parser_profile(argv[2],argv[3]);
    } else if (argc==4 && !strcmp(argv[1],"arena")) {
        new_dir(argv[3]);
        arena(argv[2]);
    } else if (argc==4 && !strcmp(argv[1],"verify")) {
        verify_project(argv[2],argv[3]);
    } else if (argc==5 && !strcmp(argv[1],"bind")) {
        bind_file(argv[2],argv[3],argv[4]);
    } else {
        fputs("usage: clean bootstrap\n"
              "       clean build CHECKED.c|BUFFERS.h CONTRACTS.lean NEW_DIR [TRUSTED.c ...]\n"
              "       clean machine SOURCE.c CONTRACTS.lean NEW_DIR\n"
              "       clean arena HEADER.h NEW_DIR\n"
              "       clean parser CURSOR.h PARSER.h NEW_DIR\n"
              "       clean verify PROJECT.clean NEW_DIR\n"
              "       clean bind PROJECT_DIR BINDINGS.clean OUTPUT.lean\n",stderr);
        return 2;
    }
    return 0;
}
