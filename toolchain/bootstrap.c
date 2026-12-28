/* Bootstrap from a single private snapshot. Each generation runs the
   public project verifier and links its checked outputs with the host.
   The final rename selects an executable and its sibling checkers together. */
#define _XOPEN_SOURCE 700
#include "internal.h"
#include <errno.h>
#include <ftw.h>
#include <stdarg.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

static char work[]="build/bootstrap.XXXXXX";
static const char *const modules[]={
    "Syntax","Lex","Parse","Program","Emit","Well","Validate","CScalar",
    "Arena","Names","ArenaOps","ArenaC","Cursor","Progress","ParserControl",
    "Visitor","VisitorSource","NativeParse",
    "Loop","LoopSource","LoopNumeric","Rounding","Proc","ProcSource",
    "Channel","ReleaseAcquire","Region","Borrow","Machine","MachineUnit","MachineSIMD","MachineCopy",
    "Elf","Flow","FlowCheck",NULL
};
static const char *const hosts[]={
    "frontend.c","loops.c","proc.c","driver.c","project.c","bind.c","machine.c","bootstrap.c",NULL
};
static const char *const inputs[]={
    "internal.h","checked.h","arena.h","cursor.h","parser.h","policy.h","bytes.h","checked.c",
    "self.clean","Contracts.lean","Bytes.lean","Policy.lean","SelfImports.lean","ParseProof.lean",
    "EmitImports.lean","EmitProof.lean","SelfProof.lean","Seal.lean",
    "AuditProof.lean","AuditImports.lean","audit.h","StreamProof.lean","InstallProof.lean",
    "PolicyMachine.lean","streams.h","install.h","flow.h","process.h",
    "FrontImports.lean","FrontProof.lean","Loops.clean","Proc.clean","Bind.clean",
    "Driver.clean","Bootstrap.clean","DriverProof.lean",
    "ProjectBindings.clean","ProjectImports.lean","ProjectProof.lean",
    "HostImports.lean","HostProof.lean",NULL
};

enum { PATH_SIZE=256 };
static const char *format_path(char *buf,const char *fmt,...) {
    va_list ap;
    va_start(ap,fmt);
    int n=vsnprintf(buf,PATH_SIZE,fmt,ap);
    va_end(ap);
    if (n<0) reject("cannot format bootstrap path");
    unsigned length=(unsigned)n;
    if (length>=PATH_SIZE) reject("bootstrap path overflow");
    return buf;
}
#define path(...) format_path((char[PATH_SIZE]){0},__VA_ARGS__)
#define command(...) run(NULL,NULL,(const char *const[]){__VA_ARGS__,NULL})

static void directory(const char *name) {
    if (!mkdir(name,0700)) return;
    struct stat st;
    if (errno!=EEXIST || lstat(name,&st) || !S_ISDIR(st.st_mode))
        reject("expected bootstrap directory %s",name);
}

static int discard(const char *name,const struct stat *st,int type,struct FTW *ftw) {
    (void)st;
    (void)type;
    (void)ftw;
    return remove(name);
}
static void cleanup(void) {
    if (nftw(work,discard,16,FTW_DEPTH|FTW_PHYS))
        fprintf(stderr,"clean: cannot remove temporary directory %s\n",work);
}

static void snapshot(const char *root) {
    directory(root);
    directory(path("%s/verify",root));
    for (size_t i=0;hosts[i];++i)
        copy_file(path("toolchain/%s",hosts[i]),path("%s/%s",root,hosts[i]));
    for (size_t i=0;inputs[i];++i)
        copy_file(path("toolchain/%s",inputs[i]),path("%s/%s",root,inputs[i]));
    for (size_t i=0;modules[i];++i)
        copy_file(path("toolchain/verify/%s.lean",modules[i]),path("%s/verify/%s.lean",root,modules[i]));
}

static void build_checker(const char *src,const char *verify) {
    directory(verify);
    if (setenv("CLEAN_VERIFY_DIR",verify,1) || setenv("LEAN_PATH",verify,1))
        reject("cannot select fresh checker modules");
    for (size_t i=0;modules[i];++i) {
        command(tool("LEAN","lean"),path("--root=%s/verify",src),"-j2","-s65536","-DwarningAsError=true",
                "-o",path("%s/%s.olean",verify,modules[i]),
                path("%s/verify/%s.lean",src,modules[i]));
    }
}

static void link_stage(const char *out,const char *native,const char *object,const char *result,const char *copy) {
    char names[sizeof hosts/sizeof *hosts][PATH_SIZE];
    const char *argv[24]={backend(),"-std=c17","-ffp-contract=off","-O2","-g0","-Wall","-Wextra",
                          "-Werror",path("%s/Scalar/%s",out,object)};
    size_t count=9;
    /* Linker arguments must outlive the conditional block and host loop. */
    char policy_object[PATH_SIZE];
    if (copy) {
        argv[count++]="-DCLEAN_OUTLINE";
        argv[count++]=format_path(policy_object,"%s/Policy/entry.o",out);
        argv[count++]=copy;
    }
    size_t capacity=sizeof argv/sizeof *argv;
    for (size_t i=0;hosts[i];++i) {
        if (count>capacity-4) reject("too many bootstrap sources");
        argv[count++]=format_path(names[i],"%s/%s",native,hosts[i]);
    }
    argv[count++]="-o";
    argv[count++]=result;
    argv[count]=NULL;
    run(NULL,NULL,argv);
}

static void check_release(const char *out,const char *file,const char *log,struct audits *goals) {
    if (setenv("LEAN_PATH",path("%s:%s",getenv("CLEAN_VERIFY_DIR"),out),1))
        reject("cannot select release imports");
    const char *args[]={tool("LEAN","lean"),"-j2","-s65536","-DwarningAsError=true",file,NULL};
    run(NULL,log,args);
    audit_log(file,log,goals);
    checker_path();
}

/* Pin the executing policy to the same proof module used in the source
   audit. The independent ELF check replays section and symbol selection. */
static void verify_policy(const char *out,const char *dir,const char *binary) {
    const char *file=path("%s/Candidate.lean",dir), *log=path("%s/machine.log",dir);
    FILE *f=fopen(file,"wx");
    if (!f) reject("cannot create policy proof");
    fputs("import Elf\nimport PolicyMachine\nset_option maxRecDepth 8192\nnamespace Release\ndef entryCode : List Nat := ",f);
    procedure_bytes(f,dir,"cl_policy",binary);
    fputs("\ntheorem policy : CLean.PolicyMachine.Certified entryCode :=\n"
          "  CLean.PolicyMachine.correct entryCode rfl\n"
          "end Release\n#print axioms Release.policy\n",f);
    if (ferror(f) || fclose(f)) reject("cannot write policy proof");
    struct audits goals={0};
    expect(&goals,"Release.elf");
    expect(&goals,"Release.policy");
    check_release(out,file,log,&goals);
    if (rename(file,path("%s/MachineProof.lean",dir))) reject("cannot release policy proof");
    puts("Verified cl_policy and matched linked code");
}

/* This gate is independent of the list of required names in self.clean.
   It reopens the inputs that will actually reach the native compiler. */
static void seal(const char *src,const char *out) {
    static const char *const fields[][2]={
        {"actualScalar","Scalar/input.c"},{"actualTags","Scalar/tokens.trace"},
        {"actualTree","Scalar/parse.trace"},{"actualC","Scalar/checked.c"},
        {"actualLean","Scalar/Definitions.lean"},{"actualBytes","Bytes/input.c"},
        {"actualBytesC","native/bytes.h"},{"actualPolicy","Policy/input.c"},
        {"actualPolicyC","native/policy.h"},{"actualFrontend","native/frontend.c"},
        {"actualCursor","native/cursor.h"},{"actualParser","native/parser.h"},
        {"actualArena","native/arena.h"},{"actualStream","native/streams.h"},
        {"actualInstall","native/install.h"},{"actualAudit","native/audit.h"},
        {"actualDriver","native/driver.c"},{"actualBootstrap","native/bootstrap.c"},
        {"actualMachine","native/machine.c"},{"actualProjectC","native/project.c"},
        {"actualLoops","native/loops.c"},{"actualProc","native/proc.c"},{"actualBind","native/bind.c"},
        {"actualFlow","native/flow.h"},{"actualInternal","native/internal.h"},
        {"actualChecked","native/checked.h"},{"actualProcess","native/process.h"}
    };
    const char *file=path("%s/Release.lean",out), *log=path("%s/release.log",out);
    FILE *f=fopen(file,"wx");
    if (!f) reject("cannot create release proof");
    fputs("import SelfProof\nimport ParseProof\nimport EmitProof\n"
          "import PolicyMachine\nimport AuditProof\nimport StreamProof\nimport InstallProof\n"
          "import Elf\nimport HostProof\nimport ProjectProof\nimport FrontProof\nimport DriverProof\n",f);
    for (size_t i=0;i<sizeof fields/sizeof *fields;++i) {
        char *text=read_text(path("%s/%s",out,fields[i][1]));
        quote_literal(f,fields[i][0],text);
        free(text);
    }
    char *body=read_text(path("%s/Seal.lean",src));
    fputs(body,f);
    free(body);
    struct audits goals={0};
    static const char *const names[]={
        "Release.verified","CLean.Self.reserve","CLean.Self.audit","CLean.Self.isolation",
        "CLean.SelfParser.sound","CLean.SelfParser.storage","CLean.SelfParser.overflow",
        "CLean.SelfParser.emit","Emitter.operators","Emitter.exact","Emitter.noShortWrite",
        "CLean.SelfParser.scanner","CLean.AuditProof.policy","CLean.AuditProof.spelling",
        "CLean.AuditProof.transcript","CLean.Streams.bounds","CLean.Streams.accepted",
        "CLean.PolicyMachine.correct","CLean.Install.success","CLean.Install.visibility","CLean.Install.retention",
        "CLean.Flow.before","CLean.Flow.completed","CLean.Host.confined","CLean.Host.paths",
        "CLean.Front.stored","CLean.Front.path","CLean.Front.token","CLean.Front.arithmetic",
        "CLean.Front.binding","CLean.Front.comparison","CLean.Driver.allocation","CLean.Driver.paths",
        "CLean.Driver.arguments","CLean.Driver.bootstrap",NULL
    };
    for (size_t i=0;names[i];++i) {
        fprintf(f,"\n#print axioms %s",names[i]);
        expect(&goals,names[i]);
    }
    fputc('\n',f);
    if (ferror(f) || fclose(f)) reject("cannot write release proof");
    check_release(out,file,log,&goals);
}

static void stage(const char *driver,const char *src,const char *out,int machine) {
    command(driver,"verify",path("%s/self.clean",src),out);
    const char *native=path("%s/native",out);
    command(driver,"arena",path("%s/arena.h",src),native);
    command(driver,"parser",path("%s/cursor.h",src),path("%s/parser.h",src),path("%s/parser",out));
    require_equal(path("%s/arena.h",src),path("%s/arena.h",native));
    require_equal(path("%s/checked.c",src),path("%s/Scalar/input.c",out));
    static const char *const parser[]={"cursor.h","parser.h",NULL};
    for (size_t i=0;parser[i];++i) {
        const char *header=path("%s/parser/%s",out,parser[i]);
        require_equal(path("%s/%s",src,parser[i]),header);
        copy_file(header,path("%s/%s",native,parser[i]));
    }
    static const char *const units[][2]={{"Bytes","bytes.h"},{"Policy","policy.h"}};
    for (size_t i=0;i<sizeof units/sizeof *units;++i) {
        require_equal(path("%s/%s",src,units[i][1]),path("%s/%s/input.c",out,units[i][0]));
        copy_file(path("%s/%s/checked.h",out,units[i][0]),path("%s/%s",native,units[i][1]));
    }
    static const char *const includes[]={"checked.h","internal.h","streams.h","install.h","audit.h","flow.h","process.h",NULL};
    for (size_t i=0;includes[i];++i)
        copy_file(path("%s/%s",src,includes[i]),path("%s/%s",native,includes[i]));
    for (size_t i=0;hosts[i];++i)
        copy_file(path("%s/%s",src,hosts[i]),path("%s/%s",native,hosts[i]));
    seal(src,out);
    command(backend(),"-std=c17","-Wall","-Wextra","-Werror","-include",path("%s/checked.h",native),
            "-fsyntax-only",path("%s/Scalar/checked.c",out));
    const char *binary=path("%s/clean",out);
    if (machine) {
        const char *unit=path("%s/Scalar",out), *candidate=path("%s/candidate",unit);
        const char *reference=path("%s/input.o",unit), *checked=path("%s/checked.o",unit);
        compile_leaf(path("%s/input.c",unit),reference);
        compile_leaf(path("%s/checked.c",unit),checked);
        require_equal(reference,checked);
        const char *bytes=path("%s/Bytes",out), *linked=path("%s/candidate",bytes);
        const char *policy=path("%s/Policy",out);
        prepare_proc(policy,"cl_policy");
        prepare_copy(bytes,"cl_copy_name_spec");
        link_stage(out,native,"checked.o",candidate,path("%s/copy.o",bytes));
        machine_unit(unit,1);
        if (rename(candidate,linked)) reject("cannot stage linked copy proof");
        machine_copy(bytes,1);
        verify_policy(out,policy,linked);
        if (rename(linked,binary)) reject("cannot release machine-checked compiler");
        return;
    }
    link_stage(out,native,"checked.o",binary,NULL);
    if (is_ftlc()) {
        const char *ref=path("%s/original",out);
        link_stage(out,native,"input.o",ref,NULL);
        require_equal(binary,ref);
    }
}

/* Compare the entire evidence tree in both directions. */
static const char *left,*right;
static int compare_entry(const char *name,const struct stat *st,int type,struct FTW *info) {
    (void)st;
    (void)info;
    const char *other=path("%s%s",right,name+strlen(left));
    struct stat peer;
    if (lstat(other,&peer)) reject("missing bootstrap product: %s",other);
    if (type==FTW_D && S_ISDIR(peer.st_mode)) return 0;
    if (type!=FTW_F || !S_ISREG(peer.st_mode)) reject("invalid bootstrap product: %s",name);
    require_equal(name,other);
    return 0;
}
static void compare(const char *from,const char *to) {
    left=from;
    right=to;
    if (nftw(from,compare_entry,16,FTW_PHYS)) reject("incomplete bootstrap comparison");
}

static void alias(const char *name,const char *target) {
    char buf[PATH_SIZE];
    ssize_t n=readlink(name,buf,sizeof buf);
    if (n>=0 && (size_t)n==strlen(target) && !memcmp(buf,target,(size_t)n)) return;
    const char *tmp=path("%s/link",work);
    if (symlink(target,tmp) || rename(tmp,name)) reject("cannot install link %s: %s",name,strerror(errno));
}

#include "install.h"

/* Public convenience paths follow the same pointer as the executable.
   Existing processes can still resolve their original checker directory. */
static void publish(const char *second,const char *verify) {
    if (rename(verify,path("%s/verify",second))) reject("cannot stage verification modules");
    directory("build/verify");
    directory("build/bytes");
    const char *generation=path(".generation-%s",strrchr(work,'.')+1);
    const char *target=path("build/%s",generation);
    const char *link=path("%s/next",work);
    struct stat st;
    if (!lstat(target,&st) || errno!=ENOENT) reject("generation already exists");
    if (!lstat("build/current",&st) && !S_ISLNK(st.st_mode)) reject("invalid release pointer");
    if (symlink(generation,link)) reject("cannot stage release pointer");
    for (size_t i=0;modules[i];++i)
        alias(path("build/verify/%s.olean",modules[i]),path("../current/verify/%s.olean",modules[i]));
    static const struct { const char *from,*to,*files[12]; } groups[]={
        {"native","",{"arena.h","ArenaCertificate.lean","arena.log","bytes.h","policy.h"}},
        {"parser","",{"cursor.h","parser.h","ParserCertificate.lean","parser.log"}},
        {"Bytes","bytes/",{"input.c","checked.h","Definitions.lean","Translation.lean",
                            "Checked.lean","translation.log","audit.log"}},
        {"Scalar","",{"input.c","tokens.trace","parse.trace","obligations.txt","checked.c",
                       "Definitions.lean","Preflight.lean","Translation.lean","translation.log",
                       "Checked.lean","audit.log"}}
    };
    for (size_t i=0;i<sizeof groups/sizeof *groups;++i)
        for (size_t j=0;groups[i].files[j];++j) {
            const char *name=groups[i].files[j];
            alias(path("build/%s%s",groups[i].to,name),
                  path("%scurrent/%s/%s",*groups[i].to?"../":"",groups[i].from,name));
        }
    install(second,target,link);
}

void clean_bootstrap(int machine) {
    directory("build");
    if (!mkdtemp(work)) reject("cannot create bootstrap directory: %s",strerror(errno));
    if (atexit(cleanup)) {
        rmdir(work);
        reject("cannot register bootstrap cleanup");
    }
    const char *src=path("%s/source",work), *verify=path("%s/verify",work);
    const char *first=path("%s/first",work), *second=path("%s/second",work);
    snapshot(src);
    build_checker(src,verify);
    stage("/proc/self/exe",src,first,machine);
    stage(path("%s/clean",first),src,second,machine);
    compare(first,second);
    compare(second,first);
    publish(second,verify);
    puts("Bootstrap passed. Both generations agree on all evidence, objects and executables.");
}
