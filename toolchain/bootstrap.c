/* The running compiler builds its successor, which repeats the complete
   bootstrap checks on the same sources. Only the second compiler is installed. */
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
    "Syntax","Lex","Parse","Program","Emit","Well","Validate",
    "Arena","Names","ArenaOps","ArenaC","Cursor","Progress","ParserControl",
    "Loop","LoopSource","LoopNumeric","Proc","ProcSource","Channel","Region","Borrow","Machine",NULL
};

/* Every path is relative to the repository root, with components from
   the fixed build manifest. Each expansion owns its own block-local buffer. */
enum { PATH_SIZE=192 };
static const char *format_path(char *buf,const char *fmt,...) {
    va_list ap;
    va_start(ap,fmt);
    int n=vsnprintf(buf,PATH_SIZE,fmt,ap);
    va_end(ap);
    if (n<0 || n>=PATH_SIZE) reject("bootstrap path overflow");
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

static void build_checker(const char *verify) {
    directory(verify);
    if (setenv("CLEAN_VERIFY_DIR",verify,1) || setenv("LEAN_PATH",verify,1))
        reject("cannot select fresh checker modules");
    for (size_t i=0;modules[i];++i) {
        command(tool("LEAN","lean"),"--root=toolchain/verify","-j2","-DwarningAsError=true",
                "-o",path("%s/%s.olean",verify,modules[i]),
                path("toolchain/verify/%s.lean",modules[i]));
    }
}

static void stage(const char *driver,const char *out) {
    const char *sources=path("%s-arena",out);
    const char *parser=path("%s-parser",out);
    const char *bytes=path("%s-bytes",out);
    command(driver,"arena","toolchain/arena.h",sources);
    require_equal("toolchain/arena.h",path("%s/arena.h",sources));
    command(driver,"parser","toolchain/cursor.h","toolchain/parser.h",parser);
    require_equal("toolchain/cursor.h",path("%s/cursor.h",parser));
    require_equal("toolchain/parser.h",path("%s/parser.h",parser));
    command(driver,"build","toolchain/bytes.h","toolchain/Bytes.lean",bytes);
    require_equal("toolchain/bytes.h",path("%s/input.c",bytes));

    /* Keep quoted includes beside the copies compiled in this stage.
       In particular driver.c uses the regenerated, checked byte loops. */
    copy_file(path("%s/checked.h",bytes),path("%s/bytes.h",sources));
    copy_file(path("%s/cursor.h",parser),path("%s/cursor.h",sources));
    copy_file(path("%s/parser.h",parser),path("%s/parser.h",sources));
    static const char *const units[]={"frontend.c","loops.c","proc.c","driver.c","internal.h","checked.h",NULL};
    for (size_t i=0;units[i];++i)
        copy_file(path("toolchain/%s",units[i]),path("%s/%s",sources,units[i]));
    command(driver,"build","toolchain/checked.c","toolchain/Contracts.lean",out,
            path("%s/frontend.c",sources),path("%s/loops.c",sources),path("%s/proc.c",sources),
            path("%s/driver.c",sources),
            "toolchain/project.c","toolchain/bind.c","toolchain/machine.c","toolchain/bootstrap.c");
    command(backend(),"-std=c17","-Wall","-Wextra","-Werror",
            "-include",path("%s/checked.h",sources),"-fsyntax-only",path("%s/checked.c",out));
}

static void publish(const char *from,const char *to) {
    if (rename(from,to)) reject("cannot install %s: %s",to,strerror(errno));
}

/* A null destination marks comparison-only files. Finish all comparisons
   before modifying any installed artifacts, and replace clean last. */
static void products(int install) {
    static const struct {
        const char *suffix,*target;
        const char *files[12];
    } groups[]={
        {"-arena","build",{"arena.h","ArenaCertificate.lean","arena.log","bytes.h"}},
        {"-parser","build",{"cursor.h","parser.h","ParserCertificate.lean","parser.log"}},
        {"-bytes","build/bytes",{"input.c","checked.h","Definitions.lean","Translation.lean",
                                 "Checked.lean","translation.log","audit.log"}},
        {"","build",{"input.c","tokens.trace","parse.trace","obligations.txt","checked.c",
                     "Definitions.lean","Preflight.lean","Translation.lean","translation.log",
                     "Checked.lean","audit.log"}},
        {"-bytes",NULL,{"input.o","checked.o"}},
        {"",NULL,{"input.o","checked.o","clean"}}
    };
    for (size_t i=0;i<sizeof groups/sizeof *groups;++i) {
        const char *suffix=groups[i].suffix,*target=groups[i].target;
        for (size_t j=0;groups[i].files[j];++j) {
            const char *name=groups[i].files[j];
            const char *second=path("%s/second%s/%s",work,suffix,name);
            if (!install) require_equal(path("%s/first%s/%s",work,suffix,name),second);
            else if (target) publish(second,path("%s/%s",target,name));
        }
    }
}

void clean_bootstrap(void) {
    directory("build");
    if (!mkdtemp(work)) reject("cannot create bootstrap directory: %s",strerror(errno));
    if (atexit(cleanup)) {
        rmdir(work);
        reject("cannot register bootstrap cleanup");
    }
    const char *verify=path("%s/verify",work);
    build_checker(verify);
    /* In a directly forked child /proc/self/exe still names this executable,
       even when the installed binary itself initiated the rebuild. */
    stage("/proc/self/exe",path("%s/first",work));
    stage(path("%s/first/clean",work),path("%s/second",work));
    products(0);
    directory("build/verify");
    directory("build/bytes");
    for (size_t i=0;modules[i];++i)
        publish(path("%s/%s.olean",verify,modules[i]),path("build/verify/%s.olean",modules[i]));
    products(1);
    publish(path("%s/second/clean",work),"build/clean");
    puts("Bootstrap passed. Successive generated C, Lean, audits, objects and executables agree.");
}
