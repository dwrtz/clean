/* Exercise the driver's real line parser and generated policy interface.
   Only file input and the fatal error exit are replaced. */
#include <assert.h>
#include <setjmp.h>
#include <stdlib.h>
#include <string.h>
#include "../internal.h"
#include "../policy.h"
#include "../audit.h"

static jmp_buf rejected;

_Noreturn void reject(const char *format,...) {
    (void)format;
    longjmp(rejected,1);
}

/* Pass the test transcript in place of a filename. audit_log owns its copy. */
char *read_text(const char *log) {
    size_t n=strlen(log)+1;
    char *copy=malloc(n);
    if (!copy) abort();
    return memcpy(copy,log,n);
}

static int accepts(const struct audits *expected,const char *log) {
    if (setjmp(rejected)) return 0;
    audit_log("Audit.lean",log,expected);
    return 1;
}

#define FREE "does not depend on any axioms"
#define LEAD "depends on axioms: ["
#define FIRST "'A.one' " FREE "\n"
#define SECOND "'A.two' " LEAD "Quot.sound, propext, Classical.choice]\n"

int main(void) {
    static const char *const good[]={
        FREE, LEAD "propext]", LEAD "Classical.choice]", LEAD "Quot.sound]",
        LEAD "Classical.choice, propext]",
        LEAD "propext, Classical.choice, Quot.sound]",
        LEAD "propext, Quot.sound, Classical.choice]",
        LEAD "Classical.choice, propext, Quot.sound]",
        LEAD "Classical.choice, Quot.sound, propext]",
        LEAD "Quot.sound, propext, Classical.choice]",
        LEAD "Quot.sound, Classical.choice, propext]"
    };
    static const char *const bad[]={
        "", FREE " ", FREE "\n", "depends on axioms:[propext]",
        LEAD, LEAD "]", LEAD "propext", LEAD "propext] ", LEAD "propext]]",
        LEAD " propext]", LEAD "propext ]", LEAD ", propext]", LEAD "propext, ]",
        LEAD "propext,Quot.sound]", LEAD "propext,  Quot.sound]",
        LEAD "propext,\tQuot.sound]", LEAD "propext; Quot.sound]",
        LEAD "sorryAx]", LEAD "propextX]", LEAD "Classical.choic]", LEAD "quot.sound]",
        LEAD "propext, sorryAx]", LEAD "propext, propext]",
        LEAD "Quot.sound, Classical.choice, Quot.sound]",
        LEAD "propext, Classical.choice, Quot.sound, propext]"
    };
    for (size_t i=0;i<sizeof good/sizeof good[0];++i) assert(permitted(good[i]));
    for (size_t i=0;i<sizeof bad/sizeof bad[0];++i) assert(!permitted(bad[i]));

    static const struct audits pair={.count=2,.names={"A.one","A.two"}};
    assert(accepts(&pair,FIRST SECOND));
    assert(!accepts(&pair,SECOND FIRST));
    assert(!accepts(&pair,FIRST FIRST));
    assert(!accepts(&pair,FIRST));
    assert(!accepts(&pair,FIRST "'A.two' " FREE));
    assert(!accepts(&pair,FIRST "'A.two' " FREE "\r\n"));
    assert(!accepts(&pair,FIRST "'A.two'  " FREE "\n"));
    assert(!accepts(&pair,FIRST "'A.two' " LEAD "propext, propext]\n"));
    assert(!accepts(&pair,FIRST "'A.two' " LEAD "sorryAx]\n"));
    assert(!accepts(&pair,FIRST SECOND FIRST));
    assert(!accepts(&pair,FIRST SECOND "\n"));
    assert(!accepts(&pair,FIRST SECOND "trailing"));

    static struct audits longest={.count=1};
    memset(longest.names[0],'x',sizeof longest.names[0]-1);
    char line[sizeof longest.names[0]+sizeof FREE+4];
    int len=snprintf(line,sizeof line,"'%s' " FREE "\n",longest.names[0]);
    assert(len>0 && (size_t)len<sizeof line && accepts(&longest,line));
    puts("Checked axiom names, delimiters, duplicates, line order and transcript length");
    return 0;
}
