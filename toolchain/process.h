#ifndef CLEAN_PROCESS_H
#define CLEAN_PROCESS_H
#include <errno.h>
#include <sys/wait.h>

static void wait_success(pid_t child,int *ok) {
    *ok=0;
    if (child<=0) return;
    int status;
    pid_t got;
    do got=waitpid(child,&status,0); while (got<0 && errno==EINTR);
    if (got!=child) return;
    if (!WIFEXITED(status)) return;
    *ok=WEXITSTATUS(status)==0;
}
#endif
