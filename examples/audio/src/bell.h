#ifndef CL48_BELL_H
#define CL48_BELL_H

/* Created on the control thread. Only the helper waits. The publishing
   thread signals once per offer and once at shutdown. */
#ifdef __APPLE__
#include <dispatch/dispatch.h>
typedef dispatch_semaphore_t cl48_bell;

static inline int bell_init(cl48_bell *b) {
    *b=dispatch_semaphore_create(0);
    return *b ? 0 : -1;
}
static inline int bell_wait(cl48_bell *b) {
    return dispatch_semaphore_wait(*b,DISPATCH_TIME_FOREVER)!=0;
}
static inline int bell_post(cl48_bell *b) {
    /* The return value says whether a waiter woke up. */
    dispatch_semaphore_signal(*b);
    return 0;
}
static inline int bell_destroy(cl48_bell *b) {
    dispatch_release(*b);
    return 0;
}
#else
#include <errno.h>
#include <semaphore.h>
typedef sem_t cl48_bell;
static inline int bell_init(cl48_bell *b) { return sem_init(b,0,0); }
static inline int bell_wait(cl48_bell *b) {
    int rc;
    do rc=sem_wait(b); while (rc!=0 && errno==EINTR);
    return rc;
}
static inline int bell_post(cl48_bell *b) { return sem_post(b); }
static inline int bell_destroy(cl48_bell *b) { return sem_destroy(b); }
#endif
#endif
