#ifndef CLEAN_INSTALL_H
#define CLEAN_INSTALL_H

static void install(const char *second,const char *target,const char *link) {
    if (rename(second,target)) reject("cannot stage bootstrap release");
    if (rename(link,"build/current")) {
        if (rename(target,second)) fprintf(stderr,"clean: retained unselected %s\n",target);
        reject("cannot select bootstrap release");
    }
    alias("build/clean","current/clean");
}
#endif
