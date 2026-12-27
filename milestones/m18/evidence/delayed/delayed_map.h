#ifndef CLEAN_DELAYED_MAP_H
#define CLEAN_DELAYED_MAP_H

/* Contiguous incremental resize with deferred reservation. Link one
   implementation. Compile the provider with CM_PROFILE=0 (64/16, default),
   1 (64/32), or 2 (32/16). A new key may fail before publication when
   the successor is first reserved. Retry preserves all prior progress.
   Overwrites do not allocate. Use cm_destroy only after quiescence. */
#include "epoch_map.h"
#endif
