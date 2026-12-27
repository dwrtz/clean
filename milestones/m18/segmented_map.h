#ifndef CLEAN_SEGMENTED_MAP_H
#define CLEAN_SEGMENTED_MAP_H

/* Alternative implementation of the epoch_map.h API. Use one provider per
   map. A new key can require a directory and/or a segment before the
   publication threshold. On failure the map and its private cursor are
   unchanged. Overwrites never allocate. cm_collect counts retired tables,
   and only exclusive cm_destroy releases an unfinished private successor. */
#include "epoch_map.h"
#endif
