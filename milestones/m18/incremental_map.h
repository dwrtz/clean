#ifndef CLEAN_INCREMENTAL_MAP_H
#define CLEAN_INCREMENTAL_MAP_H

/* Alternative implementation of the epoch_map.h API. Only this provider
   may operate on its handles. One private successor per shard is prepared
   before the publication threshold. cm_put may therefore report allocation
   failure earlier. Failed writes leave all visible mappings unchanged.
   cm_collect reclaims retired tables only. It never discards a partially
   prepared successor. cm_destroy also releases unpublished storage. */
#include "epoch_map.h"
#endif
