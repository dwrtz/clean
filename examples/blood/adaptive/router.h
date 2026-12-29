#include "five_neon.h"
#define count_five five_first
#include "first.h"
#undef count_five
#define count_five five_pair
#include "pair.h"
#undef count_five
#define count_five five_ends
#include "endpoints.h"
#undef count_five
#include "adaptive.h"
