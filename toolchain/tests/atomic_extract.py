"""Exercise the scalar reader AST boundary independently of input pins.

Each variant must remain valid C and be rejected by the typed reader
profile before Lean is run. Compilation failure never counts as a pass.
"""
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
import clv, mutex
from core import atomic_extract

C="runtime/atomic_map.c"
CASES=[
    ("wrong_shard","key & (map->count - 1)","key | (map->count - 1)"),
    ("route_mask","key & (map->count - 1)","key & (map->count - 2)"),
    ("wrong_column","&g->slots[i].key, memory_order_seq_cst","&g->slots[i].value, memory_order_seq_cst"),
    ("wrong_slot","&g->slots[i].value, memory_order_seq_cst","&g->slots[0].value, memory_order_seq_cst"),
    ("weak_key","&g->slots[i].key, memory_order_seq_cst","&g->slots[i].key, memory_order_relaxed"),
    ("weak_value","&g->slots[i].value, memory_order_seq_cst","&g->slots[i].value, memory_order_acquire"),
    ("weak_root","&s->root, memory_order_seq_cst","&s->root, memory_order_relaxed"),
    ("wrong_probe","size_t i = key % cap;","size_t i = key & cap;"),
    ("invert_match","if (seen == key)","if (seen != key)"),
    ("nonempty_miss","if (!seen)","if (seen)"),
    ("bad_miss","if (!seen)\n            return false;","if (!seen)\n            return true;"),
    ("bad_wrap","if (++i == cap)\n            i = 0;\n    }\n    return false;",
                "if (++i == cap)\n            i = 1;\n    }\n    return false;"),
    ("post_increment","if (++i == cap)\n            i = 0;\n    }\n    return false;",
                      "if (i++ == cap)\n            i = 0;\n    }\n    return false;"),
    ("short_fuel","left = cap;","left = cap-1;"),
    ("stall_loop","--left)","++left)"),
    ("wrong_output","*out = atomic_load_explicit","out[1] = atomic_load_explicit"),
    ("drop_guard","if (!g || !key)","if (!g && !key)"),
    ("wrong_argument","read_slot(g, key, out, true)","read_slot(g, key+1, out, true)"),
    ("ignore_result","return hit;","return !hit;"),
    ("mutate_output","HOOK(1, key);","*out = key;"),
    ("extra_root_load","HOOK(1, key);","g = atomic_load_explicit(&s->root, memory_order_seq_cst);"),
    ("loop_fallback","return false; /* Unreachable","return true; /* Unreachable"),
    ("read_mutex",'#include "atomic_map.h"','#define CM_LOCKED_READ\n#include "atomic_map.h"'),
]


def exercise(tmp):
    (tmp/"runtime").mkdir()
    for filename in ("atomic_map.h","batch.h","cmap.h",C):
        (tmp/filename).write_bytes((ROOT/filename).read_bytes())
    reference=atomic_extract.emit(tmp)
    original=(tmp/C).read_text()
    (tmp/C).write_text(original.replace("if (!seen)","if ( /* whitespace */ !seen )"))
    clv.require(atomic_extract.emit(tmp)==reference,"a comment changed extraction")
    rejected=[]
    for name,old,new in CASES:
        clv.require(original.count(old)==1 and old!=new,"stale case "+name)
        (tmp/C).write_text(original.replace(old,new))
        clv.run([clv.frontend.CLANG,*mutex.CC,"-fsyntax-only",C],tmp)
        try:
            atomic_extract.emit(tmp)
        except ValueError as error:
            clv.require(str(error) and "error:" not in str(error),"unexpected error "+str(error))
            rejected.append(name)
            continue
        raise ValueError("extractor accepted "+name)
    return dict(status="pass",extracted=clv.sha(reference),accepted=["original","comment"],
                rejected=rejected)


if __name__=="__main__":
    with TemporaryDirectory() as folder:
        print(json.dumps(exercise(Path(folder)),sort_keys=True))
