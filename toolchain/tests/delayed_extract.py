"""Compile each mutation independently before running the M18 typed checker.

No modified native object is executed. A compiler rejection fails this test.
The checks here bypass all release pins so recompiling an old object, or
merely comparing source digests, cannot explain a typed rejection.
"""
from concurrent.futures import ThreadPoolExecutor
import json
import re
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
import clv, mutex
from core import incremental_extract as inc
from core import delayed_extract as delayed

SOURCE = "runtime/delayed_map.c"
SC = "memory_order_seq_cst"
RL = "memory_order_relaxed"
ROOT_STORE = "atomic_store_explicit(&s->root, next, memory_order_seq_cst);"
BUMP = "old->retired = atomic_fetch_add_explicit(&s->owner->clock, 1, memory_order_seq_cst);"
LAST = "transfer(s->next, g, (used - copy_at) * COPY_STEP);"
CUT = "publish(s, g, s->next, key, value);"
ALLOC = "s->next = reserve(g->cap);"
ADVANCE = "transfer(s->next, g, from);"
MIRROR = "build_entry(s->next, key, value);"
PUT = "build_entry(next, key, value);"
DATA = "atomic_store_explicit(&slot->value, value, memory_order_relaxed);"
KEY = "atomic_store_explicit(&slot->key, key, memory_order_seq_cst);"

# (name, function, original, replacement). Each edit is local to one function.
CASES = [
    ("dirty_successor","cm_create","s->next = NULL;","s->next = (Generation *)map;"),
    ("missing_successor_init","cm_create","s->next = NULL;",""),
    ("earlier_clock","cm_create","clock, 1","clock, 0"),
    ("omit_private_teardown","cm_destroy","if (s->next)\n            free(s->next);",""),
    ("inverted_teardown","cm_destroy","if (s->next)","if (!s->next)"),
    ("free_current","cm_destroy","free(s->next);","free(s->root);"),
    ("leak_tail","release_chain","Generation *older = g->older;","Generation *older = NULL;"),
    ("wrong_limit","reserve","SIZE_MAX -","(SIZE_MAX - 1) -"),
    ("wrong_header_guard","reserve","SIZE_MAX - sizeof(Generation)","SIZE_MAX - sizeof(Cell)"),
    ("wrong_stride_guard","reserve","/ sizeof(Cell)","/ sizeof(size_t)"),
    ("missing_guard_subtraction","reserve","maxcap - 1","maxcap + 1"),
    ("bad_guard","reserve","oldcap >","oldcap >="),
    ("wrong_doubling","reserve","oldcap * 2","oldcap * 3"),
    ("wrong_first_size","reserve",": 15",": 16"),
    ("short_alloc","reserve","cap * sizeof(Cell)","cap * sizeof(size_t)"),
    ("init_wrong_cap","reserve","next->cap = cap","next->cap = oldcap"),
    ("cycle","reserve","next->older = NULL","next->older = next"),
    ("reserved_retired","reserve","next->retired = 0","next->retired = 1"),
    ("shift_init_lo","initialize","i = from","i = from+1"),
    ("wrong_init_guard","initialize","from + INIT_STEP <","from + 15 <"),
    ("wrong_init_end","initialize","? from + INIT_STEP","? from + 15"),
    ("wrong_init_cap","initialize",": next->cap",": next->cap - 1"),
    ("inclusive_init_end","initialize","i < end","i <= end"),
    ("zero_wrong_key","initialize","slots[i].key","slots[0].key"),
    ("nonzero_key","initialize","key, 0","key, 1"),
    ("nonzero_value","initialize","value, 0","value, 1"),
    ("wrong_transfer_guard","transfer","from + COPY_STEP <","from + 9 <"),
    ("wrong_transfer_end","transfer","? from + COPY_STEP","? from + 7"),
    ("wrong_transfer_cap","transfer",": old->cap",": next->cap"),
    ("skip_transfer_slots","transfer","++i","i+=2"),
    ("inclusive_transfer_end","transfer","i < end","i <= end"),
    ("wrong_source","transfer","old->slots[i].key","next->slots[i].key"),
    ("copy_hole","transfer","if (k)","if (!k)"),
    ("copy_wrong_value","transfer","old->slots[i].value","old->slots[0].value"),
    ("copy_reversed","transfer","next, k, v","next, v, k"),
    ("copy_into_root","transfer","next, k, v","((void)next, old), k, v"),
    ("triggering_value","publish",PUT,"build_entry(next, value, key);"),
    ("lost_generation","publish","next->older = old","next->older = NULL"),
    ("owner_alias","publish","s->next = NULL;","s->next = next;"),
    ("weak_publication","publish",ROOT_STORE,ROOT_STORE.replace(SC,"memory_order_release")),
    ("wrong_root","publish",ROOT_STORE,ROOT_STORE.replace("next","old")),
    ("double_bump","publish","clock, 1","clock, 2"),
    ("missing_bump","publish",BUMP,"old->retired = 1;"),
    ("tag_new","publish","old->retired =","next->retired ="),
    ("weak_clock","publish",BUMP,BUMP.replace(SC,RL)),
    ("skip_count","publish","++s->used;",""),
    ("bad_probe","seek","k % cap","k % cap + 1"),
    ("unit_rounding","put_locked","g->cap + 1","g->cap - 1"),
    ("unit_divisor","put_locked","/ 8;","/ 4;"),
    ("copy_rounding","put_locked","q + COPY_DIV - 1","q + COPY_DIV"),
    ("init_rounding","put_locked","q + INIT_DIV - 1","q + INIT_DIV - 2"),
    ("copy_floor","put_locked","(q + COPY_DIV - 1)","q"),
    ("init_floor","put_locked","(q + INIT_DIV - 1)","q"),
    ("wrong_copy_divisor","put_locked","/ COPY_DIV;","/ (COPY_DIV+1);"),
    ("wrong_init_divisor","put_locked","/ INIT_DIV;","/ (INIT_DIV+1);"),
    ("copy_scale","put_locked","4 * q - copy_steps","3 * q - copy_steps"),
    ("late_copy_threshold","put_locked","4 * q - copy_steps","4 * q - copy_steps + 1"),
    ("overlap","put_locked","copy_at - init_steps","copy_at + init_steps"),
    ("late_reserve","put_locked","copy_at - init_steps","copy_at - init_steps + 1"),
    ("rename_copy","put_locked","copy_at - init_steps","4 * q - init_steps"),
    ("wrong_used","put_locked","used = s->used","used = s->used + 1"),
    ("bad_first","put_locked","first = reserve(0)","first = reserve(15)"),
    ("skip_first_init","put_locked","initialize(first, 0);",""),
    ("first_underinit","put_locked","initialize(first, 0);","initialize(first, 1);"),
    ("false_bootstrap","put_locked","NULL, first, key, value","NULL, first, value, key"),
    ("wrong_seek","put_locked","seek(g, key)","seek(g, value)"),
    ("invert_fresh","put_locked","== 0;","!= 0;"),
    ("reserve_on_update","put_locked","fresh && used == init_at","used == init_at"),
    ("miss_reservation","put_locked","used == init_at","used > init_at"),
    ("wrong_capacity","put_locked",ALLOC,"s->next = reserve(0);"),
    ("false_success","put_locked","if (!s->next)\n            return false;",
                                      "if (!s->next)\n            return true;"),
    ("premature_cut","put_locked","4 * q - 1","4 * q - 2"),
    ("cut_on_update","put_locked","fresh && used == 4","used == 4"),
    ("wrong_final_cursor","put_locked",LAST,LAST.replace("copy_at","init_at")),
    ("wrong_final_stride","put_locked",LAST,LAST.replace("COPY_STEP","COPY_STEP-1")),
    ("lost_last_slice","put_locked",LAST,""),
    ("wrong_published_generation","put_locked",CUT,CUT.replace("g, s->next","s->next, g")),
    ("precommit_new_key","put_locked",DATA,DATA+"\n        "+KEY),
    ("weak_key","put_locked",KEY,KEY.replace(SC,RL)),
    ("bad_write","put_locked",DATA,DATA.replace(", value,",", key,")),
    ("wrong_used_increment","put_locked","++s->used;","s->used += 2;"),
    ("weak_overwrite","put_locked","value, value, "+SC,"value, value, "+RL),
    ("early_copy","put_locked","used >= copy_at","used >= init_at"),
    ("late_copy","put_locked","used >= copy_at","used > copy_at"),
    ("shift_copy_origin","put_locked","from = (used - copy_at","from = (used - init_at"),
    ("wrong_copy_stride","put_locked","from = (used - copy_at) * COPY_STEP","from = (used - copy_at) * 7"),
    ("mirror_boundary","put_locked","g->slots) < from","g->slots) <= from"),
    ("wrong_displacement","put_locked","slot - g->slots","g->slots - slot"),
    ("skip_mirror","put_locked",MIRROR,""),
    ("mirror_updates_only","put_locked",MIRROR,"if (!fresh) "+MIRROR),
    ("mirror_inserts_only","put_locked",MIRROR,"if (fresh) "+MIRROR),
    ("stale_mirror","put_locked",MIRROR,MIRROR.replace("value","key")),
    ("skip_progress","put_locked",ADVANCE,"(void)from;"),
    ("overwrite_advances","put_locked","if (fresh)\n            "+ADVANCE,ADVANCE),
    ("wrong_partial_cursor","put_locked",ADVANCE,ADVANCE.replace("from","from+1")),
    ("wrong_init_phase","put_locked","used >= init_at","used > init_at"),
    ("wrong_init_origin","put_locked","used - init_at","used - copy_at"),
    ("wrong_init_stride","put_locked","* INIT_STEP);","* (INIT_STEP-1));"),
    ("no_writer_lock","cm_put","checked(pthread_mutex_lock(&s->lock));",""),
    ("wrong_reader","read_slot","slots[i].value","slots[i].key"),
    ("stale_guard","cm_lookup",SC,RL),
    ("wrong_claim","cm_pin","&empty, epoch","&empty, epoch+1"),
    ("early_reclaim","cm_collect","g->retired < low","g->retired <= low"),
    ("collect_private","cm_collect","Generation **link = &root->older;","Generation **link = &s->next;"),
    ("batch_value","apply_one","req->value","req->key"),
]


def change(original, fn, old, new):
    start = re.search(r"^[A-Za-z_][ A-Za-z_*]*\b"+fn+r"\(",original,re.M).start()
    end = original.index("\n}",start)
    body = original[start:end]
    clv.require(body.count(old)==1 and new!=old,"stale case "+fn+" "+old)
    return original[:start]+body.replace(old,new)+original[end:]


def variants(original):
    for name,fn,old,new in CASES:
        yield name,change(original,fn,old,new)
    # Preserve effects while moving them across synchronization boundaries.
    no_store = change(original,"publish",ROOT_STORE,"")
    end = "HOOK(8, old->retired);\n    }"
    yield "clock_before_root",change(no_store,"publish",end,end+"\n    "+ROOT_STORE)
    yield "transfer_after_cut",change(original,"put_locked",LAST+"\n        "+CUT,CUT+"\n        "+LAST)
    yield "late_trigger",change(no_store,"publish",PUT,ROOT_STORE+"\n    "+PUT)
    yield "publish_key_first",change(original,"put_locked",DATA+"\n        HOOK(2, key);\n        "+KEY,
                                     KEY+"\n        HOOK(2, key);\n        "+DATA)


# Force every candidate through Clang in a build where the edit is active.
# Common-path mutants rotate among the three profiles. Also inject changes
# into each compile-time branch alone, including swaps of valid divisors.
def jobs(original):
    for i,(name,source) in enumerate(variants(original)):
        yield name,source,i%3
    for i,(a,b) in enumerate(((4,2),(4,4),(2,2))):
        lines = f"#define INIT_DIV {a}\n#define COPY_DIV {b}"
        clv.require(original.count(lines)==1,"stale profile")
        for label,init,copy in (("init",6-a,b),("copy",a,6-b),("both",6-a,6-b)):
            new = f"#define INIT_DIV {init}\n#define COPY_DIV {copy}"
            yield f"{label}_div_profile_{i}",original.replace(lines,new),i
    for name,old,new,profile in [
        ("swap_init_count","q + INIT_DIV","q + COPY_DIV",0),
        ("swap_copy_count","q + COPY_DIV","q + INIT_DIV",0),
        ("swap_init_denominator","/ INIT_DIV;","/ COPY_DIV;",0),
        ("swap_copy_denominator","/ COPY_DIV;","/ INIT_DIV;",0),
        ("swap_init_step","16 * INIT_DIV","16 * COPY_DIV",0),
        ("swap_copy_step","8 * COPY_DIV","8 * INIT_DIV",0),
        ("profile_default","define CM_PROFILE 0","define CM_PROFILE 1",0),
        ("profile_selector","elif CM_PROFILE == 1","elif CM_PROFILE == 1 || CM_PROFILE == 2",2),
        ("shrink_init_step","16 * INIT_DIV","15 * INIT_DIV",1),
        ("shrink_copy_step","8 * COPY_DIV","7 * COPY_DIV",2),
    ]:
        clv.require(original.count(old)==1,"stale case "+name)
        yield name,original.replace(old,new),profile


def exercise(tmp):
    headers = ("delayed_map.h","epoch_map.h","cmap.h","batch.h")
    (tmp/"runtime").mkdir()
    for name in (*headers,SOURCE):
        (tmp/name).write_bytes((ROOT/name).read_bytes())
    file = tmp/SOURCE
    original = file.read_text()
    ref = delayed.extract(tmp)
    file.write_text(original.replace("if (fresh)","if ( /* distinct */ fresh )")
                    .replace("used - copy_at","used /* pre-write count */ - copy_at"))
    clv.require(delayed.extract(tmp)==ref,"whitespace changed extraction")
    prior = inc.Unit(inc.parse(ROOT,"incremental_map.c"))
    queue = list(jobs(original))
    clv.require(len(set(src for _,src,_ in queue))==len(queue),"duplicate mutant")
    clv.require(len(set(name for name,_,_ in queue))==len(queue),"duplicate test name")

    def attempt(job):
        name,source,profile = job
        d = tmp/name
        (d/"runtime").mkdir(parents=True)
        for h in headers:
            (d/h).write_bytes((tmp/h).read_bytes())
        (d/SOURCE).write_text(source)
        clv.run([clv.frontend.CLANG,*mutex.CC,*delayed.FLAGS[profile],"-c",SOURCE,"-o","candidate.o"],d)
        try:
            delayed.translate(delayed.parse(d,profile),prior,profile)
        except ValueError as exc:
            clv.require(str(exc),"missing diagnostic for "+name)
            return name
        raise ValueError(f"accepted {name} in profile {profile}")

    with ThreadPoolExecutor(max_workers=4) as pool:
        rejected = list(pool.map(attempt,queue))
    return dict(status="pass",extracted=clv.sha(ref.encode()),accepted=["original","comment"],
                profiles={name:i for name,_,i in queue},rejected=rejected)


if __name__=="__main__":
    with TemporaryDirectory() as folder:
        print(json.dumps(exercise(Path(folder)),sort_keys=True))
