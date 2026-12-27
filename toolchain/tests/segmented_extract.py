"""Compile each mutation independently before running the M17 typed checker.

No modified native object is executed. A compiler rejection fails this test.
The checks here bypass all release pins so recompiling an old object, or
merely comparing source digests, cannot explain a typed rejection.
"""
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
from core import segmented_extract as seg

SOURCE = "runtime/segmented_map.c"
SC = "memory_order_seq_cst"
RL = "memory_order_relaxed"
ROOT_STORE = "atomic_store_explicit(&s->root, next, memory_order_seq_cst);"
BUMP = "old->retired = atomic_fetch_add_explicit(&s->owner->clock, 1, memory_order_seq_cst);"
LAST = "transfer(s->next, g, (used - copy_at) * COPY_STEP);"
CUT = "publish(s, g, s->next, key, value);"
ALLOC = "s->next = begin(g->cap);"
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
    ("omit_private_teardown","cm_destroy","if (s->next)\n            dispose(s->next);",""),
    ("inverted_teardown","cm_destroy","if (s->next)","if (!s->next)"),
    ("free_current","cm_destroy","dispose(s->next);","dispose(s->root);"),
    ("leak_tail","release_chain","Generation *older = g->older;","Generation *older = NULL;"),
    ("leak_private_segments","cm_destroy","dispose(s->next);","free(s->next);"),
    ("leak_frozen_segments","release_chain","dispose(g);","free(g);"),
    ("leak_retired_segments","cm_collect","dispose(g);","free(g);"),
    ("dispose_wrong_generation","cm_collect","dispose(g);","dispose(root);"),
    ("skip_first_segment","dispose","j = 0","j = 1"),
    ("dispose_one_past","dispose","j < g->attached","j <= g->attached"),
    ("dispose_unbuilt","dispose","j < g->attached","j < g->cap"),
    ("dispose_twice","dispose","segments[j]","segments[0]"),
    ("dispose_gap","dispose","++j","j += 2"),
    ("leak_directory","dispose","free(g);",""),
    ("leak_segment","dispose","free(g->segments[j]);","(void)j;"),
    ("block_stride","cell","i / 1024","i / 512"),
    ("offset_stride","cell","i % 1024","i % 512"),
    ("reverse_offset","cell","i % 1024","1024 % i"),
    ("wrong_block_op","cell","i / 1024","i % 1024"),
    ("wrong_offset_op","cell","i % 1024","i / 1024"),
    ("shift_cell","cell","[i % 1024]","[i % 1024 + 1]"),
    ("shift_probe_read","read_slot","key % cap","key % cap + 1"),
    ("short_probe","read_slot","left = cap","left = cap - 1"),
    ("wrong_reader","read_slot","cell(g, i)->value","cell(g, i)->key"),
    ("wrong_read_index","read_slot","cell(g, i)->key","cell(g, key)->key"),
    ("weak_read_key","read_slot","key, "+SC,"key, "+RL),
    ("weak_read_value","read_slot","value, "+SC,"value, "+RL),
    ("wrong_wrap","read_slot","++i == cap","++i > cap"),
    ("bad_probe","seek","k % cap","k % cap + 1"),
    ("wrong_probe_slot","seek","cell(g, i)","cell(g, k)"),
    ("skip_matched_key","seek","key == k","key != k"),
    ("return_wrong_index","seek","return i;","return k;"),
    ("seek_skip_zero","seek","i = 0;","i = 1;"),
    ("build_seek_wrong_key","build_entry","seek(g, k)","seek(g, v)"),
    ("build_alias","build_entry","seek(g, k)","seek(g, k) % 1024"),
    ("build_corrupt_value","build_entry","value, v,","value, v + 1,"),
    ("wrong_limit","reserve","SIZE_MAX -","(SIZE_MAX - 1) -"),
    ("wrong_header_guard","reserve","SIZE_MAX - sizeof(Generation)","SIZE_MAX - sizeof(Cell)"),
    ("wrong_stride_guard","reserve","/ sizeof(Cell)","/ sizeof(size_t)"),
    ("missing_guard_subtraction","reserve","maxcap - 1","maxcap + 1"),
    ("bad_guard","reserve","oldcap >","oldcap >="),
    ("wrong_doubling","reserve","oldcap * 2","oldcap * 3"),
    ("wrong_first_size","reserve",": 15",": 16"),
    ("missing_tail_block","reserve","cap + 1023","cap + 1022"),
    ("directory_stride","reserve","/ 1024","/ 1025"),
    ("short_alloc","reserve","count * sizeof(Cell *)","count * sizeof(unsigned)"),
    ("missing_header","reserve","sizeof(Generation) + count","count"),
    ("reserved_attached","reserve","next->attached = 0","next->attached = 1"),
    ("init_wrong_cap","reserve","next->cap = cap","next->cap = oldcap"),
    ("cycle","reserve","next->older = NULL","next->older = next"),
    ("reserved_retired","reserve","next->retired = 0","next->retired = 1"),
    ("wrong_boundary","initialize","from % 1024","from % 512"),
    ("invert_boundary","initialize","% 1024 == 0","% 1024 != 0"),
    ("short_tail","initialize","next->cap - from","next->cap - from - 1"),
    ("wrong_tail_guard","initialize","left < 1024","left > 1024"),
    ("short_tail_count","initialize","? left :","? left - 1 :"),
    ("short_block_count","initialize",": 1024;",": 1023;"),
    ("short_block_bytes","initialize","count * sizeof(Cell)","count * sizeof(Cell *)"),
    ("segment_false_success","initialize","return false;","return true;"),
    ("ignore_segment_oom","initialize","if (!part)","if (part)"),
    ("wrong_segment_index","initialize","segments[from / 1024]","segments[from % 1024]"),
    ("misplaced_segment","initialize","segments[from / 1024]","segments[from / 1024 + 1]"),
    ("install_null","initialize","] = part;","] = NULL;"),
    ("omit_attach","initialize","++next->attached;",""),
    ("overcount_attach","initialize","++next->attached;","next->attached += 2;"),
    ("shift_init_lo","initialize","i = from","i = from+1"),
    ("wrong_init_guard","initialize","from + INIT_STEP <","from + 63 <"),
    ("wrong_init_end","initialize","? from + INIT_STEP","? from + 63"),
    ("wrong_init_cap","initialize",": next->cap",": next->cap - 1"),
    ("inclusive_init_end","initialize","i < end","i <= end"),
    ("zero_wrong_key","initialize","cell(next, i)->key","cell(next, 0)->key"),
    ("nonzero_key","initialize","key, 0","key, 1"),
    ("nonzero_value","initialize","value, 0","value, 1"),
    ("initialize_reports_failure","initialize","return true;","return false;"),
    ("wrong_reserve_capacity","begin","reserve(oldcap)","reserve(oldcap+1)"),
    ("skip_first_init","begin","next && !initialize(next, 0)","!next"),
    ("first_underinit","begin","initialize(next, 0)","initialize(next, 1)"),
    ("no_null_shortcircuit","begin","next && !initialize","!initialize"),
    ("lost_rollback","begin","free(next);",""),
    ("dangling_directory","begin","return NULL;","return next;"),
    ("wrong_transfer_guard","transfer","from + COPY_STEP <","from + 31 <"),
    ("wrong_transfer_end","transfer","? from + COPY_STEP","? from + 31"),
    ("wrong_transfer_cap","transfer",": old->cap",": next->cap"),
    ("skip_transfer_slots","transfer","++i","i+=2"),
    ("inclusive_transfer_end","transfer","i < end","i <= end"),
    ("wrong_source","transfer","cell(old, i)->key","cell(next, i)->key"),
    ("copy_hole","transfer","if (k)","if (!k)"),
    ("copy_wrong_value","transfer","cell(old, i)->value","cell(old, 0)->value"),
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
    ("unit_rounding","put_locked","g->cap + 1","g->cap - 1"),
    ("unit_divisor","put_locked","/ 8;","/ 4;"),
    ("round_span_down","put_locked","q + 3","q + 2"),
    ("halve_span","put_locked","(q + 3) / 4","(q + 3) / 8"),
    ("wrong_init_deadline","put_locked","init_at = 4 * q","init_at = 3 * q"),
    ("wrong_init_duration","put_locked","2 * span","3 * span"),
    ("wrong_copy_deadline","put_locked","copy_at = 4 * q","copy_at = 5 * q"),
    ("wrong_copy_duration","put_locked","copy_at = 4 * q - span","copy_at = 4 * q - q"),
    ("wrong_used","put_locked","used = s->used","used = s->used + 1"),
    ("bad_first","put_locked","first = begin(0)","first = begin(15)"),
    ("skip_first_clear","put_locked","first = begin(0)","first = reserve(0)"),
    ("false_bootstrap","put_locked","NULL, first, key, value","NULL, first, value, key"),
    ("wrong_seek","put_locked","seek(g, key)","seek(g, value)"),
    ("invert_fresh","put_locked","== 0;","!= 0;"),
    ("skip_writer_cell","put_locked","cell(g, index)","cell(g, index + 1)"),
    ("reserve_on_update","put_locked","fresh && used >= init_at","used >= init_at"),
    ("miss_reservation","put_locked","used == init_at","used > init_at"),
    ("wrong_capacity","put_locked",ALLOC,"s->next = begin(0);"),
    ("partial_generation","put_locked",ALLOC,"s->next = reserve(g->cap);"),
    ("false_success","put_locked","if (!s->next)\n                return false;",
                                  "if (!s->next)\n                return true;"),
    ("late_init","put_locked","used >= init_at","used > init_at"),
    ("extra_init","put_locked","used < copy_at","used <= copy_at"),
    ("wrong_init_target","put_locked","initialize(s->next","initialize(g"),
    ("wrong_init_origin","put_locked","used - init_at","used - copy_at"),
    ("wrong_init_stride","put_locked","* INIT_STEP","* COPY_STEP"),
    ("drop_segment_failure","put_locked","else if (!initialize","else if (initialize"),
    ("premature_cut","put_locked","4 * q - 1","4 * q - 2"),
    ("cut_on_update","put_locked","fresh && used == 4","used == 4"),
    ("wrong_final_cursor","put_locked",LAST,LAST.replace("copy_at","init_at")),
    ("wrong_final_stride","put_locked",LAST,LAST.replace("COPY_STEP","31")),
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
    ("wrong_copy_stride","put_locked","from = (used - copy_at) * COPY_STEP",
                                      "from = (used - copy_at) * INIT_STEP"),
    ("mirror_boundary","put_locked","index < from","index <= from"),
    ("wrong_displacement","put_locked","index < from","index % 1024 < from"),
    ("skip_mirror","put_locked",MIRROR,""),
    ("mirror_updates_only","put_locked",MIRROR,"if (!fresh) "+MIRROR),
    ("mirror_inserts_only","put_locked",MIRROR,"if (fresh) "+MIRROR),
    ("stale_mirror","put_locked",MIRROR,MIRROR.replace("value","key")),
    ("skip_progress","put_locked",ADVANCE,"(void)from;"),
    ("overwrite_advances","put_locked","if (fresh)\n            "+ADVANCE,ADVANCE),
    ("wrong_partial_cursor","put_locked",ADVANCE,ADVANCE.replace("from","from+1")),
    ("no_writer_lock","cm_put","checked(pthread_mutex_lock(&s->lock));",""),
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
    yield "early_benchmark_mode","#define CM_EARLY 1\n"+original
    yield "partial_count_width",original.replace("size_t attached;","unsigned attached;")
    yield "second_entry_point",original+"\nvoid clear_draft(Generation *draft) { dispose(draft); }\n"
    yield "shared_cursor",original+"\nsize_t cursor;\n"
    # Preserve effects while moving them across synchronization boundaries.
    no_store = change(original,"publish",ROOT_STORE,"")
    end = "HOOK(8, old->retired);\n    }"
    yield "clock_before_root",change(no_store,"publish",end,end+"\n    "+ROOT_STORE)
    yield "transfer_after_cut",change(original,"put_locked",LAST+"\n        "+CUT,CUT+"\n        "+LAST)
    yield "late_trigger",change(no_store,"publish",PUT,ROOT_STORE+"\n    "+PUT)
    yield "publish_key_first",change(original,"put_locked",DATA+"\n        HOOK(2, key);\n        "+KEY,
                                     KEY+"\n        HOOK(2, key);\n        "+DATA)

    attach = "++next->attached;"
    no_count = change(original,"initialize",attach,"")
    yield "attach_before_check",change(no_count,"initialize","if (!part)",attach+"\n        if (!part)")
    install = "next->segments[from / 1024] = part;"
    no_install = change(original,"initialize",install,"")
    yield "install_before_check",change(no_install,"initialize","if (!part)",install+"\n        if (!part)")
    # A failed later slice must leave both the current map and its cursor intact.
    start = original.index("    if (fresh && used >= init_at")
    end = original.index("    if (fresh && used == 4",start)
    target = original.index("    if (used >= copy_at)",end)
    yield "allocate_after_commit",original[:start]+original[end:target]+original[start:end]+original[target:]


def exercise(tmp):
    (tmp/"runtime").mkdir()
    for name in ("segmented_map.h","epoch_map.h","cmap.h","batch.h",SOURCE):
        (tmp/name).write_bytes((ROOT/name).read_bytes())
    file = tmp/SOURCE
    original = file.read_text()
    ref = seg.extract(tmp)
    file.write_text(original.replace("if (fresh)","if ( /* distinct */ fresh )")
                    .replace("used - copy_at","used /* pre-write count */ - copy_at"))
    clv.require(seg.extract(tmp)==ref,"whitespace changed extraction")
    rejected = []
    prior = inc.Unit(seg.parse(ROOT,"incremental_map.c"))
    seen = {clv.sha(original.encode())}
    for name,candidate in variants(original):
        digest = clv.sha(candidate.encode())
        clv.require(digest not in seen,"repeated or ineffective change "+name)
        seen.add(digest)
        file.write_text(candidate)
        clv.run([clv.frontend.CLANG,*mutex.CC,"-c",SOURCE,"-o","candidate.o"],tmp)
        tree = seg.parse(tmp,"segmented_map.c")
        try:
            seg.translate(seg.Unit(tree),prior)
        except ValueError as exc:
            clv.require(str(exc),"missing diagnostic for "+name)
            rejected.append(name)
            continue
        raise ValueError("accepted "+name)
    clv.require(len(set(rejected))==len(rejected)==len(CASES)+11,"repeated mutation")
    return dict(status="pass",extracted=clv.sha(ref.encode()),accepted=["original","comment"],
                rejected=rejected)


if __name__=="__main__":
    with TemporaryDirectory() as folder:
        print(json.dumps(exercise(Path(folder)),sort_keys=True))
