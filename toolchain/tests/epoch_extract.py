"""Compile well-typed changes and demand independent typed-profile rejection.

Never execute these negative examples. Compile them to object files outside
the extractor first. A failed compiler invocation is a failed test.
"""
import json
import re
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
import clv, mutex
from core import epoch_extract as epoch

SOURCE = "runtime/epoch_map.c"
LOCK = "checked(pthread_mutex_lock(&s->lock));"
UNLOCK = "checked(pthread_mutex_unlock(&s->lock));"
ROOT_STORE = "atomic_store_explicit(&s->root, next, memory_order_seq_cst);"
BUMP = "old->retired = atomic_fetch_add_explicit(&s->owner->clock, 1, memory_order_seq_cst);"
LOOKUP = "const bool hit = cm_lookup(guard, key, out);"
DROP = "cm_unpin(guard);"
ORDER = "memory_order_seq_cst"
CASES = [
    ("zero_clock","cm_create","&map->clock, 1","&map->clock, 0"),
    ("occupied_slot","cm_create","[i].stamp, 0","[i].stamp, 1"),
    ("short_init","cm_create","i < CM_GUARDS","i+1 < CM_GUARDS"),
    ("wrong_guard_map","cm_create","guards[i].owner = map","guards[i].owner = NULL"),
    ("wrong_shard_map","cm_create","s->owner = map","s->owner = NULL"),
    ("different_route","select_shard","map->count - 1","map->count - 2"),
    ("wrong_value_slot","read_slot","slots[i].value","slots[0].value"),
    ("shared_hint","cm_pin","_Thread_local ",""),
    ("weak_clock","cm_pin","&map->clock, "+ORDER,"&map->clock, memory_order_relaxed"),
    ("partial_pool","cm_pin","j < CM_GUARDS","j+1 < CM_GUARDS"),
    ("wrong_stride","cm_pin","hint + j","hint + 2*j"),
    ("skip_busy_check","cm_pin","empty = 0","empty = epoch"),
    ("weak_cas","cm_pin","exchange_strong","exchange_weak"),
    ("weak_cas_order","cm_pin",ORDER+", "+ORDER,"memory_order_relaxed, memory_order_relaxed"),
    ("ahead_of_clock","cm_pin","&empty, epoch","&empty, epoch+1"),
    ("wrong_guard","cm_pin","return slot;","return &map->guards[0];"),
    ("extra_effect","cm_pin","HOOK(7, epoch);","slot->owner = NULL;"),
    ("wrong_lookup_key","cm_lookup","guard->owner, key","guard->owner, key+1"),
    ("weak_root","cm_lookup",ORDER,"memory_order_relaxed"),
    ("bypass_guard","cm_lookup","!guard || !key","!guard && !key"),
    ("different_reply","cm_lookup","return read_slot","return !read_slot"),
    ("incomplete_clear","cm_unpin","stamp, 0","stamp, 1"),
    ("weak_clear","cm_unpin",ORDER,"memory_order_relaxed"),
    ("early_clear","cm_get",LOOKUP+"\n        "+DROP,DROP+"\n        "+LOOKUP),
    ("missing_clear","cm_get",DROP,""),
    ("ignore_hit","cm_get",LOOKUP,LOOKUP.replace("cm_lookup","!cm_lookup")),
    ("unlocked_fallback","cm_get",LOCK,""),
    ("missing_fallback_unlock","cm_get",UNLOCK,""),
    ("wrong_link","grow","next->older = old","next->older = NULL"),
    ("weak_publication","grow",ROOT_STORE,ROOT_STORE.replace(ORDER,"memory_order_release")),
    ("extra_bump","grow",ROOT_STORE,"if (old) { "+BUMP+" }\n    "+ROOT_STORE),
    ("missing_bump","grow",BUMP,"old->retired = 1;"),
    ("wrong_generation","grow","old->retired =","next->retired ="),
    ("weak_bump","grow",BUMP,BUMP.replace(ORDER,"memory_order_relaxed")),
    ("double_bump","grow","&s->owner->clock, 1","&s->owner->clock, 2"),
    ("writer_no_lock","cm_put",LOCK,""),
    ("short_scan","scan","i < CM_GUARDS","i+1 < CM_GUARDS"),
    ("repeat_sample","scan","guards[i]","guards[0]"),
    ("weak_sample","scan",ORDER,"memory_order_acquire"),
    ("low_sentinel","scan","SIZE_MAX","1"),
    ("count_empty","scan","stamp != 0","stamp == 0"),
    ("reverse_min","scan","stamp < low","stamp > low"),
    ("wrong_fold","scan","low = stamp;","low = stamp+1;"),
    ("wrong_threshold","cm_collect","const size_t low = scan(map);","const size_t low = scan(map)+1;"),
    ("equal_allowed","cm_collect","g->retired < low","g->retired <= low"),
    ("wrong_tag","cm_collect","g->retired < low","root->retired < low"),
    ("skip_first","cm_collect","&root->older","&root->older->older"),
    ("dangling_link","cm_collect","*link = g->older;","*link = g;"),
    ("free_current","cm_collect","free(g);","free(root);"),
    ("wrong_count","cm_collect","++freed;","--freed;"),
    ("missing_release","cm_collect",UNLOCK,""),
    ("unlocked_batch","cm_batch","        "+LOCK+"\n        do","        do"),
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
    # Preserve all operations but reverse a critical happens-before edge.
    no_store = change(original,"grow",ROOT_STORE,"")
    end = "HOOK(8, old->retired);\n    }"
    yield "bump_before_publish",change(no_store,"grow",end,end+"\n    "+ROOT_STORE)
    sample = "const size_t low = scan(map);"
    stale = change(original,"cm_collect",sample,"")
    yield "sample_before_lock",change(stale,"cm_collect",LOCK,sample+"\n        "+LOCK)
    early = change(original,"cm_collect",UNLOCK,"")
    yield "unlock_before_scan",change(early,"cm_collect",sample,UNLOCK+"\n            "+sample)
    early = change(original,"cm_get",UNLOCK,"")
    load = "Generation *g = atomic_load_explicit"
    yield "unlock_before_root",change(early,"cm_get",load,UNLOCK+"\n    "+load)


def exercise(tmp):
    (tmp/"runtime").mkdir()
    for name in ("epoch_map.h","cmap.h","batch.h",SOURCE):
        (tmp/name).write_bytes((ROOT/name).read_bytes())
    file = tmp/SOURCE
    original = file.read_text()
    ref = epoch.extract(tmp)
    file.write_text(original.replace("if (stamp != 0","if ( /* changed spacing */  stamp != 0")
                    .replace("if (!seen)","if ( !seen /* valid */ )"))
    clv.require(epoch.extract(tmp)==ref,"whitespace changed extraction")
    rejected = []
    # Resolve the immutable M14 reference once for all candidate parses.
    prior = epoch.Unit(epoch.parse(ROOT,"atomic_map.c"),False)
    for name,candidate in variants(original):
        file.write_text(candidate)
        clv.run([clv.frontend.CLANG,*mutex.CC,"-c",SOURCE,"-o","candidate.o"],tmp)
        tree = epoch.parse(tmp,"epoch_map.c")
        try:
            epoch.translate(epoch.Unit(tree,True),prior)
        except ValueError as exc:
            clv.require(str(exc),"missing diagnostic for "+name)
            rejected.append(name)
            continue
        raise ValueError("accepted "+name)
    clv.require(len(set(rejected))==len(rejected)==56,"expected 56 unique mutations")
    return dict(status="pass",extracted=clv.sha(ref.encode()),accepted=["original","comment"],
                rejected=rejected)


if __name__=="__main__":
    with TemporaryDirectory() as folder:
        print(json.dumps(exercise(Path(folder)),sort_keys=True))
