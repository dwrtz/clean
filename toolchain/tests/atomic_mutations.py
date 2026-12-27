"""M14 release integrity. Never run the changed C implementations."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from clv import require
from tests.mutations import PROJECT,copy_verifier,edit
BUNDLE=Path("evidence/atomic")
C="runtime/atomic_map.c"
CHANGES=[
    ("key_first",C,"atomic_store_explicit(&slot->value, value, memory_order_relaxed);",
                   "atomic_store_explicit(&slot->key, key, memory_order_seq_cst);"),
    ("weak_root_store",C,"next, memory_order_seq_cst);","next, memory_order_relaxed);"),
    ("weak_key_store",C,"key, memory_order_seq_cst);\n    ++s->used;","key, memory_order_relaxed);\n    ++s->used;"),
    ("weak_overwrite",C,"value, memory_order_seq_cst);\n        return true;","value, memory_order_relaxed);\n        return true;"),
    ("early_free",C,"next->older = old;","next->older = NULL; free(old);"),
    ("lose_tail",C,"g->older = NULL;","g->older = retired;"),
    ("wrong_width",C,"old->cap * 2 + 1","old->cap + 1"),
    ("bad_migration",C,"build_entry(next, k, v);","build_entry(next, k, key);"),
    ("broken_threshold",C,"s->used >= g->cap / 2","s->used > g->cap"),
    ("double_allow",C,"CM_BATCH_MAX == 64","CM_BATCH_MAX == 65"),
    ("weak_reader",C,"&g->slots[i].key, memory_order_seq_cst","&g->slots[i].key, memory_order_relaxed"),
    ("changed_order","core/AtomicHistory.lean","start ≤ root","start < root"),
    ("no_bound","core/AtomicProbe.lean","theorem probe_room","theorem gone"),
    ("no_close","core/AtomicLifetime.lean","theorem close_exact","theorem gone"),
    ("profile","atomic.json","cm_get","cm_put"),
    ("extractor","core/atomic_extract.py","expected an atomic load","edited"),
    ("changed_worker","projects/table/unit.c","out[0] = t->values[i];","out[0] = t->values[0];"),
]

def run(tmp):
    base=tmp/"base"
    copy_verifier(base)
    jobs=[]
    for label,name,before,after in CHANGES:
        d=shutil.copytree(base,tmp/label)
        edit(d/name,before,after)
        jobs.append((d,"verify"))
    for name in ["atomic_map.o","atomic_map.c","atomic_map.h","Checked.lean","Reader.lean",
                 "dispatch.o","receipt.json","extra","missing"]:
        d=shutil.copytree(base,tmp/("tamper_"+name))
        out=shutil.copytree(ROOT/BUNDLE,d/BUNDLE)
        if name=="extra":
            (out/"unknown").touch()
        elif name=="missing":
            (out/"dispatch.o").unlink()
        elif name=="receipt.json":
            (out/name).write_text("{}")
        else:
            raw=bytearray((out/name).read_bytes())
            raw[len(raw)//2]^=1
            (out/name).write_bytes(raw)
        jobs.append((d,"replay"))
    # A clean CLI emit control must recover the exact assembled proof.
    expected=(ROOT/BUNDLE/"Checked.lean").read_bytes()
    got=subprocess.check_output([sys.executable,"-B","atomic.py","emit",str(PROJECT)],cwd=base,timeout=60)
    require(got==expected,"clean emission differs")
    def attempt(job):
        d,mode=job
        dest=BUNDLE if mode=="replay" else Path("new")
        r=subprocess.run([sys.executable,"-B","atomic.py",mode,str(PROJECT),"--out",str(dest)],
                         cwd=d,text=True,capture_output=True,timeout=180)
        require(r.returncode==1 and not r.stdout and r.stderr.startswith("REJECTED ") and
                not any(word in r.stderr.lower() for word in
                        ("timeout","timed out","traceback","stack overflow","out of memory")) and
                (mode=="replay" or not (d/dest).exists()),d.name+": "+r.stderr[:300])
        return d.name
    with ThreadPoolExecutor(max_workers=3) as pool:
        return dict(status="pass",accepted=["emit_original"],rejected=list(pool.map(attempt,jobs)))


if __name__=="__main__":
    with TemporaryDirectory() as directory:
        print(json.dumps(run(Path(directory)),sort_keys=True))
