"""M12 black-box integrity checks, using disposable copies of reviewed files.

Rejected source changes establish that an edit cannot silently use a pinned
certificate. No mutated C client is executed, and rejection is distinct
from a formal counterexample to the specification.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from tests.mutations import PROJECT,copy_verifier,files,edit,write

BUNDLE = Path("evidence/batch")
C = "runtime/batch.c"
EDITS = [
    ("limit","batch.h","CM_BATCH_MAX = 64","CM_BATCH_MAX = 65"),
    ("reply_abi","batch.h","bool ok;","size_t ok;"),
    ("reject_full",C,"count > CM_BATCH_MAX","count >= CM_BATCH_MAX"),
    ("empty_rejected",C,"if (count == 0)\n        return true;","if (count == 0)\n        return false;"),
    ("unguarded_output",C,"|| !req || !res","|| !req"),
    ("wrong_default",C,"word = req->value;","word = 0;"),
    ("ignore_failure",C,"res->ok = ok;","res->ok = true;"),
    ("mask",C,"mask = width - 1;","mask = width;"),
    ("fast_path",C,"count == 1 || width == 1","count <= 2 || width == 1"),
    ("sentinel",C,"memset(head, CM_BATCH_MAX, width);","memset(head, 0, width);"),
    ("forward_push",C,"for (size_t i = count; i != 0;) {\n        --i;",
     "for (size_t i = 0; i < count; ++i) {"),
    ("dropped_tail",C,"next[i] = head[group];","next[i] = CM_BATCH_MAX;"),
    ("wrong_slot",C,"do {\n            apply_one(&s->table, req + i, res + i);",
     "do {\n            apply_one(&s->table, req + i, res + j);"),
    ("unlocked_group",C,"checked(pthread_mutex_lock(&s->lock));\n        do {","do {"),
    ("skip_group",C,"size_t i = head[j];","size_t i = head[0];"),
    ("wrong_unwind","runtime/cmap.c","while (i != 0)","while (i > 1)"),
    ("shard_read","projects/table/unit.c","out[0] = t->values[i];","out[0] = t->keys[i];"),
    ("linked_model","core/Grouping.lean","input.reverse.foldl","input.foldl"),
    ("slot_alias","core/BatchHistory.lean","64*b + i % 64","64*b + i % 63"),
    ("shift_reply","core/BatchExec.lean","| .run => .point id (d.ops id) (out id)",
     "| .run => .point id (d.ops id) (out (id+1))"),
    ("unsafe_swap","core/BatchSwap.lean","different : target n d i ≠ target n d j","different : True"),
    ("retire_early","core/BatchCertificate.lean","Quiescent n d sched ∧ Close n","True ∧ Close n"),
]


def fixtures(tmp,base,bundle):
    jobs=[]
    def copy(label,replay=False):
        d=shutil.copytree(base,tmp/label)
        if replay:
            shutil.copytree(bundle,d/BUNDLE)
        jobs.append((label,d,"replay" if replay else "verify"))
        return d
    for label,rel,old,new in EDITS:
        edit(copy(label)/rel,old,new)
    write(copy("broken_profile")/"batch.json",'{"schema":')
    profile=json.loads((base/"batch.json").read_bytes())
    write(copy("profile_extra")/"batch.json",json.dumps({**profile,"unreviewed":True}))
    for filename in ("batch.o","unit.o","batch.c","Checked.lean","receipt.json"):
        p=copy("tampered_"+filename,True)/BUNDLE/filename
        data=bytearray(p.read_bytes())
        if filename=="receipt.json":
            data=json.dumps({**json.loads(data),"unreviewed":True})
        else:
            data[len(data)//2] ^= 1
            data=bytes(data)
        write(p,data)
    return jobs


def run_case(d,mode,positive):
    target=BUNDLE if mode=="replay" else Path("new")
    cmd=[sys.executable,"-B","batch.py",mode,str(PROJECT),"--out",str(target)]
    p=subprocess.run(cmd,cwd=d,capture_output=True,text=True,timeout=240)
    if positive:
        ok=p.returncode==0 and p.stdout.startswith(mode+" OK")
    else:
        ok=(p.returncode==1 and p.stderr.startswith("REJECTED ") and not p.stdout
            and (mode=="replay" or not (d/target).exists()))
        if any(term in p.stderr.lower() for term in
               ("timeout","timed out","maximum recursion","maximum number of heartbeats",
                "traceback","out of memory","cannot allocate","stack overflow","sigkill")):
            ok=False
    if not ok:
        raise RuntimeError(f"{d.name}: {p.returncode} {p.stdout[:300]} {p.stderr[:1200]}")


def execute(tmp):
    base=tmp/"source"
    copy_verifier(base)
    jobs=fixtures(tmp,base,ROOT/BUNDLE)
    with ThreadPoolExecutor(max_workers=2) as pool:
        controls=[]
        for mode in ("verify","replay"):
            d=shutil.copytree(base,tmp/mode)
            if mode=="replay":
                shutil.copytree(ROOT/BUNDLE,d/BUNDLE)
            controls.append(pool.submit(run_case,d,mode,True))
        for f in controls:
            f.result()
        if files(tmp/"verify/new")!=files(ROOT/BUNDLE):
            raise ValueError("new bundle differs from recorded release")
        for f in [pool.submit(run_case,d,mode,False) for _,d,mode in jobs]:
            f.result()
    return dict(status="pass",accepted=["verify_original","replay_original"],
                rejected=[name for name,_,_ in jobs])


if __name__=="__main__":
    with TemporaryDirectory() as folder:
        print(json.dumps(execute(Path(folder)),sort_keys=True,separators=(",",":")))
