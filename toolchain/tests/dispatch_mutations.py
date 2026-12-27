"""M13 release integrity. Never run the changed C implementations."""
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
from tests.dispatch_compare import EDITS

BUNDLE=Path("evidence/dispatch")
C="runtime/dispatch.c"
CHANGES=[(name,C,old,new) for name,old,new,_ in EDITS]+[
    ("null_map",C,"!map || !req || !res","!req || !res"),
    ("apply_all",C,"cm_batch(map, req, res, d.take)","cm_batch(map, req, res, ready)"),
    ("shift_replies",C,"cm_batch(map, req, res, d.take)","cm_batch(map, req, res+1, d.take)"),
    ("wrong_clock",C,"decide(policy, ready, oldest, now, drain);\n    if (d.take",
                   "decide(policy, ready, now, now, drain);\n    if (d.take"),
    ("short_delay","dispatch.h","uint64_t delay_ns;","uint32_t delay_ns;"),
    ("profile_limit","dispatch.json","[1, 64]","[1, 65]"),
    ("changed_model","core/DispatchQueue.lean","a.born head) now closing).take","a.born seen) now closing).take"),
    ("removed_goal","core/DispatchCertificate.lean","theorem closed_service ","theorem ignored "),
    ("extractor_field","core/dispatch_extract.py",'"age_ns":"age"','"age_ns":"cap"'),
    ("skip_lock","runtime/batch.c","checked(pthread_mutex_lock(&s->lock));\n        do {","do {"),
    ("reused_key","projects/table/unit.c","out[0] = t->values[i];","out[0] = t->values[0];")
]


def run(tmp):
    base=tmp/"base"
    copy_verifier(base)
    jobs=[]
    for label,name,before,after in CHANGES:
        d=shutil.copytree(base,tmp/label)
        edit(d/name,before,after)
        jobs.append((d,"verify"))
    for name in ["dispatch.o","dispatch.c","dispatch.h","Checked.lean","Extracted.lean",
                 "batch.o","unit.o","receipt.json","extra","missing"]:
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
    got=subprocess.check_output([sys.executable,"-B","dispatch.py","emit",str(PROJECT)],cwd=base,timeout=60)
    require(got==expected,"clean emission differs")
    def attempt(job):
        d,mode=job
        dest=BUNDLE if mode=="replay" else Path("new")
        r=subprocess.run([sys.executable,"-B","dispatch.py",mode,str(PROJECT),"--out",str(dest)],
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
