"""M15 release integrity. Never run the changed C implementations."""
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
BUNDLE=Path("evidence/epoch")
C="runtime/epoch_map.c"
CHANGES=[
    ("empty_slot",C,"size_t empty = 0","size_t empty = 1"),
    ("wrong_clock",C,"atomic_init(&map->clock, 1)","atomic_init(&map->clock, 0)"),
    ("early_retire",C,"HOOK(5, key);","free(old);"),
    ("missed_bump",C,"&s->owner->clock, 1,","&s->owner->clock, 0,"),
    ("greater_equal",C,"g->retired < low","g->retired <= low"),
    ("unsafe_release",C,"*link = g->older;","*link = NULL;"),
    ("disable_fallback",C,"/* Saturation","return false; /* Saturation"),
    ("pool_limit","epoch_map.h","CM_GUARDS 256","CM_GUARDS 255"),
    ("wrong_bound","core/EpochClock.lean","≤ 14081","≤ 14082"),
    ("change_cas","core/EpochLease.lean","slot pin = 0","slot pin = 1"),
    ("change_order","core/EpochLedger.lean","g.bump < s.time j","g.bump ≤ s.time j"),
    ("missing_theorem","core/EpochCertificate.lean","theorem verified","theorem renamed"),
    ("change_reader","core/AtomicProbe.lean","theorem probe_room","theorem gone"),
    ("change_ast","core/epoch_extract.py","expected root publication","changed"),
    ("change_profile","epoch.json","16512","16576"),
    ("prior_code","runtime/atomic_map.c","next->older = old;","next->older = NULL;"),
    ("worker","projects/table/unit.c","out[0] = t->values[i];","out[0] = t->values[0];"),
]

def run(tmp):
    base=tmp/"base"
    copy_verifier(base)
    jobs=[]
    for label,name,before,after in CHANGES:
        d=shutil.copytree(base,tmp/label)
        edit(d/name,before,after)
        jobs.append((d,"verify"))
    for name in ["epoch_map.o","epoch_map.c","epoch_map.h","Checked.lean","Scan.lean",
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
    got=subprocess.check_output([sys.executable,"-B","epoch.py","emit",str(PROJECT)],cwd=base,timeout=60)
    require(got==expected,"clean emission differs")
    def attempt(job):
        d,mode=job
        dest=BUNDLE if mode=="replay" else Path("new")
        r=subprocess.run([sys.executable,"-B","epoch.py",mode,str(PROJECT),"--out",str(dest)],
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
