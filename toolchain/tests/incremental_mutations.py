"""M16 release integrity. Never run the changed C implementations."""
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
BUNDLE=Path("evidence/incremental")
C="runtime/incremental_map.c"
CHANGES=[
    ("late_reserve",C,"fresh && used == 2 * q","fresh && used == 2 * q + 1"),
    ("overfill",C,"fresh && used == 4 * q - 1","fresh && used == 4 * q"),
    ("wrong_scale",C,"(g->cap + 1) / 8","g->cap / 8"),
    ("skip_mirror",C,"(slot - g->slots) < from","(slot - g->slots) > from"),
    ("premature_slot",C,"from + 16 < next->cap","from + 15 < next->cap"),
    ("bad_slice",C,"from + 8 < old->cap","from + 7 < old->cap"),
    ("wrong_cell",C,"&old->slots[i].value","&old->slots[0].value"),
    ("broken_ownership",C,"free(s->next);","free(NULL);"),
    ("growth_leak",C,"next->older = old;","next->older = NULL;"),
    ("weaker_root",C,"next, memory_order_seq_cst);","next, memory_order_release);"),
    ("wrong_epoch",C,"g->retired < low","g->retired <= low"),
    ("removed_check","core/IncrementalPlan.lean","theorem deadline","theorem renamed"),
    ("lost_mirror","core/IncrementalPrefix.lean","theorem inside","theorem gone"),
    ("changed_cursor","core/IncrementalState.lean","theorem no_gap","theorem gap"),
    ("changed_step","core/IncrementalCommit.lean","theorem cutover","theorem missing_cut"),
    ("changed_contract","core/IncrementalPublish.lean","migration : Good t","migration : Good o"),
    ("lost_link","core/IncrementalCertificate.lean","theorem projects","theorem unlinked"),
    ("changed_model","core/EpochLease.lean","theorem protect","theorem gone"),
    ("changed_ast","core/incremental_extract.py","def initEnd","def wrongEnd"),
    ("changed_profile","incremental.json","16512","16576"),
    ("prior_code","runtime/epoch_map.c","next->older = old;","next->older = NULL;"),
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
    for name in ["incremental_map.o","incremental_map.c","incremental_map.h","Checked.lean","Schedule.lean",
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
    got=subprocess.check_output([sys.executable,"-B","incremental.py","emit",str(PROJECT)],cwd=base,timeout=60)
    require(got==expected,"clean emission differs")
    def attempt(job):
        d,mode=job
        dest=BUNDLE if mode=="replay" else Path("new")
        r=subprocess.run([sys.executable,"-B","incremental.py",mode,str(PROJECT),"--out",str(dest)],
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
