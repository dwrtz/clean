"""M18 source, authority and replay integrity. Never execute edited C."""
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

BUNDLE=Path("evidence/delayed")
C="runtime/delayed_map.c"
CHANGES=[
    ("default_profile",C,"#define CM_PROFILE 0","#define CM_PROFILE 2"),
    ("fast_profile",C,"#elif CM_PROFILE == 1","#elif CM_PROFILE == 0"),
    ("smooth_profile",C,"#elif CM_PROFILE == 2","#elif CM_PROFILE == 3"),
    ("drop_smooth",C,"#define INIT_DIV 2","#define INIT_DIV 4"),
    ("drop_fast",C,"#define COPY_DIV 4","#define COPY_DIV 2"),
    ("scale_initialization",C,"16 * INIT_DIV","15 * INIT_DIV"),
    ("scale_copy",C,"8 * COPY_DIV","9 * COPY_DIV"),
    ("copy_steps",C,"q + COPY_DIV - 1","q + COPY_DIV - 2"),
    ("init_steps",C,"q + INIT_DIV - 1","q + INIT_DIV"),
    ("copy_threshold",C,"4 * q - copy_steps","4 * q - init_steps"),
    ("init_threshold",C,"copy_at - init_steps","copy_at - copy_steps"),
    ("late_reserve",C,"used == init_at","used == init_at + 1"),
    ("wrong_init_phase",C,"used >= init_at","used > init_at"),
    ("wrong_copy_phase",C,"used >= copy_at","used > copy_at"),
    ("swap_cursor",C,"from = (used - copy_at)","from = (used - init_at)"),
    ("skip_mirror",C,"g->slots) < from","g->slots) > from"),
    ("wrong_cell",C,"&old->slots[i].value","&old->slots[0].value"),
    ("broken_ownership",C,"free(s->next);","free(NULL);"),
    ("overfill",C,"fresh && used == 4 * q - 1","fresh && used == 4 * q"),
    ("growth_leak",C,"next->older = old;","next->older = NULL;"),
    ("weaker_root",C,"next, memory_order_seq_cst);","next, memory_order_release);"),
    ("wrong_epoch",C,"g->retired < low","g->retired <= low"),
    ("removed_deadline","core/DelayedPlan.lean","theorem deadline","theorem renamed"),
    ("changed_cursor","core/DelayedState.lean","theorem no_gap","theorem gap"),
    ("changed_step","core/DelayedCommit.lean","theorem cutover","theorem missing_cut"),
    ("lost_link","core/DelayedCertificate.lean","theorem projects","theorem unlinked"),
    ("lost_rollback","core/DelayedCertificate.lean","theorem rollback_exact","theorem omitted"),
    ("changed_budget","core/DelayedPlan.lean","theorem budget","theorem absent"),
    ("changed_header","delayed_map.h","64/16","64/17"),
    ("changed_flags","core/delayed_extract.py","-DCM_PROFILE=1","-DCM_PROFILE=2"),
    ("changed_order","core/delayed_extract.py",'"standard", "fast", "smooth"','"standard", "smooth", "fast"'),
    ("old_segmented","runtime/segmented_map.c","i / 1024","i / 512"),
    ("lost_mirror","core/IncrementalPrefix.lean","theorem inside","theorem gone"),
    ("changed_contract","core/IncrementalPublish.lean","migration : Good t","migration : Good o"),
    ("changed_model","core/EpochLease.lean","theorem protect","theorem gone"),
    ("changed_ast","core/delayed_extract.py","def initEnd","def wrongEnd"),
    ("prior_code","runtime/incremental_map.c","next->older = old;","next->older = NULL;"),
    ("worker","projects/table/unit.c","out[0] = t->values[i];","out[0] = t->keys[i];"),
]


def run(tmp):
    base=tmp/"base"
    copy_verifier(base)
    jobs=[]
    # A cosmetic but valid JSON edit also changes the approved profile bytes.
    profile=(base/"delayed.json").read_text()
    for label,name,before,after in CHANGES+[("changed_profile","delayed.json",profile,profile+" "),
                                          ("changed_costs","core/DelayedCosts.lean","theorem work_exact","theorem renamed")]:
        d=shutil.copytree(base,tmp/label)
        edit(d/name,before,after)
        jobs.append((d,"verify"))
    for name in ["delayed_map.o","fast.o","smooth.o","delayed_map.c","delayed_map.h","Checked.lean","Schedule.lean",
                 "dispatch.o","receipt.json","extra","missing","swap","alias","symlink"]:
        d=shutil.copytree(base,tmp/("tamper_"+name))
        out=shutil.copytree(ROOT/BUNDLE,d/BUNDLE)
        if name=="extra":
            (out/"unknown").touch()
        elif name=="missing":
            (out/"receipt.json").unlink()
        elif name=="swap":
            fast,smooth=out/"fast.o",out/"smooth.o"
            a,b=fast.read_bytes(),smooth.read_bytes()
            require(a!=b,"fast and smooth objects are identical")
            fast.write_bytes(b)
            smooth.write_bytes(a)
        elif name=="alias":
            (out/"fast.o").write_bytes((out/"delayed_map.o").read_bytes())
        elif name=="symlink":
            (out/"smooth.o").unlink()
            (out/"smooth.o").symlink_to(ROOT/BUNDLE/"smooth.o")
        elif name=="receipt.json":
            (out/name).write_text("{}")
        else:
            raw=bytearray((out/name).read_bytes())
            raw[len(raw)//2]^=1
            (out/name).write_bytes(raw)
        jobs.append((d,"replay"))
    # A clean CLI emit control must recover the exact assembled proof.
    expected=(ROOT/BUNDLE/"Checked.lean").read_bytes()
    got=subprocess.check_output([sys.executable,"-B","delayed.py","emit",str(PROJECT)],cwd=base,timeout=60)
    require(got==expected,"clean emission differs")

    def attempt(job):
        d,mode=job
        dest=BUNDLE if mode=="replay" else Path("new")
        r=subprocess.run([sys.executable,"-B","delayed.py",mode,str(PROJECT),"--out",str(dest)],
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
