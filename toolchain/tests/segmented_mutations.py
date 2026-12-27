"""M17 source, authority and replay integrity. Never execute edited C."""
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

BUNDLE=Path("evidence/segmented")
C="runtime/segmented_map.c"
CHANGES=[
    ("block_index",C,"segments[i / 1024]","segments[i / 512]"),
    ("cell_offset",C,"[i % 1024]","[i % 512]"),
    ("short_directory",C,"cap + 1023","cap + 1022"),
    ("segment_boundary",C,"from % 1024 == 0","from % 1024 != 0"),
    ("short_tail",C,"left < 1024 ? left","left < 1024 ? left - 1"),
    ("untracked_block",C,"++next->attached;",""),
    ("lost_rollback",C,"free(next);",""),
    ("late_reserve",C,"used == init_at","used == init_at + 1"),
    ("wrong_span",C,"(q + 3) / 4","(q + 2) / 4"),
    ("wrong_initialization",C,"#define INIT_STEP 64","#define INIT_STEP 63"),
    ("wrong_scan",C,"#define COPY_STEP 32","#define COPY_STEP 31"),
    ("overfill",C,"fresh && used == 4 * q - 1","fresh && used == 4 * q"),
    ("skip_mirror",C,"index < from","index > from"),
    ("wrong_cell",C,"&cell(old, i)->value","&cell(old, 0)->value"),
    ("broken_ownership",C,"dispose(s->next);","free(s->next);"),
    ("double_free",C,"free(g->segments[j]);","free(g->segments[0]);"),
    ("growth_leak",C,"next->older = old;","next->older = NULL;"),
    ("weaker_root",C,"next, memory_order_seq_cst);","next, memory_order_release);"),
    ("wrong_epoch",C,"g->retired < low","g->retired <= low"),
    ("removed_deadline","core/SegmentedPlan.lean","theorem deadline","theorem renamed"),
    ("changed_cursor","core/SegmentedState.lean","theorem no_gap","theorem gap"),
    ("changed_step","core/SegmentedCommit.lean","theorem cutover","theorem missing_cut"),
    ("lost_link","core/SegmentedCertificate.lean","theorem projects","theorem unlinked"),
    ("lost_attach","core/SegmentedStorage.lean","theorem attach_refines","theorem omitted"),
    ("lost_rollback_proof","core/SegmentedStorage.lean","theorem failure_balanced","theorem changed"),
    ("lost_teardown","core/SegmentedStorage.lean","theorem releases_once","theorem repeated"),
    ("lost_footprint","core/SegmentedStorage.lean","theorem physical","theorem unchecked"),
    ("lost_mirror","core/IncrementalPrefix.lean","theorem inside","theorem gone"),
    ("changed_contract","core/IncrementalPublish.lean","migration : Good t","migration : Good o"),
    ("changed_model","core/EpochLease.lean","theorem protect","theorem gone"),
    ("changed_ast","core/segmented_extract.py","def initEnd","def wrongEnd"),
    ("prior_code","runtime/incremental_map.c","next->older = old;","next->older = NULL;"),
    ("worker","projects/table/unit.c","out[0] = t->values[i];","out[0] = t->keys[i];"),
]


def run(tmp):
    base=tmp/"base"
    copy_verifier(base)
    jobs=[]
    # A cosmetic but valid JSON edit also changes the approved profile bytes.
    profile=(base/"segmented.json").read_text()
    for label,name,before,after in CHANGES+[("changed_profile","segmented.json",profile,profile+" ")]:
        d=shutil.copytree(base,tmp/label)
        edit(d/name,before,after)
        jobs.append((d,"verify"))
    for name in ["segmented_map.o","segmented_map.c","segmented_map.h","Checked.lean","Schedule.lean",
                 "dispatch.o","receipt.json","extra","missing"]:
        d=shutil.copytree(base,tmp/("tamper_"+name))
        out=shutil.copytree(ROOT/BUNDLE,d/BUNDLE)
        if name=="extra":
            (out/"unknown").touch()
        elif name=="missing":
            (out/"receipt.json").unlink()
        elif name=="receipt.json":
            (out/name).write_text("{}")
        else:
            raw=bytearray((out/name).read_bytes())
            raw[len(raw)//2]^=1
            (out/name).write_bytes(raw)
        jobs.append((d,"replay"))
    # A clean CLI emit control must recover the exact assembled proof.
    expected=(ROOT/BUNDLE/"Checked.lean").read_bytes()
    got=subprocess.check_output([sys.executable,"-B","segmented.py","emit",str(PROJECT)],cwd=base,timeout=60)
    require(got==expected,"clean emission differs")

    def attempt(job):
        d,mode=job
        dest=BUNDLE if mode=="replay" else Path("new")
        r=subprocess.run([sys.executable,"-B","segmented.py",mode,str(PROJECT),"--out",str(dest)],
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
