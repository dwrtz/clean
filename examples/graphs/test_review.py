"""Resealing run.json must not make stale evidence usable."""
from pathlib import Path
import shutil
import tempfile

from owners import HERE, opt
from report import read


def reject(case,expected):
    with tempfile.TemporaryDirectory() as tmp:
        job=Path(tmp)/"archive"
        shutil.copytree(HERE/"evidence/center",job)
        run=read(job/"run.json")
        candidate=run["result"]["challenger"]
        attempt=run["attempts"][candidate]
        skipped=next(k for k in run["order"] if k not in run["proof_order"])
        if case=="certificate":
            (job/skipped/"Certificate.lean").write_text("theorem accepted : True := trivial\n")
        elif case=="source":
            path=job/skipped/"kernel.h"
            path.write_text(path.read_text().replace("!R || !N","!R && !N"))
            attempt=run["attempts"][skipped]
            attempt["inputs"]["kernel.h"]=opt.digest(path)
        elif case=="owner":
            run["owner"]["scalar.h"]="changed"
        elif case=="flags":
            run["flags"].append("-ffast-math")
        elif case=="receipt":
            (job/candidate/"verified").write_text("wrong receipt\n")
        elif case=="skipped":
            shutil.copyfile(job/candidate/"verified",job/skipped/"verified")
        elif case=="cache":
            run["cache"][1]["key"]="changed"
        elif case=="timing":
            run["confirmation"][0]["seed"]=run["screen"][0]["seed"]
        elif case=="ranking":
            run["proof_order"].reverse()
        elif case=="frozen":
            (job/"freeze.json").write_text("{}")
        elif case=="sample":
            run["confirmation"][0]["data"]=run["screen"][0]["data"]
        else:
            raise AssertionError(case)
        opt.save(job/"run.json",run)
        (job/"run.sha256").write_text(opt.digest(job/"run.json")+"\n")
        try:
            opt.replay(HERE/"center",job)
        except ValueError as e:
            opt.check(expected in str(e),str(e))
            print("rejected",case,e,flush=True)
            return
        raise AssertionError(case)


if __name__=="__main__":
    opt.frozen()
    for label,reason in [
        ("certificate","changed proposal"),("source","changed source or plan"),
        ("owner","changed owner"),("flags","changed owner"),("receipt","stale receipt"),
        ("skipped","receipt mismatch"),("cache","wrong cache key"),("timing","holdout reused"),
        ("ranking","wrong proof order"),("frozen","different frozen pair"),("sample","reused input")]:
        reject(label,reason)
    opt.check(not opt.preflight("90% idle\n84% idle\n95% idle\n"),"host gate")
    print("Busy host veto checked")
