"""Reject edited numerical experiments even if the run digest is updated."""
import json
from pathlib import Path
import shutil
import tempfile

from results import HERE, check, gate, kernel, tune


def reject(label, expected):
    with tempfile.TemporaryDirectory() as d:
        job = Path(d)/"job"
        shutil.copytree(HERE/"evidence/matrix", job)
        run = json.loads((job/"run.json").read_text())
        chosen = run["result"]["challenger"]
        entry = run["attempts"][chosen]
        if label=="flags":
            run["flags"].append("-ffast-math")
        elif label=="owner":
            run["owner"]["Goal.lean"] = entry["inputs"]["kernel.h"]
        elif label=="header":
            path = job/chosen/"kernel.h"
            path.write_text(path.read_text()+"\n")
            entry["inputs"]["kernel.h"] = tune.digest(path)
        elif label=="edit":
            entry["plan"] = "[]"
        elif label=="holdout":
            run["confirmation"][0]["seed"] = run["screen"][0]["seed"]
        elif label=="receipt":
            (job/chosen/"verified").write_text("wrong proof\n")
        elif label=="challenger":
            (job/"freeze.json").write_text("{}")
        else:
            raise AssertionError(label)
        tune.save(job/"run.json",run)
        (job/"run.sha256").write_text(tune.digest(job/"run.json")+"\n")
        try:
            tune.replay(HERE/"matrix",job)
        except ValueError as e:
            check(expected in str(e),str(e))
            print("rejected",label,e,flush=True)
        else:
            raise AssertionError("accepted changed "+label)


if __name__=="__main__":
    kernel.frozen()
    for label,reason in [
        ("flags","changed project or evaluation"),("owner","changed project or evaluation"),
        ("header","changed proposal"),("edit","changed proposal"),("holdout","holdout reused"),
        ("receipt","different proof snapshot"),("challenger","changed freeze")]:
        reject(label,reason)
    with tempfile.TemporaryDirectory() as t:
        job = Path(t)
        run = {"result":{"decision":"PROMOTE","reason":"all thresholds passed"}}
        tune.save(job/"run.json",run)
        (job/"load.txt").write_text("CPU usage: 90% idle\nCPU usage: 84% idle\nCPU usage: 95% idle\n")
        check(gate(run,job)["decision"]=="KEEP","preflight did not override timing")
    print("Busy-host veto checked")
