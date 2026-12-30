"""Exercise deployment rules and stale evidence with refreshed record digests."""
import json
from pathlib import Path
import shutil
import tempfile

from report import HERE, check, gate, tune

with tempfile.TemporaryDirectory() as t:
    job = Path(t)
    run = {"result":{"decision":"PROMOTE","reason":"all thresholds passed"}}
    tune.save(job/"run.json",run)
    for x,y,vote in [(85,85,"PROMOTE"),(99,84.99,"KEEP"),(0,99,"KEEP")]:
        (job/"load.txt").write_text(f"CPU usage: 30% idle\nCPU usage: {x}% idle\nCPU usage: {y}% idle\n")
        check(gate(run,job)["decision"]==vote,"wrong deployment decision")
    (job/"load.txt").write_text("CPU usage: 99% idle\n")
    try:
        gate(run,job)
    except ValueError as e:
        check("invalid CPU samples" in str(e),str(e))
    else:
        raise AssertionError("accepted incomplete CPU observations")
print("Preflight threshold and missing samples checked")


def reject(label, expected):
    with tempfile.TemporaryDirectory() as t:
        job = Path(t)/"copy"
        shutil.copytree(HERE/"evidence/luma",job)
        run = json.loads((job/"run.json").read_text())
        if label=="alias":
            run["aliases"] = {}
        elif label=="seed":
            run["confirmation"][0]["seed"] = run["screen"][0]["seed"]
        elif label=="header":
            h = job/"pipe/kernel.h"
            h.write_text(h.read_text().replace("end - i >= 32","end - i >= 31"))
            run["attempts"]["pipe"]["inputs"]["kernel.h"] = tune.digest(h)
        elif label=="receipt":
            (job/"pipe/verified").write_text("unrelated proof\n")
        elif label=="log":
            (job/"unroll2/proof.log").write_text("unrelated proof\n")
        elif label=="freeze":
            (job/"freeze.json").write_text("{}")
        elif label=="score":
            run["result"]["decision"] = "PROMOTE"
        tune.save(job/"run.json",run)
        (job/"run.sha256").write_text(tune.digest(job/"run.json")+"\n")
        try:
            tune.replay(HERE.parent/"transfer/luma",job)
        except ValueError as e:
            check(expected in str(e), str(e))
            print("rejected",label,e)
        else:
            raise AssertionError("accepted stale "+label)


reject("alias", "different executable grouping")
reject("seed", "holdout reused")
reject("header", "changed proposal")
reject("receipt", "different proof snapshot")
reject("log", "changed log")
reject("freeze", "changed freeze")
reject("score", "changed decision")
