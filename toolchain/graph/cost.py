"""Compare identical 36 C proposals and the ranked subset. No new holdout."""
import argparse
import copy
import json
from pathlib import Path
import tempfile
import time

from verify import ROOT, Session, kernel, check, agent, prove, save, identity, cold, inputs
from rank import schedule, check_order
import optimize

PROJECTS = ["matrix","convolution","fir","tensor","distances","stencil"]


def fixtures():
    kernel.frozen()
    for name in PROJECTS:
        project = ROOT/"examples/numeric"/name
        run = json.loads((project.parent/"evidence"/name/"run.json").read_text())
        m = kernel.Numeric(project, [])
        for k, q in m.pool.items():
            check(agent.sha(m.sources[q]) == run["attempts"][k]["inputs"]["kernel.h"],
                  "changed benchmark C")
        yield name, m, run


def measure(mode):
    cases = list(fixtures())
    start = time.monotonic()
    session = Session()
    result = dict(mode=mode, tools=session.tool, key=session.key, setup=time.monotonic()-start,
                  cases={}, events=session.events)
    with session:
        for name, m, run in cases:
            sampled = copy.deepcopy(run)
            sampled.update(proof_order=[], exhaustive=mode != "ranked")
            rows = result["cases"][name] = {}
            for k, entry in sampled["attempts"].items():
                entry["verified"] = False
                del entry["proof_seconds"]
            for key in schedule(sampled, sampled["exhaustive"]):
                q = m.pool[key]
                entry = sampled["attempts"][key]
                sampled["proof_order"].append(key)
                with tempfile.TemporaryDirectory() as tmp:
                    d = Path(tmp)
                    deadline = time.monotonic()+120
                    if mode=="legacy":
                        check(optimize.files(m.prepare(d,q))==entry["inputs"], "changed legacy proposal")
                        row = prove.verify(d,deadline)
                    elif mode=="cold":
                        cold(d,inputs(m,q),False)
                        row = prove.verify(d,deadline)
                    else:
                        row = session.verify(d,m,q,deadline)
                    check(row["ok"], (d/"proof.log").read_text()[-800:])
                    row.update(source=entry["inputs"]["kernel.h"],receipt=prove.digest(d/"proof/verified"))
                    rows[key] = row
                    entry.update(proof_seconds=row["seconds"],verified=True)
                    print(name,key,row["seconds"],flush=True)
            check_order(sampled)
            check(optimize.decide(sampled)==run["result"], "decision changed")
    result["total"] = sum(r["seconds"] for rows in result["cases"].values()
                          for r in rows.values()) + (result["setup"] if mode in ("all","ranked") else 0)
    return result


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("mode",choices=("legacy","ranked","all","cold"))
    cli.add_argument("out",type=Path)
    args = cli.parse_args()
    check(not args.out.exists(),"choose an unused report path")
    result = measure(args.mode)
    save(args.out,result)
    print("Total verification seconds", result["total"])
