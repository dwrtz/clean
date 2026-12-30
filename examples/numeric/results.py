"""Reconstruct the frozen numerical campaigns and enforce the host gate."""
import argparse
import json
import math
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]/"toolchain/numeric"))
import kernel
from kernel import tune, check
sys.path.insert(0, str(HERE.parent/"schedules"))
from report import gate

PROJECTS = ("matrix","convolution","fir","tensor","distances","stencil")


def audit(check_only, reprove):
    kernel.frozen()
    runs = {}
    for name in PROJECTS:
        src = HERE/name
        job = HERE/"evidence"/name
        print("Replaying",name,flush=True)
        run = tune.replay(src,job,reprove,src/"scalar.h")
        check(run["kind"]=="numeric" and not run["plans"] and run["budget_s"]==360,
              "unexpected search or budget")
        decision = gate(run,job)
        decision["selected"] = (run["result"]["challenger"] if decision["decision"]=="PROMOTE"
                                else "incumbent")
        selection = run["attempts"][decision["selected"]]
        check(selection["verified"],"unproved selection")
        decision["header"] = selection["inputs"]["kernel.h"]
        decision["freeze"] = tune.digest(job/"freeze.json")
        path = job/"decision.json"
        if path.exists() or check_only:
            check(json.loads(path.read_text())==decision,"changed deployment decision")
        else:
            tune.save(path,decision)
        run["deployment"] = decision
        runs[name] = run
    for field in ("cpu","compiler","flags","host","lean","python","scheduler","scan","verifier"):
        check(all(r[field]==runs["matrix"][field] for r in runs.values()),"different "+field)
    return runs


def render(runs):
    host = runs["matrix"]
    lines = ["# Numerical kernels on Apple Silicon", "",
             f'{host["cpu"]}, {host["host"]}, {host["compiler"]}.',
             f'Python {host["python"]}, {host["lean"]}.', "",
             "The [plan](PLAN.md) fixes the search and the deployment rule.",
             "The matrix is the development case. All other projects use the",
             "[same frozen optimizer](../../toolchain/numeric/frozen.json).",
             "Each ratio compares the project's own scalar C at -O3 with its",
             "verified challenger. The older uint64 matrix, application startup,",
             "and whole-process Blood scores are separate.", "",
             "## Confirmation and deployment", "",
             "The deployment decision includes the CPU preflight. A busy run",
             "is diagnostic even when the timing rule passes. The selected",
             "header is the incumbent for every KEEP.", "",
             "| Project | Challenger | Selected C | Decision | Reason | Ratio | Wins | Gap | Proof time | Total |",
             "|---|---|---|---|---|---:|---:|---:|---:|---:|"]
    for name,r in runs.items():
        v = r["deployment"]
        result = r["result"]
        base = f"evidence/{name}"
        c = result["challenger"]
        cost = sum(a.get("proof_seconds",0) for a in r["attempts"].values())
        lines.append(f'| [{name}]({name}/Goal.lean) | [{c}]({base}/{c}/kernel.h) | '
                     f'[{v["selected"]}]({base}/{v["selected"]}/kernel.h) | '
                     f'[{v["decision"]}]({base}/decision.json) | {v["reason"]} | '
                     f'{result["speedup"]:.3f}× | {result["paired_wins"]}/{len(r["confirmation"])} | '
                     f'{result["gap"]:.2%} | {cost:.2f} s | {r["elapsed_s"]:.2f} s |')
    lines += ["","## Fresh paired samples","",
              "Extents are in scalar loop order, with the output dimensions first.",
              "Each duration is the median batch time divided by calls. The overall",
              "ratio divides summed scalar batch medians by summed challenger batch",
              "medians. Each batch includes all packing, output and tail work.", "",
              "| Kernel | Extents | Calls | Scalar ns/call | Challenger ns/call | Ratio | Wins |",
              "|---|---|---:|---:|---:|---:|---:|"]
    for name,r in runs.items():
        result = r["result"]
        c = result["challenger"]
        times = result["confirmation_ns"]
        for task in r["policy"]["tasks"]:
            count = 1+4194304//math.prod(map(int,task.split("x")))
            rows = [row for row in r["confirmation"] if row["task"]==task]
            wins = sum(row["ns"]["incumbent"]>row["ns"][c] for row in rows)
            lines.append(f'| {name} | {task.replace("x"," × ")} | {count:,} | '
                         f'{times["incumbent"][task]/count:,.2f} | {times[c][task]/count:,.2f} | '
                         f'{result["ratios"][task]:.3f}× | {wins}/{len(rows)} |')
    lines += ["","## Screening and verification","",
              "The gap divides the fastest verified cost by the fastest test-passing",
              "cost and subtracts one. Cost sums screening batch medians over the",
              "three shapes. An identical executable is timed once. The C, proof,",
              "native tests and receipt are retained separately for each source.",""]
    for name,r in runs.items():
        base = f"evidence/{name}"
        lines += [f"### {name}","",f'{r["started"]} · [Load]({base}/load.txt) · '
                  f'[Raw rows]({base}/run.json) · [Frozen pair]({base}/freeze.json) · '
                  f'[Oracle]({name}/oracle.h)',"",
                  "| C source | Schedule | Executable | Proof | Seconds | Screening ms |",
                  "|---|---|---|---|---:|---:|"]
        for key in r["order"]:
            a = r["attempts"][key]
            status = "passed" if a["verified"] else "rejected"
            proof = f"[{status}]({base}/{key}/proof.log)" if a["tested"] else "—"
            if key in r["aliases"]:
                cost = "same as "+r["aliases"][key]
            elif a["tested"]:
                cost = f'{sum(r["result"]["screen_ns"][key].values())/1e6:.4f}'
            else:
                cost = "test failed"
            lines.append(f'| [{key}]({base}/{key}/kernel.h) | [{a["plan"][1:-1] or "scalar"}]'
                         f'({base}/{key}/Proposal.lean) | {a.get("artifact","—")[:12]} | '
                         f'{proof} | {a.get("proof_seconds",0):.3f} | {cost} |')
        lines.append("")
    return "\n".join(lines)


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check",action="store_true")
    p.add_argument("--reprove",action="store_true")
    args = p.parse_args()
    report = render(audit(args.check,args.reprove))
    path = HERE/"RESULTS.md"
    if args.check:
        check(path.read_text()==report,"different numeric report")
        print("Checked all numerical campaigns")
    else:
        path.write_text(report)
