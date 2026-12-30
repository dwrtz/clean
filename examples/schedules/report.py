"""Reconstruct scheduler proposals, compare to exact incumbents and publish the paired rows."""
import argparse
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]/"toolchain/schedule"))
import tune
from tiles import check

BASELINES = {"words":"shared", "luma":"shared", "lags":"synthesized"}
SHAPES = {"skinny":(129,7,255),"square":(128,128,128),"wide":(39,319,113)}


def gate(run,job):
    samples = re.findall(r"(\d+(?:\.\d+)?)% idle", (job/"load.txt").read_text())
    check(len(samples)==3 and all(0<=float(x)<=100 for x in samples), "invalid CPU samples")
    quiet = min(map(float,samples[1:]))>=85
    result = run["result"]
    return dict(run=tune.digest(job/"run.json"), preflight=tune.digest(job/"load.txt"),
                quiet=quiet, timing_rule=result["decision"],
                decision=result["decision"] if quiet else "KEEP",
                reason=result["reason"] if quiet else "busy host, diagnostic only")


def audit(reprove, verify):
    runs = {}
    for name in [*BASELINES,"product"]:
        root = HERE.parent/"transfer"
        job = HERE/"evidence"/name
        if name=="product":
            src = HERE/"product"
            reference = src/"scalar.h"
        else:
            src = root/name
            reference = root/"evidence"/name/BASELINES[name]/"kernel.h"
        run = tune.replay(src, job, reprove, reference)
        check(run["kind"]==("product" if name=="product" else "scan"), "unexpected project")
        check(not run["plans"] and run["budget_s"]==240, "changed search or budget")
        check(run["result"]["challenger"], "missing comparison")
        receipt = job/"decision.json"
        verdict = gate(run,job)
        if verify or receipt.exists():
            check(json.loads(receipt.read_text())==verdict, "changed preflight or deployment vote")
        else:
            tune.save(receipt,verdict)
        run["deployment"] = verdict
        runs[name] = run
    for field in ["cpu","compiler","lean","host","python","verifier","scheduler","scan"]:
        check(all(run[field]==runs["words"][field] for run in runs.values()), "different "+field)
    return runs


def report(runs):
    host = runs["words"]
    lines = ["# Loop scheduling on Apple Silicon", "",
             f'{host["host"]}, target {host["cpu"]}, {host["compiler"]}.',
             f'Python {host["python"]}. {host["lean"]}.', "",
             "Each [scan comparison](PLAN.md) starts from the exact previously selected",
             "one-vector header. The separate matrix comparison starts from ijk.",
             "Ratios exclude process startup and I/O. The holdout",
             "streams were generated after each pair of artifacts was frozen.", "",
             "A busy preflight disqualifies the comparison from promotion. In that",
             "case even a favorable timing rule is diagnostic only. Follow the",
             "decision link for the two votes and the preflight digest.", "",
             "| Evidence | Challenger | Decision | Reason | Wins | Ratio | Gap | Proofs | Total |",
             "|---|---|---|---|---:|---:|---:|---:|---:|"]
    for name,run in runs.items():
        r = run["result"]
        c = r["challenger"]
        seconds = sum(a.get("proof_seconds",0) for a in run["attempts"].values())
        base = f"evidence/{name}"
        verdict = run["deployment"]
        lines.append(f'| [{name}]({base}/run.json) | [{c}]({base}/{c}/kernel.h) | '
                     f'[{verdict["decision"]}]({base}/decision.json) | '
                     f'{verdict["reason"]} | {r["paired_wins"]}/{len(run["confirmation"])} | '
                     f'{r["speedup"]:.3f}× | {r["gap"]:.2%} | {seconds:.2f} s | {run["elapsed_s"]:.2f} s |')
    lines += ["", "The ratio divides the sum of incumbent task medians by the challenger",
              "sum. A ratio below 1 means the challenger took longer. Proof time",
              "includes every attempt. Gap is the fastest verified screening cost",
              "divided by the fastest test-passing cost minus one, within this pool.", "",
              "## Confirmation", "",
              "Each row divides median batch duration by the number of calls. The",
              "decision rule uses the batch medians before rounding.", "",
              "| Project | Task | Bytes | Calls | Incumbent ns/call | Challenger ns/call | Ratio | Wins |",
              "|---|---|---:|---:|---:|---:|---:|---:|"]
    for name,run in runs.items():
        r = run["result"]
        c,times = r["challenger"],r["confirmation_ns"]
        if name=="product":
            lines += ["", "### Matrix product", "",
                      "Each call computes an entire output matrix including initialization.", "",
                      "| Order | Task | Rows × cols × inner | Calls | ijk ns/call | Challenger ns/call | Ratio | Wins |",
                      "|---|---|---:|---:|---:|---:|---:|---:|"]
        for task in run["policy"]["tasks"]:
            n = run["policy"]["sizes"][task]
            if name=="product":
                m,p,k = SHAPES[task]
                check(n==6+(m+p)*k, "different dimensions")
                label = f"{c} | {task} | {m} × {p} × {k}"
                count = 1+8388608//(m*p*k)
            else:
                label = f"{name} | {task} | {n:,}"
                count = 1+8388608//(n+64)
            rows = [row for row in run["confirmation"] if row["task"]==task]
            wins = sum(row["ns"]["incumbent"]>row["ns"][c] for row in rows)
            lines.append(f'| {label} | {count:,} | '
                         f'{times["incumbent"][task]/count:,.2f} | {times[c][task]/count:,.2f} | '
                         f'{r["ratios"][task]:.3f}× | {wins}/{len(rows)} |')
    lines += ["","## Screening", "",
              "Totals sum three task medians over six samples per task. SHA-256",
              "prefixes identify executables. Equal files use one timing entry",
              "and keep independent proof logs for every source.", ""]
    for name,run in runs.items():
        base = f"evidence/{name}"
        goal = "product" if name=="product" else f"../transfer/{name}"
        r = run["result"]
        winner = r["challenger"] if run["deployment"]["decision"]=="PROMOTE" else "incumbent"
        lines += [f"### {name}", "",
                  f'{run["started"]} · [Preflight]({base}/load.txt) · [Goal]({goal}/Goal.lean) · '
                  f'[Frozen pair]({base}/freeze.json) · [Selected C]({base}/{winner}/kernel.h)', "",
                  "| Source | Executable | Proof | Seconds | Screening ms |",
                  "|---|---|---|---:|---:|"]
        for k in run["order"]:
            a = run["attempts"][k]
            status = "proved" if a["verified"] else "rejected"
            if k in run["aliases"]:
                cost = "same as "+run["aliases"][k]
            elif k in r["screen_ns"]:
                cost = f'{sum(r["screen_ns"][k].values())/1e6:.4f}'
            else:
                cost = "test failed"
            proof = f"[{status}]({base}/{k}/proof.log)" if a["tested"] else "—"
            lines.append(f'| [{k}]({base}/{k}/kernel.h) | {a.get("artifact","—")[:12]} | '
                         f'{proof} | {a.get("proof_seconds",0):.4f} | {cost} |')
        lines.append("")
    return "\n".join(lines)


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reprove", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    out = HERE/"RESULTS.md"
    text = report(audit(args.reprove,args.check))
    if args.check:
        check(out.read_text()==text, "different schedule report")
        print("Checked the three NEON scans and matrix product")
    else:
        out.write_text(text)
