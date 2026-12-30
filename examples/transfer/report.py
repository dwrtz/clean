"""Reconstruct the search and all input bytes, then regenerate the report."""
import argparse
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/"toolchain/scan"))
import agent
from ir import check


def evaluate(name,reprove):
    root, evidence = HERE/name, HERE/"evidence"/name
    run = agent.replay(root,evidence,reprove)
    check(run["budget_s"]==240 and run["elapsed_s"] <= 240, "wrong budget")
    check((root/"control.h").read_bytes()==(evidence/"control0/kernel.h").read_bytes(),
          "different native control")
    check(run["attempts"]["control0"]["tested"] and
          "candidate C round trip" in (evidence/"control0/proof.log").read_text(),
          "missing native control")
    for k,a in run["attempts"].items():
        if k not in ("probe","control0"):
            check(a["verified"] and a["tested"],"unexpected failure")
        if a["tested"]:
            check((evidence/k/"test.log").read_text().splitlines()==
                  ["100228 independent differential cases"]*2, "incomplete sanitizer checks")
    check(len({r["data"] for k in ("screen","confirmation") for r in run[k]}) ==
          len(run["screen"])+len(run["confirmation"]), "repeated data")
    return run


def report(runs):
    preflight = (HERE/"evidence/load.txt").read_text()
    first = runs["words"]
    lines = ["# Apple M4 transfer results", "",
             "These are warm kernel calls on the same input in each pair. The clock excludes",
             "the independent oracle, process startup and I/O. The starting C, generated",
             "C, proof attempts, controls and raw paired samples are linked below.", "",
             f'All runs used {first["host"]}, {first["compiler"]},',
             f'Lean {first["lean"].split()[2].rstrip(",")} and '
             f'`{" ".join(first["flags"][:-1])}`.',
             "The output count is a per-project compile-time constant. Each project",
             "had a 240 second budget. [CPU readings](evidence/load.txt) cover preflight only.", "",
             "## Confirmation", "",
             "| Program | Selected C | Vote | Wins | Speedup | Screening gap | Proof time | Total |",
             "|---|---|---|---:|---:|---:|---:|---:|"]
    for name,run in runs.items():
        check(all(run[f]==first[f] for f in ["machine","cpu","host","compiler","lean","verifier"]),
              "different build environment")
        check(run["flags"][:-1]==first["flags"][:-1], "different compiler flags")
        samples = preflight.split(f"transfer {name} preflight 1\n")[1].splitlines()[:3]
        idle = [float(re.search(r"([\d.]+)% idle",s)[1]) for s in samples]
        check(len(idle)==3 and min(idle[1:])>=85, "busy preflight")
        result = run["result"]
        c = result["challenger"]
        seconds = sum(a["proof_seconds"] for a in run["attempts"].values())
        lines.append(f'| [{name}]({name}/scalar.h) | [{c}](evidence/{name}/{c}/kernel.h) | '
                     f'{result["decision"]} | {result["paired_wins"]}/{len(run["confirmation"])} | '
                     f'{result["speedup"]:.3f}× | {result["gap"]:.2%} | {seconds:.2f} s | '
                     f'{run["elapsed_s"]:.2f} s |')
    lines += ["","The promotion rule uses the ratio of summed per-task batch medians. Every",
              "proof attempt contributes to proof time, including rejections. The table",
              "below divides each batch median by the number of calls in that batch.","",
              "| Program | Task | Bytes | Calls | Scalar ns/call | Selected ns/call | Speedup | Wins |",
              "|---|---|---:|---:|---:|---:|---:|---:|"]
    for name,run in runs.items():
        result = run["result"]
        c, times = result["challenger"],result["confirmation_ns"]
        for task in run["policy"]["tasks"]:
            size = run["policy"]["sizes"][task]
            count = 1+8388608//(size+64)
            rows = [r for r in run["confirmation"] if r["task"]==task]
            wins = sum(r["ns"]["incumbent"]>r["ns"][c] for r in rows)
            lines.append(f'| {name} | {task} | {size:,} | {count:,} | '
                         f'{times["incumbent"][task]/count:,.2f} | {times[c][task]/count:,.2f} | '
                         f'{result["ratios"][task]:.3f}× | {wins}/{len(rows)} |')
    lines += ["","## Screening and proof costs","",
              "Screening used different inputs from confirmation. Each cost is the sum of",
              "three batch medians over six rows per task. The control ratio divides the",
              "cost of the independently written C control by the cost of that row.",
              "The screening gap is the fastest verified cost divided by the fastest",
              "test-passing cost, minus one. A zero gap describes only this pool.",""]
    for name,run in runs.items():
        lines += [f'### [{name}](evidence/{name}/run.json)',"",
                  f'Started {run["started_utc"]}. [Owner goal]({name}/Goal.lean) and '
                  f'[frozen binaries by digest](evidence/{name}/freeze.json).',"",
                  "| Source | Proof | Proof seconds | Screening ms | Control ratio |",
                  "|---|---|---:|---:|---:|"]
        times = {k:sum(v.values()) for k,v in run["result"]["screen_ns"].items()}
        for k in run["order"]:
            a = run["attempts"][k]
            status = "proved" if a["verified"] else "rejected"
            if a["counter"]:
                status += f' at byte {a["counter"][1]}'
            base = f"evidence/{name}/{k}"
            timing = f"{times[k]/1e6:.4f} | {times['control0']/times[k]:.3f}×" if k in times else "— | —"
            lines.append(f'| [{k}]({base}/kernel.h) | [{status}]({base}/proof.log) | '
                         f'{a["proof_seconds"]:.4f} | {timing} |')
        lines += [""]
    return "\n".join(lines)


if __name__=="__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check",action="store_true")
    parser.add_argument("--reprove",action="store_true")
    args = parser.parse_args()
    agent.frozen()
    text = report({n:evaluate(n,args.reprove) for n in ("words","luma","lags")})
    if args.check:
        check(text==(HERE/"RESULTS.md").read_text(),"changed report")
        print("Reproduced all three decisions and nine workload rows")
    else:
        (HERE/"RESULTS.md").write_text(text)
