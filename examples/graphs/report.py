"""Audit the paired elections, reconstruct their tables and compare proof costs."""
import argparse
import json
from pathlib import Path
import statistics

from owners import HERE, TRANSFER, PROJECTS, project, opt
from verify import HERE as ENGINE, NUMERIC, agent, check, identity, library
from cost import PROJECTS as ORIGINAL


def read(path):
    return json.loads(path.read_text())


def check_session(run):
    # The cost study predates the first commit's formatting pass. Recover
    # its exact runner bytes without changing the frozen graph engine.
    runner = (ENGINE/"verify.py").read_bytes()+b"\n"
    key = identity([run["tools"],agent.sha(library(False)),NUMERIC,agent.sha(runner)])
    shared,*owners = run["events"]
    check(shared["key"]==run["key"]==key and len(owners)==len(ORIGINAL),
          "changed cost-study dependencies")
    for name,owner in zip(ORIGINAL,owners):
        check(owner["module"]=="GraphOwner" and owner["seconds"]>0,"missing owner audit")
        for row in run["cases"][name].values():
            check(row["owner"]==owner["key"] and
                  row["receipt"]==agent.sha(b"1 checked units and modules\n") and
                  row["log"]==agent.sha(b"Checked 1 declarations in proof/Proposal.lean\n"),
                  "changed cost-study proof evidence")


def costs():
    folder=HERE/"costs"
    base=read(folder/"baseline.json")
    all_runs=read(folder/"all-v1.json")
    ranked=read(folder/"ranked-v1.json")
    check_session(all_runs)
    check_session(ranked)
    check(all_runs["tools"]==ranked["tools"] and all_runs["key"]==ranked["key"],
          "mismatched proof tools")
    totals=[]
    used=set()
    for name in ORIGINAL:
        old=read(HERE.parent/"numeric/evidence"/name/"run.json")
        all_rows=all_runs["cases"][name]
        few=ranked["cases"][name]
        check(set(all_rows)==set(old["attempts"]) and
              set(few)=={"incumbent",old["result"]["challenger"]},"changed cost fixture")
        for key,row in all_rows.items():
            id=name+"/"+key
            used.add(id)
            check(base[id]["ok"] and row["source"]==old["attempts"][key]["inputs"]["kernel.h"]
                  and row["ok"] and base[id]["seconds"]>0 and row["seconds"]>0,
                  "mismatched C for cost comparison")
            if key in few:
                check(few[key]["ok"] and few[key]["source"]==row["source"] and
                      few[key]["certificate"]==row["certificate"] and few[key]["seconds"]>0,
                      "different ranked source")
        totals.append((name,sum(base[name+"/"+k]["seconds"] for k in all_rows),
                       sum(a["seconds"] for a in all_rows.values()),sum(a["seconds"] for a in few.values())))
    check(used==set(base),"extra timing rows")
    for i,run in enumerate((all_runs,ranked),2):
        check(abs(sum(t[i] for t in totals)+run["setup"]-run["total"])<1e-6,"incorrect total")
    full=sum(row[1] for row in totals)
    all_t=all_runs["total"]
    rank_t=ranked["total"]
    warm=[a["seconds"] for rows in all_runs["cases"].values()
          for k,a in rows.items() if k!="incumbent"]
    lines=["## Verification costs","",
           "The three passes use the same C headers from the earlier six numerical",
           "projects. Only proof checking is timed here. Generic module compilation",
           "and the first use of every owner are charged to the new passes. The first",
           "project pays for building the shared module. Totals include session startup.",
           "The ranked pass uses the original screening order by cost and reaches",
           "the same finalists. It draws no new timing samples.","",
           "| Prior workload | Original, s | Incremental, s | Ranked, s |",
           "|---|---:|---:|---:|"]
    for name,a,b,c in totals:
        lines.append(f"| {name} | {a:.3f} | {b:.3f} | {c:.3f} |")
    lines.extend([f"| **Total** | **{full:.3f}** | **{all_t:.3f}** | **{rank_t:.3f}** |",
            f"| Proofs checked | {len(base)} | {len(base)} | {sum(len(v) for v in ranked['cases'].values())} |",
            f"| Speedup | 1.00× | {full/all_t:.2f}× | {full/rank_t:.2f}× |","",
            f"With the owner cached, {sum(t<1 for t in warm)} of {len(warm)} challengers took",
            f"under one second. Median time was {statistics.median(warm):.3f} s and",
            f"the slowest took {max(warm):.3f} s.","",
            "See the [original](costs/baseline.json), [all-candidate](costs/all-v1.json)",
            "and [ranked](costs/ranked-v1.json) samples. Each pass was timed once on",
            "this development host. No quiet-host filter was applied to proof costs.",
            "The comparison includes a change in audit mode described in the",
            "[verification guide](../../toolchain/Graphs.md).",""])
    return lines


def samples(name,run,folder):
    history=(folder/"preflight.txt").read_text().splitlines()
    check(len(history) in (3,6,9),"wrong preflight count")
    for i in range(0,len(history)-3,3):
        check(not opt.preflight("\n".join(history[i:i+3])),"extra trial after quiet preflight")
    check([v.rstrip() for v in history[-3:]]==[v.rstrip() for v in run["load"].splitlines()],
          "inconsistent final preflight")
    check(len(run["policy"]["tasks"])==3 and run["workers"]==2 and not run["numeric"]
          and not run["exhaustive"] and run["plans"]==[] and run["budget"]==180,
          "changed evaluation rule")
    check(run["result"]["challenger"] and run["result"]["selected"] in run["proof_order"],
          "missing finalist proof")
    check(run["attempts"][run["result"]["selected"]]["verified"],"unverified choice")
    for key in run["proof_order"]:
        entry=run["attempts"][key]
        if entry["verified"]:
            check((folder/key/"verified").read_text()=="1 checked units and modules\n","bad receipt")
    if name=="distances":
        check(run["owner"]["scalar.h"]==opt.digest(project(name)/"scalar.h"),"changed metric")


def audit(reprove):
    opt.frozen()
    archive={}
    for name in PROJECTS:
        print("Checking",name,flush=True)
        folder=HERE/"evidence"/name
        run=opt.replay(project(name),folder,reprove)
        samples(name,run,folder)
        archive[name]=run
    for field in ("compiler","flags","tool","cpu","host","python","engine","library"):
        check(all(r[field]==archive["center"][field] for r in archive.values()),"different "+field)
    return archive


def render(runs):
    host=runs["center"]
    n=sum(runs[k]["result"]["decision"]=="PROMOTE" for k in TRANSFER)
    proofs=sum(len(r["proof_order"]) for r in runs.values())
    timed=sum(sum(a["tested"] for a in r["attempts"].values()) for r in runs.values())
    pairs=sum(len(r["confirmation"]) for r in runs.values())
    out=["# Incremental verification and graph transfer on Apple Silicon","",
         f"{host['cpu']} on {host['host']}. {host['compiler']}.",
         f"Python {host['python']}, {host['tool']['version']}.","",
         f"**{n} of {len(TRANSFER)} transfer projects promoted a challenger.**",
         "Distances and center are development cases. Every comparison uses",
         "the owner's scalar C compiled with the same flags as the challenger.",
         f"The runner screened {timed} sources, tried {proofs} proofs and recorded",
         f"{pairs} fresh pairs. Each decision follows the [plan](PLAN.md).","",
         f"Verification consumed {sum(r['verification_s'] for r in runs.values()):.2f} s of",
         f"{sum(r['elapsed'] for r in runs.values()):.2f} s across these experiments.",
         "Every project started a fresh proof session.",
         f"{sum(opt.preflight(r['load']) for r in runs.values())} of {len(runs)} CPU preflights passed.","",
         "## Fresh decisions","",
         "Each ratio divides summed scalar batch medians by summed challenger",
         "batch medians. The gap uses the fastest verified and fastest test-passing",
         "screening costs. Verification time includes cache construction. The",
         "selected header stays scalar on KEEP. The C links give the exact sources.","",
         "| Workload | Challenger | Decision | Reason | Ratio | Wins | Gap | Proof time | Total |",
         "|---|---|---|---|---:|---:|---:|---:|---:|"]
    for k,r in runs.items():
        source=("../numeric/distances" if k=="distances" else k)
        v=r["result"]
        base=f"evidence/{k}"
        c=v["challenger"]
        out.append(f'| [{k}]({source}/Goal.lean) | [{c}]({base}/{c}/kernel.h) | '
                   f'[{v["decision"]}]({base}/{v["selected"]}/kernel.h) | {v["reason"]} | '
                   f'{v["speedup"]:.3f}× | {v["paired_wins"]}/{len(r["confirmation"])} | '
                   f'{v["gap"]:.2%} | {r["verification_s"]:.2f} s | {r["elapsed"]:.2f} s |')
    out+=["","## Per-shape confirmation","",
          "Times are paired batch medians divided by calls. The three dimensions",
          "are rows, columns and reduction depth. For image and signal operations",
          "without a dot product, depth is an unused input dimension. The timer",
          "includes all scratch work, packing, thread launch and joins.","",
          "| Job | Shape | Calls | Scalar ns/call | Challenger ns/call | Speedup | Wins |",
          "|---|---|---:|---:|---:|---:|---:|"]
    for name,r in runs.items():
        v=r["result"]
        c=v["challenger"]
        for task in r["policy"]["tasks"]:
            a,b,k=map(int,task.split("x"))
            count=1+(4194304//(a*b*k) if name=="distances" else 131072//(a*b))
            rows=[row["ns"] for row in r["confirmation"] if row["task"]==task]
            wins=sum(t["incumbent"]>t[c] for t in rows)
            left,right=[statistics.median(t[key] for t in rows)/count for key in ("incumbent",c)]
            check(abs(left/right-v["ratios"][task])<1e-9, "different ratio")
            out.append(f'| {name} | {a} × {b} × {k} | {count:,} | {left:,.2f} | {right:,.2f} | '
                       f'{left/right:.3f}× | {wins}/{len(rows)} |')
    out+=["",*costs(),"## Screening and evidence","",
          "An unattempted proof has no receipt. Native tests and timings remain",
          "available for that source. Distinct schedules can yield the same binary.",
          "Each archive includes the input, compiler, artifact and proof identities.",""]
    for k,r in runs.items():
        base=f"evidence/{k}"
        owner="../numeric/distances" if k=="distances" else k
        out.extend([f"### {k}","",
                    f'{r["started"]} · [Oracle]({owner}/oracle.h) · [Preflight]({base}/preflight.txt) · '
                    f'[Frozen pair]({base}/freeze.json) · [Raw rows]({base}/run.json)',"",
                    "| Schedule | Artifact | Tests | Proof | Seconds | Screening ms |",
                    "|---|---|---|---|---:|---:|"])
        for key in r["order"]:
            a=r["attempts"][key]
            label="passed" if a["tested"] else "failed"
            status="skipped"
            seconds="—"
            if key in r["proof_order"]:
                status=f'[{"verified" if a["verified"] else "rejected"}]({base}/{key}/proof.log)'
                seconds=f'{a["proof_seconds"]:.3f}'
            timing=(f'{sum(r["result"]["screen_ns"][key].values())/1e6:.4f}' if a["tested"] else "—")
            out.append(f'| [{key}]({base}/{key}/kernel.h) | {a.get("artifact","—")[:12]} | '
                       f'[{label}]({base}/{key}/test.log) | {status} | {seconds} | {timing} |')
        out.append("")
    return "\n".join(out)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true")
    parser.add_argument("--reprove",action="store_true")
    args=parser.parse_args()
    content=render(audit(args.reprove))
    path=HERE/"RESULTS.md"
    if args.check:
        check(path.read_text()==content,"different graph report")
        print("Checked all graph campaigns")
    else:
        path.write_text(content)
