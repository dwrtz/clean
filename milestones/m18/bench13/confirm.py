"""Longer follow-up on 1 Mreq/s uniform traffic, after selecting a candidate."""
import argparse
import json
from pathlib import Path
import random
import subprocess
from statistics import median
from tempfile import TemporaryDirectory
import run

COUNT=131072
ROUNDS=27
SEED=674989
METHODS=["scalar","16/5","64/5"]

def schedule():
    rng=random.Random(SEED)
    yield from [(-1,m) for m in METHODS]
    for trial in range(0,ROUNDS,3):
        p=rng.sample(METHODS,3)
        for j in range(3):
            for m in p[j:]+p[:j]:
                yield trial+j,m

def collect(tmp):
    lines=[]
    for trial,m in schedule():
        cap,age=run.METHODS[m]
        lines.append(f"0 1000 {COUNT} {0 if m=='scalar' else 2} {cap} {(age or 0)*1000}\n")
    output=subprocess.run(["./runner"],cwd=tmp,input="".join(lines),text=True,
                          stdout=subprocess.PIPE,timeout=120,check=True)
    rows=[]
    for (trial,m),line in zip(schedule(),output.stdout.splitlines(),strict=True):
        f=list(map(int,line.split()))
        run.require(len(f)>=22 and len(f)%2==0,"missing fills")
        rows.append([trial,"uniform",1000,m,*f[:20],[list(x) for x in zip(f[20::2],f[21::2],strict=True)]])
    return rows

def analyze(raw,oracle):
    groups={m:[] for m in METHODS}
    for (trial,m),row in zip(schedule(),raw,strict=True):
        run.require(row[:4]==[trial,"uniform",1000,m] and len(row)==len(run.COLUMNS),"changed schedule")
        x=dict(zip(run.COLUMNS,row))
        cap,age=run.METHODS[m]
        run.require(x["count"]==COUNT and [x[k] for k in ["puts","first_key","checksum"]]
                    ==oracle[f"uniform/{COUNT}"] and 0<=x["updated_reads"]<=COUNT-x["puts"],"map")
        run.require(x["window"]==COUNT*1000 and x["last"]>=(COUNT-1)*1000
                    and (x["last"]>x["window"])==(x["unfinished"]>0) and
                    0<=x["unfinished"]<=COUNT and 0<=x["late"]<=COUNT,"queue")
        run.require(0<x["p50"]<=x["p95"]<=x["p99"]<=x["p999"]<=x["maximum"]<=x["last"]
                    and 0<=x["wait99"]<x["p99"]
                    and (x["p99"]<=run.LIMIT)==(100*x["late"]<=COUNT),"latency")
        hist=x["fill_hist"]
        run.require(all(1<=k<=cap and v>0 for k,v in hist) and sum(k*v for k,v in hist)==COUNT
                    and sum(v for k,v in hist)==x["calls"] and len(dict(hist))==len(hist),"fills")
        run.require((x["age"]==x["full"]==0 if m=="scalar" else
                     x["age"]+x["full"]==x["calls"] and x["full"]==dict(hist).get(cap,0)),"triggers")
        if trial>=0:
            groups[m].append(x)
    results={}
    for m,rows in groups.items():
        n=COUNT*ROUNDS
        results[m]=dict(count=n,rounds=ROUNDS,pass_rounds=sum(
            x["p99"]<=run.LIMIT and x["unfinished"]*100<=COUNT for x in rows),
            p50_us=median(x["p50"] for x in rows)/1000,
            p99_us=median(x["p99"] for x in rows)/1000,
            best_p99_us=min(x["p99"] for x in rows)/1000,
            worst_p99_us=max(x["p99"] for x in rows)/1000,
            pooled_late_pct=100*sum(x["late"] for x in rows)/n,
            pooled_unfinished_pct=100*sum(x["unfinished"] for x in rows)/n)
    return results

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check",action="store_true")
    args=p.parse_args()
    first=json.loads((run.HERE/"results.json").read_bytes())
    if args.check:
        all_rows=[]
        for name in ("confirm.json","confirm-idle.json"):
            d=json.loads((run.HERE/name).read_bytes())
            run.require(d["seed"]==SEED and d["config"]==first["config"]["build"] and
                        d["host"]==first["host"] and d["results"]==analyze(d["raw"],first["config"]["traces"]),
                        "confirm replay")
            all_rows.append(d["raw"])
        run.require(all_rows[0]!=all_rows[1],"duplicate holdout")
        print(json.dumps(dict(status="pass",replayed=True,runs=2,rounds=ROUNDS,
                         requests=2*COUNT*ROUNDS*len(METHODS),recorded_cases=len(METHODS)),sort_keys=True))
        return
    with TemporaryDirectory() as directory:
        tmp=Path(directory)
        meta=run.build(tmp)
        run.require(meta==first["config"]["build"],"changed runner")
        raw=collect(tmp)
        results=analyze(raw,first["config"]["traces"])
        print(json.dumps(dict(seed=SEED,config=meta,host=run.host(),raw=raw,results=results),
                         sort_keys=True,separators=(',',':')))

if __name__=="__main__":
    main()
