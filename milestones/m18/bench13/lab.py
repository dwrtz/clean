"""Regenerate the self-contained viewer from both measured sweeps."""
import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import statistics

HERE=Path(__file__).resolve().parent
COLUMNS=("samples","p50_us","p99_us","fill","age_pct","wait99_us","unfinished_pct","count","drained_rate")


def render():
    runs=[]
    hashes=[]
    for filename in ["results.json","replication.json"]:
        raw=(HERE/filename).read_bytes()
        z=json.loads(raw)
        hashes.append(hashlib.sha256(raw).hexdigest())
        chunks=defaultdict(list)
        for row in z["raw"]:
            x=dict(zip(z["config"]["fields"],row,strict=True))
            if x["round"]>=0:
                chunks[x["traffic"],x["method"],x["rate_khz"]].append([x["p99"],x["unfinished"]])
        run={}
        for r in z["results"]:
            samples=chunks[r["traffic"],r["method"],int(1000*r["rate"])]
            passes=sum(n<=50000 and u*100<=r["count"] for n,u in samples)
            if len(samples)!=r["rounds"] or r["rounds"]!=9 or passes!=r["pass_rounds"] or (
                    r["p99_us"]!=statistics.median(n for n,u in samples)/1000):
                raise ValueError("trial values disagree with summary")
            r["samples"]=samples
            key=f"{r['traffic']}:{r['method']}:{r['rate']:g}"
            run[key]={k:r[k] for k in COLUMNS}
        if len(run)!=270:
            raise ValueError("incomplete archive")
        runs.append(run)
    return ((HERE/"lab.template.html").read_text()
            .replace("__RUNS__",json.dumps(runs,separators=(",",":")))
            .replace("__DIGESTS__","<br>".join(hashes)))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check",action="store_true")
    out=HERE.parent/"Dispatch-Lab.html"
    page=render()
    if p.parse_args().check:
        if page!=out.read_text():
            raise ValueError("viewer differs from archived trials")
        print("Viewer reproduced all 4,860 measured trials")
    else:
        out.write_text(page)
