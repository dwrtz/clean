"""Repeat holdout arrival times without any map, queueing policy or work."""
import argparse
from array import array
import base64
from bisect import bisect_right
import json
from pathlib import Path
from statistics import median
import struct
import subprocess
from tempfile import TemporaryDirectory
import zlib
import run
from run import require

SIZE=131072
ROUNDS=27
ROW=4+8*SIZE

def build(tmp):
    (tmp/"clock.c").write_bytes((run.HERE/"clock.c").read_bytes())
    flags=[*run.mutex.CC,"-c","clock.c","-o","clock.o"]
    subprocess.run([run.frontend.CLANG,*flags],cwd=tmp,timeout=30,check=True)
    link=["gcc","-pthread","-fno-lto","clock.o","-o","clock"]
    subprocess.run(link,cwd=tmp,timeout=30,check=True)
    return dict(flags=flags,link=link,hashes={n:run.digest(tmp/n) for n in ["clock.c","clock.o","clock"]})

def collect(tmp):
    output=subprocess.check_output(["./clock"],cwd=tmp,timeout=30)
    require(len(output)==ROW*(ROUNDS+1),"incomplete clock run")
    return [base64.b64encode(zlib.compress(output[i:i+ROW])).decode("ascii")
            for i in range(0,len(output),ROW)]

def analyze(raw):
    require(len(raw)==ROUNDS+1,"expected one warmup and 27 trials")
    trials=[]
    samples=[]
    for i,s in enumerate(raw):
        row=zlib.decompress(base64.b64decode(s,validate=True))
        require(len(row)==ROW,"invalid sample count")
        end=struct.unpack_from("<I",row)[0]
        xs=array("Q",row[4:])
        require(0<=end<=SIZE and len(xs)==SIZE and
                all(x<=y for x,y in zip(xs,xs[1:])),"invalid timings")
        if i==0:
            continue
        samples.append(xs)
        trials.append(dict(unfinished=end,late=SIZE-bisect_right(xs,run.LIMIT),p50_ns=xs[SIZE//2-1],
                           p99_ns=xs[(SIZE*99+99)//100-1],worst_ns=xs[-1]))
    n=SIZE*ROUNDS
    lo,hi=0,max(xs[-1] for xs in samples)
    while lo<hi:
        mid=(lo+hi)//2
        if sum(bisect_right(xs,mid) for xs in samples)*100>=99*n:
            hi=mid
        else:
            lo=mid+1
    return dict(rounds=ROUNDS,count=n,pooled_p99_us=lo/1000,
        p50_us=median(x["p50_ns"] for x in trials)/1000,
        p99_us=median(x["p99_ns"] for x in trials)/1000,
        worst_p99_us=max(x["p99_ns"] for x in trials)/1000,
        worst_us=max(x["worst_ns"] for x in trials)/1000,
        p99_pass_rounds=sum(x["p99_ns"]<=run.LIMIT for x in trials),
        pass_rounds=sum(x["p99_ns"]<=run.LIMIT and 100*x["unfinished"]<=SIZE for x in trials),
        pooled_late_pct=sum(x["late"] for x in trials)*100/n,trials=trials)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check",action="store_true")
    a=p.parse_args()
    with TemporaryDirectory() as directory:
        tmp=Path(directory)
        meta=build(tmp)
        if a.check:
            data=json.loads((run.HERE/"clock.json").read_bytes())
            holdout=json.loads((run.HERE/"confirm.json").read_bytes())
            require(meta==data["build"] and data["host"]==holdout["host"] and
                    analyze(data["raw"])==data["results"],"clock replay")
            print(json.dumps(dict(status="pass",rounds=ROUNDS,requests=SIZE*ROUNDS,replayed=True),
                             sort_keys=True))
        else:
            raw=collect(tmp)
            print(json.dumps(dict(build=meta,host=run.host(),raw=raw,results=analyze(raw)),
                             sort_keys=True,separators=(',',':')))

if __name__=="__main__":
    main()
